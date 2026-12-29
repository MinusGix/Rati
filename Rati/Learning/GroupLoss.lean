/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.UniversalReport
import Rati.Learning.BayesLoss

/-!
# Bayes regret and joint overlap

Each obstructing group forces regret proportional to its common
mass. Conversely the sum of the common masses of small obstructions
bounds the regret. No bound depends on the observation alphabet.
-/

noncomputable section
namespace Rati.Learning.Channel.JointOverlap
open Set Filter Rati.Math
open scoped Topology

variable {Θ A Y : Type} [Fintype Θ] [Fintype A] [Nonempty A] [Fintype Y]
  (π : ProbDist Θ ℝ) (u : Θ → A → ℝ) (K : Channel Θ Y ℝ)

theorem cost_bound (p : Θ → ℝ) (a : A) :
    decisionLoss p u ≤ ∑ i, p i * (finMax (u i) - u i a) := by
  simp only [mul_sub, Finset.sum_sub_distrib, decisionLoss, informedValue, posteriorValue]
  exact sub_le_sub_left (le_finMax (posteriorScore p u) a) _

theorem split_loss :
    informedValue π.prob u - K.bayesValue π u =
      ∑ y, decisionLoss (fun i => π i * K i y) u := by
  rw [bayesValue, optimum_sum]
  unfold decisionLoss posteriorValue posteriorScore
  rw [Finset.sum_sub_distrib]
  congr 1
  · simp only [informedValue]
    rw [Finset.sum_comm (s := Finset.univ (α := Y))]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_mul, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one]
  simp only [weighted, mul_left_comm, mul_assoc]

/-- The local coefficient is the loss if the group is all one knows,
weighted by its prior probability. -/
def price (S : Finset Θ) : ℝ := by
  classical
  exact decisionLoss (fun i => if i ∈ S then π i else 0) u

theorem price_pos (p : ∀ i, 0 < π i) {S : Finset Θ} (h : ¬ Agrees (stateOptimal u) S) :
    0 < price π u S := by
  classical
  let q := fun i => if i ∈ S then π i else 0
  have e (i) : 0 ≤ q i := by
    unfold q
    split
    · exact π.nonneg _
    exact le_rfl
  apply (decisionLoss_nonneg e u).lt_of_ne
  intro d
  obtain ⟨a, l⟩ := (decisionLoss_zero_iff e).mp d.symm
  exact h ⟨a, fun i k => l i (by simpa [q, k] using p i)⟩

theorem cost_lower (S : Finset Θ) :
    price π u S * mass K S ≤ informedValue π.prob u - K.bayesValue π u := by
  classical
  rw [split_loss, mass, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  let a := bayesAction (fun i => π i * K i y) u
  let q := fun i => if i ∈ S then π i else 0
  refine (mul_le_mul_of_nonneg_right (cost_bound u q a) (floor_nonneg K S y)).trans ?_
  rw [decisionLoss_eq (bayesAction_optimal _ _), Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have e : q i * floorMass K S y ≤ π i * K i y := by
    unfold q
    split
    next k => exact mul_le_mul_of_nonneg_left (floor_le K k y) (π.nonneg i)
    rw [zero_mul]
    exact mul_nonneg (π.nonneg _) ((K _).nonneg _)
  rw [mul_right_comm]
  exact mul_le_mul_of_nonneg_right e (sub_nonneg.mpr (le_finMax _ _))

theorem cost_upper :
    informedValue π.prob u - K.bayesValue π u ≤
      spread u * ∑ S ∈ tests (stateOptimal u), mass K S := by
  rw [split_loss, ← total, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  obtain ⟨a, h⟩ := action (stateOptimal u) K y
  refine (cost_bound u _ a).trans ?_
  rw [spread, Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have w := allowance_nonneg (stateOptimal u) K y
  rcases lt_or_ge (allowance (stateOptimal u) K y) (K i y) with l | l
  · have e := (le_finMax (u i) a).antisymm (finMax_le_iff.mpr (h i l))
    rw [e, sub_self, mul_zero]
    exact mul_nonneg (sub_nonneg.mpr (finMin_le_finMax _)) w
  rw [mul_comm (π i * K i y)]
  exact mul_le_mul (sub_le_sub_left (finMin_le _ _) _)
    ((mul_le_of_le_one_left ((K i).nonneg _) (π.le_one i)).trans l)
    (mul_nonneg (π.nonneg _) ((K _).nonneg _)) (sub_nonneg.mpr (finMin_le_finMax _))

variable {Z : ℕ → Type} [∀ n, Fintype (Z n)] {F : ∀ n, Channel Θ (Z n) ℝ}

/-- At any full-support prior, approaching the full information value
is equivalent to the existence of a rule with vanishing probability
of a suboptimal decision under every state. -/
theorem value_iff (p : ∀ i, 0 < π i) :
    Tendsto (fun n => (F n).bayesValue π u) atTop (𝓝 (informedValue π.prob u)) ↔
      Works (stateOptimal u) F := by
  have _ : Nonempty Θ := ⟨(π.exists_pos).choose⟩
  rw [criterion]
  constructor
  · intro l S e
    by_contra a
    have d := price_pos π u p a
    apply e
    have v := (l.const_sub (informedValue π.prob u)).div_const (price π u S)
    rw [sub_self, zero_div] at v
    exact squeeze_zero (fun n => mass_nonneg (F n) S)
      (fun n => (le_div_iff₀' d).mpr (cost_lower _ _ (F n) S)) v
  intro h
  have l : Tendsto (fun n => ∑ S ∈ tests (stateOptimal u), mass (F n) S) atTop (𝓝 0) := by
    have a (S) (k : S ∈ tests (stateOptimal u)) :
        Tendsto (fun n => mass (F n) S) atTop (𝓝 0) :=
      by_contra fun e => ((mem_tests _).mp k).2 (h S e)
    simpa using tendsto_finsetSum _ a
  have d := squeeze_zero
    (fun n => sub_nonneg.mpr (bayesValue_le_informed (F n) π u))
    (fun n => cost_upper π u (F n)) (by simpa using l.const_mul (spread u))
  simpa only [sub_sub_cancel, sub_zero] using d.const_sub (informedValue π.prob u)

end Rati.Learning.Channel.JointOverlap
