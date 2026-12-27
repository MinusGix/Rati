/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Extraction

/-!
# Draw an entire deterministic decision rule in advance
-/

noncomputable section
namespace Rati.Learning.Channel

variable {Θ Y A R : Type*} [Fintype Y] [Fintype A] [Field R] [LinearOrder R]
  [IsStrictOrderedRing R] [DecidableEq Y] (G : Channel Y A R)

/-- Sample a table of actions independently, one row for each
possible observation. This law uses no information about the state. -/
def rules : ProbDist (Y → A) R :=
  piProd (Yf := fun _ : Y => A) (fun y => ⟨fun _ : Unit => G y⟩) ()

/-- Evaluating the random table at a single observation gives
exactly the original stochastic rule there. -/
theorem rules_expect (y : Y) (f : A → R) :
    G.rules.expect (fun d => f (d y)) = (G y).expect f := by
  let t (i : Y) (z : A) := G i z * (if i = y then f z else 1)
  have a (d : Y → A) : ∏ i, t i (d i) = G.rules d * f (d y) := by
    simp only [t,Finset.prod_mul_distrib]
    simp [rules]
  have b (i : Y) : ∑ z, t i z = if i = y then (G y).expect f else 1 := by
    by_cases h : i = y
    · simp [t,h,ProbDist.expect]
    simp [t,h,ProbDist.sum_eq_one]
  rw [ProbDist.expect]
  simp_rw [← a]
  rw [← Fintype.prod_sum]
  simp [b]

/-- Integrate a payoff table against a channel. A prior can be
absorbed into the rows of the payoff table. -/
def score [Fintype Θ] (K : Channel Θ A R) (u : Θ → A → R) : R :=
  ∑ θ, (K θ).expect (u θ)

variable [Fintype Θ] (K : Channel Θ Y R) (u : Θ → A → R)

/-- Total payoff of a fixed decision rule. -/
def payoff (d : Y → A) := K.score fun θ y => u θ (d y)

theorem rules_payoff : G.rules.expect (K.payoff u) = (G.comp K).score u := by
  simp only [payoff,score,ProbDist.expect,comp_apply,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro θ _
  rw [Finset.sum_comm,Finset.sum_comm (s := Finset.univ (α := A))]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [mul_left_comm (G.rules _),← Finset.mul_sum,mul_assoc]
  rw [show ∑ d, G.rules d * u θ (d y) = ∑ z, G y z * u θ z from G.rules_expect y (u θ)]

omit [DecidableEq Y] in
/-- Randomization is dispensable for one given linear objective. -/
theorem deterministic : ∃ d, (G.comp K).score u ≤ K.payoff u d := by
  classical
  rw [← rules_payoff]
  have e := G.rules.sum_eq_one.trans_ne one_ne_zero
  obtain ⟨d,_,_⟩ := Finset.exists_ne_zero_of_sum_ne_zero e
  let : Nonempty (Y → A) := ⟨d⟩
  obtain ⟨a,h⟩ := Rati.Math.finMax_exists (K.payoff u)
  exact ⟨a,(G.rules.expect_le_finMax _).trans_eq h⟩

end Rati.Learning.Channel
