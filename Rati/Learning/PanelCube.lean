/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.PanelShifts

/-!
# A family of populations with independently variable weights

Take d pairs of possible individuals. Pick the pair uniformly and
let its two weights vary in opposite directions. In the central
cube the response to any real statistic is affine in the d
coordinates. Fewer than d statistics leave a full unit shift
invisible throughout the smaller cube.
-/

noncomputable section
namespace Rati.Learning.Panel.Cube
open Filter Set Metric
open scoped Topology

abbrev Point (d : ℕ) := Fin d → ℝ
abbrev People (d : ℕ) := Fin d × Bool

variable {d : ℕ}

def clip (z : ℝ) := max (-2) (min z 2)

theorem clipped (x : Point d) (h : ‖x‖ ≤ 2) (j : Fin d) : clip (x j) = x j := by
  have g : |x j| ≤ 2 := (norm_le_pi_norm x j).trans h
  rw [clip, min_eq_left (abs_le.mp g).2, max_eq_right (abs_le.mp g).1]

def weight (x : Point d) (j : Fin d) (b : Bool) :=
  (2 + if b then clip (x j) else -clip (x j)) / 4

theorem weight_nonneg (x : Point d) (j : Fin d) (b : Bool) : 0 ≤ weight x j b := by
  have a : -2 ≤ clip (x j) := le_max_left _ _
  have c : clip (x j) ≤ 2 := max_le (by norm_num) (min_le_right _ _)
  unfold weight
  split <;> linarith

theorem weight_sum (x : Point d) (j : Fin d) : ∑ b, weight x j b = 1 := by
  simp [weight]
  ring

variable [NeZero d]

def population (x : Point d) : ProbDist (People d) ℝ where
  prob a := (d : ℝ)⁻¹ * weight x a.1 a.2
  nonneg a := mul_nonneg (by positivity) (weight_nonneg _ _ _)
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, weight_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    have n : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
    field_simp

theorem continuous_mass (a : People d) : Continuous fun x : Point d => population x a := by
  change Continuous fun x : Point d => (d : ℝ)⁻¹ * weight x a.1 a.2
  unfold weight clip
  split <;> fun_prop

theorem injective : InjOn (population (d := d)) (closedBall 0 2) := by
  intro x hx z hz e
  have a : ‖x‖ ≤ 2 := by simpa [mem_closedBall] using hx
  have c : ‖z‖ ≤ 2 := by simpa [mem_closedBall] using hz
  funext j
  have g := congrArg (fun μ : ProbDist (People d) ℝ => μ (j, true)) e
  simp only [population, weight, clipped x a, clipped z c, ↓reduceIte] at g
  have n : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  field_simp at g
  linarith

theorem change_mean (x v : Point d) (hx : ‖x‖ < 1) (hv : ‖v‖ = 1)
    (f : People d → ℝ) :
    (population (x + v)).expect f - (population x).expect f =
      (d : ℝ)⁻¹ / 4 * ∑ j, v j * (f (j, true) - f (j, false)) := by
  have a : ‖x‖ ≤ 2 := by linarith
  have c : ‖x + v‖ ≤ 2 := (norm_add_le _ _).trans (by linarith)
  rw [ProbDist.expect, ProbDist.expect, ← Finset.sum_sub_distrib, Fintype.sum_prod_type,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_bool]
  simp only [population, weight, Bool.false_eq_true, ↓reduceIte, clipped x a, clipped _ c]
  simp only [Pi.add_apply]
  ring

/-- The statistics and even the direction of indistinguishability can
change from one panel to the next. -/
theorem hidden {Q : Type*} [Fintype Q] (f : Q → People d → ℝ) (small : Fintype.card Q < d) :
    ∃ v : Point d, ‖v‖ = 1 ∧ ∀ x ∈ ball (0 : Point d) 1, ∀ q,
      (population x).expect (f q) = (population (x + v)).expect (f q) := by
  let A (j : Fin d) (q : Q) := f q (j, true) - f q (j, false)
  have h : ¬ LinearIndependent ℝ A := by
    intro e
    have g := e.fintype_card_le_finrank
    rw [Module.finrank_pi, Fintype.card_fin] at g
    exact small.not_ge g
  obtain ⟨w, e, j, hj⟩ := Fintype.not_linearIndependent_iff.mp h
  have p : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr fun g => hj (congrFun g j)
  let v : Point d := ‖w‖⁻¹ • w
  have hv : ‖v‖ = 1 := by
    rw [show v = ‖w‖⁻¹ • w from rfl, norm_smul, Real.norm_of_nonneg (by positivity),
      inv_mul_cancel₀ p]
  refine ⟨v, hv, fun x hx q => Eq.symm (sub_eq_zero.mp ?_)⟩
  rw [change_mean x v (by simpa [mem_ball] using hx) hv]
  unfold v
  have g : ∑ i, w i * (f q (i, true) - f q (i, false)) = 0 := by
    simpa [A, Finset.sum_apply] using congrFun e q
  simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, g, mul_zero]

/-- A finite experiment may process the list of population means in
arbitrary ways. If its output laws vary continuously and permit
pointwise estimation of a separating target, at least d means are
eventually necessary. -/
theorem dimension {Y Q : ℕ → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Q i)]
    {D : Type*} [MetricSpace D] {F : Point d → D}
    {K : ∀ i, Point d → ProbDist (Y i) ℝ} {R : ∀ i, Y i → D}
    (hK : ∀ i y, Continuous fun x => K i x y) (hf : Continuous F)
    (e : InjOn F (closedBall 0 2))
    (h : Experiments.Consistent K F R)
    (tests : ∀ i, Q i → People d → ℝ)
    (t : ∀ i x z, (∀ q, (population x).expect (tests i q) =
      (population z).expect (tests i q)) → K i x = K i z) :
    ∀ᶠ i in atTop, d ≤ Fintype.card (Q i) := by
  filter_upwards [detect_shifts hK hf e h] with i hi
  by_contra! a
  obtain ⟨v, hv, w⟩ := hidden (tests i) a
  obtain ⟨x, hx, ne⟩ := hi v hv
  exact ne (t _ _ _ (w x hx))

end Rati.Learning.Panel.Cube
