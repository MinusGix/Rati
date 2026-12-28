/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionBoundary
import RatiSLT.LocalDecision

/-! # A limiting probability of strict disagreement -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {r k s x y b : ℝ} {p : ℝ → ℝ}

/-- The actual event, with a price in units of (t√t)⁻¹. -/
def reversed {ι : Type*} [Fintype ι] (d : ι → ℝ) (a : ι → Bool) (r ρ s : ℝ) :=
  ProductModel.withNull r 0 (likelihood d a) < s / (time d * root d) ∧
    s / (time d * root d) < ProductModel.withNull r ρ (likelihood d a)

/-- Gaussian probability of the open reversal event. -/
def reversal (r k s : ℝ) :=
  (gaussianReal 0 1).real {z | critical r 0 z < s ∧ s < critical r k z}

theorem critical_lt_iff (hr : 0 < r) (hk : 0 ≤ k) :
    critical r k x < critical r k y ↔ |x| < |y| := by
  rw [← sq_lt_sq]
  have h {u v : ℝ} (hu : u ^ 2 ≤ v ^ 2) : mass u ≤ mass v := by
    unfold mass
    gcongr
  constructor
  · contrapose!
    intro hy
    unfold critical
    have := mass_pos x
    exact mul_le_mul (div_le_div_of_nonneg_right (h hy) (by positivity))
      (by gcongr) (by positivity) (by positivity)
  intro hx
  have := mass_pos x
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos
    (div_le_div_of_nonneg_right (h hx.le) (by positivity))
    (by gcongr) (by positivity) (by have := mass_pos y; positivity)

theorem critical_tie (hr : 0 < r) (hk : 0 ≤ k) (s : ℝ) :
    gaussianReal 0 1 {z | critical r k z = s} = 0 := by
  rcases eq_empty_or_nonempty {z | critical r k z = s} with h | ⟨x, hx⟩
  · rw [h, measure_empty]
  let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  refine measure_mono_null ?_ (measure_union_null (measure_singleton x) (measure_singleton (-x)))
  intro y hy
  have he : critical r k y = critical r k x := Eq.trans hy (Eq.symm hx)
  have ha : |y| = |x| := le_antisymm
    (le_of_not_gt fun h => he.not_gt ((critical_lt_iff hr hk).mpr h))
    (le_of_not_gt fun h => he.not_lt ((critical_lt_iff hr hk).mpr h))
  exact sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr ha)

theorem critical_gap (hr : 0 < r) {c : ℝ} (hk : k < c) (z : ℝ) :
    critical r k z < critical r c z := by
  have := mass_pos z
  unfold critical
  gcongr

/-- A safety price depending continuously on the observed score. -/
theorem comparison_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k))
    (hp : Continuous p)
    (hy : gaussianReal 0 1 {z | critical r 0 z = p z} = 0)
    (ha : gaussianReal 0 1 {z | critical r k z = p z} = 0) :
    Tendsto (fun n => P.real {ω | reversed (D n) (fun i => Y n i ω) r (S n)
      (p (statistic D Y n ω))}) atTop
      (𝓝 ((gaussianReal 0 1).real {z | critical r 0 z < p z ∧ p z < critical r k z})) := by
  have he := straddle_probability (joint_limit_fixed hx hd ht hr hk hs h₁)
    (f := fun w => w.2.1) (p := fun w => p w.1) (g := fun w => w.2.2.1)
    (by fun_prop) (by fun_prop) (by fun_prop) hy ha
  refine he.congr fun n => ?_
  congr 1
  ext ω
  have ht' := mul_pos (time_pos (D n)) (root_pos (D n))
  simp only [mem_ofPred_eq, decisions, statistic, reversed, lt_div_iff₀ ht', div_lt_iff₀ ht',
    mul_comm (time (D n) * root (D n))]

theorem reversal_limit (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 ≤ k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k)) (s : ℝ) :
    Tendsto (fun n => P.real {ω | reversed (D n) (fun i => Y n i ω) r (S n) s})
      atTop (𝓝 (reversal r k s)) :=
  comparison_limit hx hd ht hr hk hs h₁ (p := fun _ => s) continuous_const
    (critical_tie hr le_rfl s) (critical_tie hr hk s)

/-- The score-only price midway between the two asymptotic costs
gives an almost certain reversal at every positive critical weight. -/
theorem score_price (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {S : ℕ → ℝ} (hr : 0 < r) (hk : 0 < k) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (h₁ : Tendsto (fun n => time (D n) * S n) atTop (𝓝 k)) :
    Tendsto (fun n => P.real {ω | reversed (D n) (fun i => Y n i ω) r (S n)
      (critical r (k / 2) (statistic D Y n ω))}) atTop (𝓝 1) := by
  have hl (z : ℝ) := critical_gap hr (half_pos hk) z
  have hu (z : ℝ) := critical_gap hr (half_lt_self hk) z
  have he := comparison_limit hx hd ht hr hk.le hs h₁ (p := critical r (k / 2))
    (continuous_critical _ continuous_const)
    (by simp [fun z => (hl z).ne]) (by simp [fun z => (hu z).ne'])
  simpa only [hl, hu, and_self, ofPred_true, probReal_univ] using he

end Rati.SLT.DiscountProbe.Local
