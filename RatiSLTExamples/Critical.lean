/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GaussianCost
import RatiSLTExamples.WeakLimits

/-!
# The fresh-batch boundary

At the inverse-square-root mismatch, the entire sample still supplies
a random tilt to the posterior. In either model the limiting posterior
mean of x² is a nonconstant function of a standard normal variate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open SingularLearningTheory MeasureTheory ProbabilityTheory Filter ProbeRates
open scoped NNReal ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool}

/-- The Gaussian experiment evaluated on the two possible signals. -/
def criticalCost (f : W → ℝ) := gaussianCost volume box (fun w => w 0 ^ 2) f 0 1

theorem critical_batch_limits (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P) :
    TendstoInDistribution (knownCost (batch (decay (1 / 2))) Xs)
      atTop (criticalCost (fun w => w 0)) (fun _ => P) (gaussianReal 0 1) ∧
    TendstoInDistribution (latentCost (batch (decay (1 / 2))) Xs)
      atTop (criticalCost (fun w => w 0 * w 1)) (fun _ => P) (gaussianReal 0 1) := by
  let D := batch (decay (1 / 2))
  have hB : Tendsto (fun n => strength (D n)) atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn using (strength_critical_batch hn).symm
  have hR : Tendsto (decay (1 / 2)) atTop (𝓝 0) := by
    unfold decay
    simp_rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).inv_tendsto_atTop
  have hp (n : ℕ) : 0 ≤ decay (1 / 2) n := by unfold decay; positivity
  have hd (n : ℕ) (i : Fin n) : |D n i| ≤ decay (1 / 2) n := (abs_of_nonneg (hp n)).le
  have h (f : W → ℝ) (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1) :=
    designCost_gaussian_limit (μ := volume) box_measurable (by simp [box_volume])
      (by simp [box_volume]) (by fun_prop) square_mem_unit hf hb (by simp : |(0:ℝ)| ≤ 1)
      (fair_sample hiid D) hp hd hR hB
  exact ⟨h (fun w => w 0) (by fun_prop) (fun _ hw => abs_coord_le hw 0),
    h (fun w => w 0 * w 1) (by fun_prop) (fun _ hw => abs_prod_le hw)⟩

private theorem near_corner {f : W → ℝ}
    (h : ∀ w ∈ box, 0 ≤ w 0 → w 0 * w 1 ≤ f w) (r : ℝ) (hr : r < 1) :
    ∃ T ⊆ box, MeasurableSet T ∧ 0 < volume T ∧ ∀ w ∈ T, r ≤ f w := by
  obtain ⟨s, hs, hs'⟩ := exists_between
    (show max 0 ((r + 1) / 2) < (1 : ℝ) by simp [show (r + 1) / 2 < 1 by linarith])
  have hs₀ := (le_max_left _ _).trans hs.le
  have hs₂ : r < s ^ 2 := by nlinarith [(le_max_right _ _).trans_lt hs, sq_nonneg (s - 1)]
  let T : Set W := Set.univ.pi fun _ => Set.Icc s 1
  have hT : T ⊆ box := fun w hw i hi => ⟨by linarith [(hw i hi).1], (hw i hi).2⟩
  refine ⟨T, hT, MeasurableSet.univ_pi fun _ => measurableSet_Icc, ?_, ?_⟩
  · change 0 < (Measure.pi fun _ : Fin 2 => volume) T
    unfold T
    rw [Measure.pi_pi, Fin.prod_univ_two]
    simp only [Real.volume_Icc]
    have hp := ENNReal.ofReal_pos.mpr (sub_pos.mpr hs')
    exact ENNReal.mul_pos hp.ne' hp.ne'
  · intro w hw
    have hx := (hw 0 (Set.mem_univ _)).1
    refine hs₂.le.trans (le_trans ?_ (h w (hT hw) (hs₀.trans hx)))
    rw [sq]
    exact mul_le_mul hx (hw 1 (Set.mem_univ _)).1 hs₀ (hs₀.trans hx)

private theorem random_limit {f : W → ℝ} {C : ℕ → Ω → ℝ}
    (hf : Measurable f) (hb : ∀ w ∈ box, |f w| ≤ 1)
    (hfg : ∀ w ∈ box, f w ^ 2 ≤ w 0 ^ 2)
    (h : ∀ w ∈ box, 0 ≤ w 0 → w 0 * w 1 ≤ f w)
    (hd : TendstoInDistribution C atTop (criticalCost f) (fun _ => P) (gaussianReal 0 1)) :
    ∀ c : ℝ, ¬ TendstoInMeasure P C atTop (fun _ => c) := by
  have hμ : volume box ≠ ⊤ := by simp [box_volume]
  have hp : 0 < volume box := by simp [box_volume]
  refine no_constant_limit ?_ ?_ ?_ one_ne_zero hd
  · exact gaussianCost_continuous box_measurable hμ hp (by fun_prop) square_mem_unit hf hb
      (by simp) 1
  · exact gaussianCost_lt_one box_measurable hμ hp (by fun_prop) square_mem_unit hf hb
      (by rw [square_prior_mean]; norm_num) 1 0
  · exact gaussianCost_tendsto_one box_measurable hμ hp (by fun_prop) square_mem_unit hf hb
      hfg (near_corner h) 1

/-- The limiting cost is genuinely random. In particular, neither critical
batch posterior returns to the prior mean or learns the true coefficient. -/
theorem critical_batch_no_constant (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (c : ℝ) :
    (¬ TendstoInMeasure P (knownCost (batch (decay (1 / 2))) Xs) atTop (fun _ => c)) ∧
    (¬ TendstoInMeasure P (latentCost (batch (decay (1 / 2))) Xs) atTop (fun _ => c)) := by
  obtain ⟨hk, hl⟩ := critical_batch_limits hiid
  constructor
  · exact random_limit (by fun_prop) (fun _ hw => abs_coord_le hw 0) (fun _ _ => le_rfl)
      (fun w hw hw₀ => mul_le_of_le_one_right hw₀ (le_trans (le_abs_self _)
        (abs_coord_le hw 1))) hk c
  · refine random_limit (by fun_prop) (fun _ hw => abs_prod_le hw) ?_ (fun _ _ _ => le_rfl) hl c
    intro w hw
    rw [mul_pow]
    exact mul_le_of_le_one_right (sq_nonneg _) (by
      simpa using
        pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le hw 1) 2)

end Rati.SLT.DiscountProbe
