/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PolynomialMass
import RatiSLTExamples.SignalConsistency
import RatiSLTExamples.HistoryBoundary

/-!
# Prior support for unknown speeds

For arbitrary dependence, almost every truth satisfies the joint
mass condition. For an independent speed, we also check it at every
reward, including boundary points, for both reward models.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Metric Set ProbeRates
open scoped Topology ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {f α : U → ℝ}
  {x b r : ℝ} {ν : Measure ℝ}

theorem thick_iff (hf : Measurable f) (ha : Measurable α) :
    Thick μ f α x b ↔ PolynomialMass (μ.map fun w => (f w, α w)) (x,b) := by
  have he (s : ℝ) : (μ.map fun w => (f w, α w)).real (closedBall (x,b) s) =
      μ.real (near f α x b s) := by
    rw [measureReal_def, Measure.map_apply (hf.prodMk ha) measurableSet_closedBall,
      measureReal_def]
    congr 2
    ext w
    simp only [near, mem_preimage, mem_closedBall, Prod.dist_eq, max_le_iff,
      Real.dist_eq, mem_ofPred_eq]
  simp only [Thick, PolynomialMass, he]

theorem ae_thick [IsFiniteMeasure μ] (hf : Measurable f) (ha : Measurable α) :
    ∀ᵐ w ∂μ, Thick μ f α (f w) (α w) := by
  have he := ae_of_ae_map (hf.prodMk ha).aemeasurable
    (ae_polynomialMass (μ.map fun w => (f w, α w)))
  exact he.mono fun _ hw => (thick_iff hf ha).mpr hw

theorem thick_joint [IsFiniteMeasure ν] {S : Set U} (hS : μ S ≠ ⊤)
    (hb : PolynomialMass ν b) {q : ℕ}
    (he : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ T : Set U, MeasurableSet T ∧ T ⊆ S ∧
      r ^ q ≤ μ.real T ∧ ∀ u ∈ T, |f u - x| ≤ r) :
    Thick (joint μ S ν) (fun w => f w.1) Prod.snd x b := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hS
  obtain ⟨p, hp⟩ := hb
  refine ⟨q+p, ?_⟩
  filter_upwards [he, hp, self_mem_nhdsWithin] with r hr ht hr'
  have h₀ : 0 < r := hr'
  obtain ⟨T, hT, hs, hu, hw⟩ := hr
  change _ ≤ ((μ.restrict S).prod ν).real _
  refine le_trans ?_ (measureReal_mono (s₁ := T ×ˢ closedBall b r) ?_)
  · rw [pow_add, measureReal_def, Measure.prod_prod, Measure.restrict_apply hT,
      inter_eq_self_of_subset_left hs, ENNReal.toReal_mul]
    exact mul_le_mul hu ht (by positivity) measureReal_nonneg
  · intro w h
    exact ⟨hw w.1 h.1, by simpa only [mem_closedBall, Real.dist_eq] using h.2⟩

def segment (x r : ℝ) := Icc (max (-1) (x - r)) (min 1 (x + r))

theorem segment_sub (x r : ℝ) : segment x r ⊆ Icc (-1) 1 :=
  Icc_subset_Icc (le_max_left _ _) (min_le_left _ _)

theorem segment_radius {y : ℝ} (hy : y ∈ segment x r) : |y - x| ≤ r := by
  have hl := (max_le_iff.mp hy.1).2
  have hu := (le_min_iff.mp hy.2).2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem segment_lower (hx : |x| ≤ 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    r ≤ volume.real (segment x r) := by
  obtain ⟨hl, hu⟩ := abs_le.mp hx
  rw [segment, Real.volume_real_Icc]
  refine le_trans ?_ (le_max_left _ _)
  rw [le_sub_iff_add_le, le_min_iff]
  constructor <;> rw [← le_sub_iff_add_le', max_le_iff] <;>
    constructor <;> linarith only [hr.1, hr.2, hl, hu]

theorem direct_thick [IsFiniteMeasure ν] (hb : PolynomialMass ν b) (hx : |x| ≤ 1) :
    Thick (joint volume (Icc (-1 : ℝ) 1) ν) Prod.fst Prod.snd x b := by
  refine thick_joint (f := id) isCompact_Icc.measure_lt_top.ne hb (q := 1) ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  exact ⟨segment x r, measurableSet_Icc, segment_sub _ _,
    by simpa only [pow_one] using segment_lower hx (Ioo_subset_Icc_self hr),
    fun _ hw => segment_radius hw⟩

theorem latent_thick [IsFiniteMeasure ν] (hb : PolynomialMass ν b) (hx : |x| ≤ 1) :
    Thick (joint volume box ν) (fun w => w.1 0 * w.1 1) Prod.snd x b := by
  refine thick_joint (f := fun w : W => w 0 * w 1) box_finite hb (q := 3) ?_
  filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4)] with r hr
  let c : W := ![x, 1]
  let T := univ.pi fun i => segment (c i) (r/2)
  have hs : T ⊆ box := fun w hw i hi => segment_sub _ _ (hw i hi)
  refine ⟨T, MeasurableSet.univ_pi fun _ => measurableSet_Icc, hs, ?_, ?_⟩
  · have hu : r / 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    change r ^ 3 ≤ ((Measure.pi fun _ : Fin 2 => volume) T).toReal
    unfold T
    rw [Measure.pi_pi, Fin.prod_univ_two, ENNReal.toReal_mul]
    refine le_trans ?_ (mul_le_mul (segment_lower hx hu)
      (segment_lower (le_of_eq abs_one) hu) hu.1 measureReal_nonneg)
    linarith only [mul_le_mul_of_nonneg_left hr.2.le (sq_nonneg r)]
  · intro w hw
    have h₁ : |w 0 - x| ≤ r / 2 := segment_radius (hw 0 (mem_univ _))
    have h₂ : |w 1 - 1| ≤ r / 2 := segment_radius (hw 1 (mem_univ _))
    rw [show w 0 * w 1 - x = (w 0 - x) + w 0 * (w 1 - 1) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    exact (add_le_add h₁ ((mul_le_of_le_one_left (abs_nonneg _)
      (abs_coord_le (hs hw) 0)).trans h₂)).trans_eq (add_halves _)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
