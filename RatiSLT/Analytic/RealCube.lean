/-
Copyright (c) 2026 Rati Contributors, Resolution. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors, Rohan Hitchcock
-/
import SLT.SingularIntegrals.PositiveCube
import SLT.SingularIntegrals.TypeOfAtlas

/-!
# Real density orders on a positive normal crossing chart

The centered cube theorem allows arbitrary nonnegative real density
orders. We fold to the positive orthant without specializing these
orders to natural numbers. Continuous nonnegative units positive
at the origin preserve both volume exponents, even if they vanish
away from the origin.

The folding argument through `read_off` adapts Rohan Hitchcock's
`SLT.SingularIntegrals.PositiveCube` (Apache 2.0).
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.MarkedAtlas.RealCube

open MeasureTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics

/-- The centred cube `[−b, b]^d`. -/
private abbrev centeredCube (d : ℕ) (b : ℝ) : Set (Fin d → ℝ) := Set.pi univ fun _ ↦ Icc (-b) b

/-- The coordinatewise absolute value. -/
private def absMap {d : ℕ} (x : Fin d → ℝ) : Fin d → ℝ := fun j ↦ |x j|

private theorem measurable_absMap {d : ℕ} : Measurable (absMap (d := d)) :=
  Measurable.of_eval fun j ↦ continuous_abs.measurable.comp (measurable_pi_apply j)

private theorem isFiniteMeasure_weightedLine_restrict {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b) :
    IsFiniteMeasure ((Measure.weightedLine h).restrict (Icc (-b) b)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_top_iff_ne_top.mpr (weighted_Icc_ne_top hh hb)⟩

private theorem isFiniteMeasure_weightedLine_restrict_pos {h b : ℝ} (hh : 0 ≤ h) (hb : 0 < b) :
    IsFiniteMeasure ((Measure.weightedLine h).restrict (Icc 0 b)) :=
  ⟨by
    rw [Measure.restrict_apply_univ]
    exact lt_of_le_of_lt (measure_mono (Icc_subset_Icc (by linarith) le_rfl))
      (lt_top_iff_ne_top.mpr (weighted_Icc_ne_top hh hb))⟩

/-- Folding the weighted centred cube onto the positive cube multiplies the measure by `2^d`:
`(weightedPi h) (centeredCube ∩ absMap ⁻¹' S) = 2^d (weightedPi h) (cube ∩ S)`. -/
private theorem weightedPi_centeredCube_inter {d : ℕ} (h : Fin d → ℝ) (hh : ∀ j, 0 ≤ h j) {b : ℝ}
    (hb : 0 < b) {S : Set (Fin d → ℝ)} (hS : MeasurableSet S) :
    Measure.weightedPi h (centeredCube d b ∩ absMap ⁻¹' S) = 2 ^ d * Measure.weightedPi h
        (cube d b ∩ S) := by
  have : ∀ j, IsFiniteMeasure ((Measure.weightedLine (h j)).restrict (Icc (-b) b)) := fun j ↦
    isFiniteMeasure_weightedLine_restrict (hh j) hb
  have : ∀ j, IsFiniteMeasure ((Measure.weightedLine (h j)).restrict (Icc 0 b)) := fun j ↦
    isFiniteMeasure_weightedLine_restrict_pos (hh j) hb
  have hmap : Measure.map absMap ((Measure.weightedPi h).restrict (centeredCube d b))
      = (2 : ℝ≥0∞) ^ d • (Measure.weightedPi h).restrict (cube d b) := by
    rw [centeredCube, Measure.restrict_pi_pi, cube_eq_pi, Measure.restrict_pi_pi]
    have h1 := Measure.pi_map_pi (μ := fun j ↦ (Measure.weightedLine (h j)).restrict (Icc (-b) b))
      (f := fun _ : Fin d ↦ fun x : ℝ ↦ |x|) (fun _ ↦ continuous_abs.measurable.aemeasurable)
    simp only [Measure.map_abs_weightedLine_Icc] at h1
    rw [show (fun x : Fin d → ℝ ↦ fun j ↦ |x j|) = absMap from rfl] at h1
    rw [h1]
    have : ∀ j, IsFiniteMeasure ((2 : ℝ≥0∞) • (Measure.weightedLine (h j)).restrict (Icc 0 b)) :=
      fun j ↦ Measure.smul_finite _ (by simp)
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [smul_apply, Measure.pi_pi, smul_eq_mul]
    simp only [smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
  have h2 : Measure.weightedPi h (centeredCube d b ∩ absMap ⁻¹' S)
      = ((Measure.weightedPi h).restrict (centeredCube d b)) (absMap ⁻¹' S) := by
    rw [Measure.restrict_apply (measurable_absMap hS), inter_comm]
  rw [h2, ← Measure.map_apply measurable_absMap hS, hmap, smul_apply, smul_eq_mul,
    Measure.restrict_apply hS, inter_comm]

/-- The sublevel volume of a function only depends on the measure restricted to the
localization set. -/
private theorem sublevelVol_congr_restrict {α : Type*} [MeasurableSpace α] {μ ν : Measure α}
    {K : Set α}
    (hK : MeasurableSet K) (h : μ.restrict K = ν.restrict K) (f : α → ℝ) (ε : ℝ) :
    sublevelVol μ K f ε = sublevelVol ν K f ε := by
  rw [sublevelVol, sublevelVol, inter_comm, ← Measure.restrict_apply' hK, h,
    Measure.restrict_apply' hK, inter_comm]

/-- **The monomial read-off on the positive cube.** The monomial `∏ u_j^{2k_j}` on `[0, b]^d`
against the density `∏ u_j^{h_j}` has sublevel-volume exponents `λ = min_{k_j > 0} (h_j + 1)/(2k_j)`
and multiplicity the number of coordinates attaining the minimum (coordinates with `k_j = 0`
are spectators). The centred-cube read-off of the volume-scaling library, folded. -/
theorem read_off {d : ℕ} (k : Fin d → ℕ) (h : Fin d → ℝ) (hh : ∀ j, 0 ≤ h j)
    {lam : ℝ}
    (hmin : ∀ j, 0 < k j → lam ≤ (h j + 1) / (2 * k j))
    (hatt : ∃ j, 0 < k j ∧ (h j + 1) / (2 * k j) = lam) {b : ℝ} (hb : 0 < b) :
    HasLLCExponentsOn (volume.withDensity fun u ↦ ENNReal.ofReal (∏ j, u j ^ h j))
      (cube d b) (fun u ↦ ∏ j, u j ^ (2 * k j)) lam
      ((Finset.univ.filter fun j ↦ 0 < k j ∧ (h j + 1) / (2 * k j) = lam).card) := by
  have hcentred := hasLLCExponentsOn_weighted_monomial_support k h hh
    hmin hatt hb
  have hfun : (fun x : Fin d → ℝ ↦ ∏ j, |x j| ^ (2 * k j : ℝ)) = fun u ↦ ∏ j, u j ^ (2 * k j) := by
    funext x
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [show (2 * k j : ℝ) = ((2 * k j : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast,
      (even_two_mul (k j)).pow_abs]
  have hcube : MeasurableSet (cube d b) := measurableSet_Icc
  have hfm : Measurable fun u : Fin d → ℝ ↦ ∏ j, u j ^ (2 * k j) :=
    Finset.measurable_prod _ fun j _ ↦ (measurable_pi_apply j).pow_const _
  -- the fold: sublevel volumes on the centred cube are `2^d` times those on the positive cube
  have hV : sublevelVol (Measure.weightedPi h) (centeredCube d b)
      (fun u ↦ ∏ j, u j ^ (2 * k j)) =ᶠ[𝓝[>] (0 : ℝ)] fun ε ↦ (2 : ℝ) ^ d *
        sublevelVol (Measure.weightedPi h) (cube d b) (fun u ↦ ∏ j, u j ^ (2 * k j))
            ε := by
    refine Eventually.of_forall fun ε ↦ ?_
    simp only [sublevelVol]
    have hS : MeasurableSet {u : Fin d → ℝ | ∏ j, u j ^ (2 * k j) ≤ ε} :=
      measurableSet_le hfm measurable_const
    have hinv : {u : Fin d → ℝ | ∏ j, u j ^ (2 * k j) ≤ ε}
        = absMap ⁻¹' {u : Fin d → ℝ | ∏ j, u j ^ (2 * k j) ≤ ε} := by
      ext x
      simp only [mem_ofPred_eq, mem_preimage, absMap, (even_two_mul _).pow_abs]
    conv_lhs => rw [hinv]
    rw [weightedPi_centeredCube_inter _ hh hb hS, ENNReal.toReal_mul, ENNReal.toReal_pow,
      ENNReal.toReal_ofNat]
  rw [hfun] at hcentred
  have hpos : HasLLCExponentsOn (Measure.weightedPi h) (cube d b)
      (fun u ↦ ∏ j, u j ^ (2 * k j)) lam
      ((Finset.univ.filter fun j ↦ 0 < k j ∧ (h j + 1) / (2 * k j) = lam).card) :=
    (hasLLCExponentsOn_congr_const_mul (by positivity) hV).mp hcentred
  -- change the density to `∏ u_j^{h_j}` on the cube
  have hrestr : (Measure.weightedPi h).restrict (cube d b)
      = (volume.withDensity fun u ↦ ENNReal.ofReal (∏ j, u j ^ h j)).restrict (cube d b) := by
    rw [Measure.weightedPi_eq_withDensity, restrict_withDensity hcube, restrict_withDensity hcube]
    refine withDensity_congr_ae ?_
    filter_upwards [ae_restrict_mem hcube] with u hu
    rw [ENNReal.ofReal_prod_of_nonneg fun j _ ↦ Real.rpow_nonneg (hu.1 j) _]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [abs_of_nonneg (hu.1 j)]
  rw [HasLLCExponentsOn, funext (sublevelVol_congr_restrict hcube hrestr _)] at hpos
  exact hpos

variable {d : ℕ} {b c : ℝ} {F G : (Fin d → ℝ) → ℝ}

private theorem subset (h : b ≤ c) : cube d b ⊆ cube d c := by
  intro x hx
  exact mem_cube.mpr fun j => ⟨(mem_cube.mp hx j).1,(mem_cube.mp hx j).2.trans h⟩

/-- Any density continuous on a compact chart suffices. -/
theorem finite (h : ContinuousOn F (cube d b)) :
    (volume.withDensity fun x => ENNReal.ofReal (F x)) (cube d b) ≠ ∞ := by
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  exact withDensity_ofReal_ne_top measurableSet_Icc isCompact_Icc.measure_lt_top.ne
    (C := C) fun x hx => (le_abs_self _).trans (hC x hx)

/-- A pointwise comparison on a smaller cube controls the entire
sublevel profile. The left density does not need to be measurable
away from its integration domain. -/
theorem compare {K : (Fin d → ℝ) → ℝ} (hm : Measurable K)
    (h : b ≤ c) (hG : ContinuousOn G (cube d c))
    {M : ℝ} (hM : 0 ≤ M) (hFG : ∀ x ∈ cube d b, F x ≤ M * G x) :
    sublevelVol (volume.withDensity fun x => ENNReal.ofReal (F x)) (cube d b) K
      =O[𝓝[>] (0 : ℝ)]
    sublevelVol (volume.withDensity fun x => ENNReal.ofReal (G x)) (cube d c) K := by
  refine IsBigO.of_bound M (Eventually.of_forall fun ε => ?_)
  rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),
    Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _),
    sublevelVol,sublevelVol,← ENNReal.toReal_ofReal hM,← ENNReal.toReal_mul]
  refine ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (ne_top_of_le_ne_top (finite hG) (measure_mono inter_subset_left))) ?_
  have hs : MeasurableSet (cube d b ∩ {x | K x ≤ ε}) :=
    measurableSet_Icc.inter (measurableSet_le hm measurable_const)
  refine le_trans ?_ (mul_le_mul_right (measure_mono
    (inter_subset_inter (subset h) (Set.Subset.refl _))) _)
  rw [withDensity_apply _ hs,withDensity_apply _ hs,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine setLIntegral_mono' hs fun x hx => ?_
  rw [← ENNReal.ofReal_mul hM]
  exact ENNReal.ofReal_le_ofReal (hFG x hx.1)

/-- A continuous weight positive at the origin is bounded below
throughout some smaller full-dimensional cube. -/
theorem inner (hb : 0 < b) (h : ContinuousOn G (cube d b)) (hp : 0 < G 0) :
    ∃ a C, 0 < a ∧ a ≤ b ∧ 0 < C ∧ ∀ x ∈ cube d a, C ≤ G x := by
  have hz : (0 : Fin d → ℝ) ∈ cube d b := mem_cube.mpr fun _ => ⟨le_rfl,hb.le⟩
  have hh := (h 0 hz).eventually (lt_mem_nhds (half_lt_self hp))
  obtain ⟨δ,hδ,hδ'⟩ := Metric.mem_nhdsWithin_iff.mp hh
  refine ⟨min b (δ/2),G 0 / 2,lt_min hb (half_pos hδ),min_le_left _ _,half_pos hp,
    fun x hx => ?_⟩
  have hn : ‖x‖ ≤ δ/2 := by
    refine (pi_norm_le_iff_of_nonneg (half_pos hδ).le).mpr fun j => ?_
    rw [Real.norm_of_nonneg (mem_cube.mp hx j).1]
    exact (mem_cube.mp hx j).2.trans (min_le_right _ _)
  refine le_of_lt (show G 0 / 2 < G x from hδ' ⟨?_,subset (min_le_left _ _) hx⟩)
  rw [Metric.mem_ball,dist_zero_right]
  exact hn.trans_lt (half_lt_self hδ)

/-- Positive continuous units preserve a volume law which is
independent of the size of the cube near zero. -/
theorem mul_unit {K : (Fin d → ℝ) → ℝ} {l m : ℝ} (hm : Measurable K)
    (hb : 0 < b) (hF : ContinuousOn F (cube d b)) (hn : ∀ x ∈ cube d b, 0 ≤ F x)
    (hG : ContinuousOn G (cube d b)) (hp : 0 < G 0)
    (h : ∀ a, 0 < a → a ≤ b →
      HasLLCExponentsOn (volume.withDensity fun x => ENNReal.ofReal (F x)) (cube d a) K l m) :
    HasLLCExponentsOn (volume.withDensity fun x => ENNReal.ofReal (F x * G x))
      (cube d b) K l m := by
  obtain ⟨M,hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hG
  obtain ⟨a,C,ha,hab,hC,hCG⟩ := inner hb hG hp
  constructor
  · refine (compare hm le_rfl hF (le_max_right M 0) ?_).trans (h b hb le_rfl).1
    intro x hx
    have : G x ≤ max M 0 := (le_abs_self _).trans ((hM x hx).trans (le_max_left _ _))
    rw [mul_comm (max M 0)]
    exact mul_le_mul_of_nonneg_left this (hn x hx)
  · refine (h a ha hab).2.trans (compare hm hab (hF.mul hG) (inv_nonneg.mpr hC.le) ?_)
    intro x hx
    rw [inv_mul_eq_div,le_div_iff₀ hC]
    exact mul_le_mul_of_nonneg_left (hCG x hx) (hn x (subset hab hx))

theorem continuous_density (h : Fin d → ℝ) (hh : ∀ j, 0 ≤ h j) :
    Continuous fun x : Fin d → ℝ => ∏ j, x j ^ h j :=
  continuous_finsetProd _ fun j _ =>
    (continuous_apply j).rpow_const fun _ => .inr (hh j)

/-- Real orders and a continuous unit. A cutoff may vanish on a
large part of the cube. Positivity at the origin suffices. -/
theorem weighted (k : Fin d → ℕ) (h : Fin d → ℝ) (hh : ∀ j, 0 ≤ h j)
    {lam : ℝ} (hmin : ∀ j, 0 < k j → lam ≤ (h j + 1) / (2 * k j))
    (hatt : ∃ j, 0 < k j ∧ (h j + 1) / (2 * k j) = lam)
    (hb : 0 < b) (hG : ContinuousOn G (cube d b)) (hp : 0 < G 0) :
    HasLLCExponentsOn (volume.withDensity fun x => ENNReal.ofReal ((∏ j, x j ^ h j) * G x))
      (cube d b) (fun x => ∏ j, x j ^ (2 * k j)) lam
      ((Finset.univ.filter fun j => 0 < k j ∧ (h j + 1) / (2 * k j) = lam).card) :=
  mul_unit (Finset.measurable_prod _ fun j _ => (measurable_pi_apply j).pow_const _) hb
    (continuous_density h hh).continuousOn
    (fun _ hx => Finset.prod_nonneg fun j _ => Real.rpow_nonneg (mem_cube.mp hx j).1 _)
    hG hp fun _ ha _ => read_off k h hh hmin hatt ha

end Rati.SLT.Phase.Basin.MarkedAtlas.RealCube
