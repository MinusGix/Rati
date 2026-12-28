/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ProbeRates
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# From the product signal to a single coordinate

For the uniform prior on the square, knowledge of xy alone does not
identify x. At the crossing there is nevertheless a geometric implication:
for *any* positive continuous likelihood depending on xy, concentration of
the product at zero forces concentration of both coordinates at zero.
-/

noncomputable section
namespace Rati.SLT.ProbeRates
open MeasureTheory Set Filter
open scoped Topology

private abbrev U := Icc (-1 : ℝ) 1

theorem box_integrals (H : ℝ → ℝ → ℝ) (hc : Continuous (Function.uncurry H)) :
    (∫ w in box, H (w 0) (w 1)) =
      (∫ x in Icc (-1 : ℝ) 1, ∫ y in Icc (-1 : ℝ) 1, H x y) ∧
    IntegrableOn (fun x => ∫ y in Icc (-1 : ℝ) 1, H x y) (Icc (-1 : ℝ) 1) := by
  let e := MeasurableEquiv.finTwoArrow (α := ℝ)
  have hbox : e ⁻¹' (U ×ˢ U) = box := by
    ext w
    simp only [box, mem_univ_pi, Fin.forall_fin_two, mem_preimage, mem_prod]
    rfl
  have hI : IntegrableOn (Function.uncurry H) (U ×ˢ U) (volume.prod volume) :=
    hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  constructor
  · have he := (volume_preserving_finTwoArrow ℝ).setIntegral_preimage_emb
      e.measurableEmbedding (Function.uncurry H) (U ×ˢ U)
    rw [hbox] at he
    exact he.trans (setIntegral_prod _ hI)
  · unfold IntegrableOn at hI
    rw [← Measure.prod_restrict] at hI
    exact hI.integral_prod_left

/-- Integrating out the second coordinate gives a factor 1/|x|
and restricts the signal to [-|x|,|x|]. The identity includes x = 0. -/
private theorem product_slice (F : ℝ → ℝ) (x : ℝ) :
    |x| * (∫ y in U, F (x * y)) = ∫ v in Icc (-|x|) |x|, F v := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),
    ← intervalIntegral.integral_of_le (neg_le_self (abs_nonneg x))]
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx, intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one]
  · rw [abs_of_nonpos hx, neg_mul, intervalIntegral.mul_integral_comp_mul_left,
      mul_neg_one, mul_one, neg_neg, intervalIntegral.integral_symm (-x) x]

variable {δ : ℝ} {F : ℝ → ℝ}

/-- The likelihood integral in the parameter square dominates the
small-signal integral by a logarithmic factor. -/
private theorem evidence_lower (hF : Continuous F) (hn : ∀ v, 0 ≤ F v)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    (-Real.log δ) * (∫ v in Icc (-δ) δ, F v) ≤ ∫ w in box, F (w 0 * w 1) := by
  obtain ⟨he, hi⟩ := box_integrals (fun x y => F (x * y)) (by unfold Function.uncurry; fun_prop)
  have hsub : Icc δ 1 ⊆ U := Icc_subset_Icc (by linarith) le_rfl
  have hi' : IntegrableOn (fun x : ℝ => x⁻¹) (Icc δ 1) :=
    ((continuousOn_id (s := Icc δ 1)).inv₀
      (fun x hx => (hδ.trans_le hx.1).ne')).integrableOn_compact isCompact_Icc
  have hlog : -Real.log δ = ∫ x in Icc δ 1, x⁻¹ := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hδ'.le,
      integral_inv (by simp [uIcc_of_le hδ'.le, hδ.not_ge]), one_div, Real.log_inv]
  rw [he, hlog, ← integral_mul_const]
  refine (setIntegral_mono_on (hi'.mul_const _) (hi.mono_set hsub) measurableSet_Icc ?_).trans
    (setIntegral_mono_set hi (Eventually.of_forall fun _ => integral_nonneg fun _ => hn _)
      (Eventually.of_forall hsub))
  intro x hx
  have hx' := hδ.trans_le hx.1
  rw [inv_mul_le_iff₀ hx']
  have hs : Icc (-δ) δ ⊆ Icc (-|x|) |x| := by
    rw [abs_of_pos hx']
    exact Icc_subset_Icc (neg_le_neg hx.1) hx.1
  have hsx := product_slice F x
  nth_rw 1 [abs_of_pos hx'] at hsx
  rw [hsx]
  exact setIntegral_mono_set (hF.continuousOn.integrableOn_compact isCompact_Icc)
    (Eventually.of_forall hn) (Eventually.of_forall hs)

private theorem slice_upper (hF : Continuous F) (hn : ∀ v, 0 ≤ F v) (hδ : 0 < δ)
    {x : ℝ} (hx : x ∈ U) :
    (∫ y in U, x ^ 2 * F (x * y)) ≤ (∫ v in Icc (-δ) δ, F v) +
      (δ ^ 2)⁻¹ * (∫ y in U, (x * y) ^ 2 * F (x * y)) := by
  let G := (Icc (-δ) δ).indicator F
  have hG (v : ℝ) : 0 ≤ G v := indicator_nonneg (fun _ _ => hn _) v
  have hiG : Integrable G := (hF.continuousOn.integrableOn_compact
    (isCompact_Icc (a := -δ) (b := δ))).integrable_indicator measurableSet_Icc
  have hs : x ^ 2 * (∫ y in U, G (x * y)) ≤ ∫ v in Icc (-δ) δ, F v := by
    rw [← sq_abs, sq, mul_assoc, product_slice,
      ← integral_indicator (s := Icc (-δ) δ) (f := F) measurableSet_Icc]
    refine (mul_le_of_le_one_left (integral_nonneg fun _ => hG _) (abs_le.mpr hx)).trans ?_
    exact setIntegral_le_integral hiG (Eventually.of_forall hG)
  have hcomp : Continuous (fun y => F (x * y)) := by fun_prop
  have hlim : IntegrableOn (fun y => G (x * y)) U := by
    refine (hcomp.continuousOn.integrableOn_compact isCompact_Icc).mono'
      (((hF.measurable.indicator measurableSet_Icc).comp (by fun_prop :
        Measurable (fun y => x * y))).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG _)]
    exact indicator_le_self' (fun v _ => hn v) _
  have hj : IntegrableOn (fun y => (x * y) ^ 2 * F (x * y)) U :=
    (show Continuous (fun y => (x * y) ^ 2 * F (x * y)) by
      fun_prop).continuousOn.integrableOn_compact
      isCompact_Icc
  refine le_trans ?_ (add_le_add hs le_rfl)
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hlim.const_mul _)
    (hj.const_mul _)]
  refine setIntegral_mono_on
    ((hcomp.continuousOn.integrableOn_compact isCompact_Icc).const_mul _)
    ((hlim.const_mul _).add (hj.const_mul _)) measurableSet_Icc ?_
  intro y _
  by_cases h : x * y ∈ Icc (-δ) δ
  · unfold G
    rw [indicator_of_mem h]
    exact le_add_of_nonneg_right
      (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (hn _)))
  · have hl : δ < |x * y| := lt_of_not_ge fun hle => h (abs_le.mp hle)
    have hsq : δ ^ 2 ≤ (x * y) ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ hδ.le hl.le 2
    have hx' : x ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_le.mpr hx) 2
    refine le_add_of_nonneg_of_le (mul_nonneg (sq_nonneg _) (hG _)) ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hx'.trans
      ((le_inv_mul_iff₀ (sq_pos_of_pos hδ)).mpr (by simpa using hsq))) (hn _)

private theorem numerator_upper (hF : Continuous F) (hn : ∀ v, 0 ≤ F v) (hδ : 0 < δ) :
    (∫ w in box, w 0 ^ 2 * F (w 0 * w 1)) ≤
      2 * (∫ v in Icc (-δ) δ, F v) +
      (δ ^ 2)⁻¹ * (∫ w in box, (w 0 * w 1) ^ 2 * F (w 0 * w 1)) := by
  obtain ⟨he, hi⟩ := box_integrals (fun x y => x ^ 2 * F (x * y))
    (by unfold Function.uncurry; fun_prop)
  obtain ⟨he', hi'⟩ := box_integrals (fun x y => (x * y) ^ 2 * F (x * y))
    (by unfold Function.uncurry; fun_prop)
  have hc : (∫ _x in U, ∫ v in Icc (-δ) δ, F v) = 2 * (∫ v in Icc (-δ) δ, F v) := by
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc]
    norm_num
  have hfin : IsFiniteMeasure (volume.restrict U) := by unfold U; infer_instance
  rw [he, he', ← hc, ← integral_const_mul, ← integral_add (integrable_const _) (hi'.const_mul _)]
  exact setIntegral_mono_on hi ((integrable_const _).add (hi'.const_mul _))
    measurableSet_Icc (fun _ hx => slice_upper hF hn hδ hx)

/-- A deterministic loss comparison, independent of the sampling model
and the strength of the data. -/
theorem coordinate_cost_le (hF : Continuous F) (hn : ∀ v, 0 ≤ F v)
    (hδ : 0 < δ) (hδ' : δ < 1) :
    posteriorMean volume box (fun w => w 0 ^ 2) (fun w => F (w 0 * w 1)) ≤
      2 / (-Real.log δ) + (δ ^ 2)⁻¹ *
      posteriorMean volume box base (fun w => F (w 0 * w 1)) := by
  let D := ∫ w in box, F (w 0 * w 1)
  let A := ∫ v in Icc (-δ) δ, F v
  have hlog : 0 < -Real.log δ := neg_pos.mpr (Real.log_neg hδ hδ')
  have hD : 0 ≤ D := integral_nonneg fun _ => hn _
  unfold posteriorMean
  simp_rw [show base = (fun w : W => (w 0 * w 1) ^ 2) by ext; simp [base, mul_pow]]
  rcases hD.eq_or_lt with hd | hd
  · unfold D at hd
    simp only [← hd, div_zero, mul_zero, add_zero]
    exact div_nonneg (by norm_num) hlog.le
  rw [← mul_div_assoc, div_le_iff₀ hd, add_mul, div_mul_cancel₀ _ hd.ne']
  refine (numerator_upper hF hn hδ).trans (add_le_add ?_ le_rfl)
  have he : (-Real.log δ) * A ≤ D := evidence_lower hF hn hδ hδ'
  rw [div_mul_eq_mul_div, le_div_iff₀ hlog]
  linarith only [he]

/-- Pass from product to coordinate recovery. The inequality may hold
on individual records or after averaging over data. -/
theorem coordinate_tendsto_of_bound {X Y : ℕ → ℝ} (hn : ∀ n, 0 ≤ X n)
    (hbound : ∀ n, ∀ {δ : ℝ}, 0 < δ → δ < 1 →
      X n ≤ 2 / (-Real.log δ) + (δ ^ 2)⁻¹ * Y n)
    (ht : Tendsto Y atTop (𝓝 0)) : Tendsto X atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ h => Eventually.of_forall fun n => h.trans_le (hn n), ?_⟩
  intro ε hε
  let δ := Real.exp (-(4 / ε))
  have hδ : 0 < δ := Real.exp_pos _
  have hδ' : δ < 1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity))
  have he : 2 / (-Real.log δ) = ε / 2 := by
    unfold δ
    rw [Real.log_exp, neg_neg]
    field_simp
    norm_num
  have hl := ht.const_mul (δ ^ 2)⁻¹
  rw [mul_zero] at hl
  filter_upwards [hl.eventually (gt_mem_nhds (half_pos hε))] with n h
  refine (hbound n hδ hδ').trans_lt ?_
  rw [he]
  exact (add_lt_add_right h (ε / 2)).trans_eq (add_halves ε)

theorem coordinate_cost_tendsto_zero {L : ℕ → ℝ → ℝ}
    (hc : ∀ n, Continuous (L n)) (hn : ∀ n v, 0 ≤ L n v)
    (ht : Tendsto (fun n => posteriorMean volume box base
      (fun w => L n (w 0 * w 1))) atTop (𝓝 0)) :
    Tendsto (fun n => posteriorMean volume box (fun w => w 0 ^ 2)
      (fun w => L n (w 0 * w 1))) atTop (𝓝 0) := by
  refine coordinate_tendsto_of_bound (fun _ =>
    div_nonneg (integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (hn _ _))
      (integral_nonneg fun _ => hn _ _)) ?_ ht
  exact fun n _ hδ hδ' => coordinate_cost_le (hc n) (hn n) hδ hδ'

end Rati.SLT.ProbeRates
