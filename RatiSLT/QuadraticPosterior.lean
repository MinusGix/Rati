/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ShiftedQuadratic
import RatiSLT.LossWeight

/-!
# Two information scales at a singular crossing

Consider likelihoods comparable to exp(-(T + A (y + m)²) x²) on the
unit square about zero. The two coefficients and shift can vary with the
experiment. Conditioning on y gives a regular, one-dimensional Laplace
estimate. Integrating the estimates over y gives the additional logarithm
in the evidence. All constants are independent of T, A and m.
-/

noncomputable section
namespace Rati.SLT.ShiftedQuadratic

open SingularLearningTheory MeasureTheory Set Filter
open scoped Topology ENNReal

private abbrev U := Icc (-1 : ℝ) 1

theorem square_exponents :
    HasLLCExponentsOn volume (Icc (-1 : ℝ) 1) (fun x => x ^ 2) (1 / 2) 1 := by
  rw [hasLLCExponentsOn_iff_eventually_bounds]
  refine ⟨2, by norm_num, 2, by norm_num, ?_⟩
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
  have hp := ht.1.le
  have hu := Real.sqrt_le_one.mpr ht.2.le
  have he : U ∩ {x : ℝ | x ^ 2 ≤ t} = Icc (-Real.sqrt t) (Real.sqrt t) := by
    ext x
    change (x ∈ U ∧ x ^ 2 ≤ t) ↔ -Real.sqrt t ≤ x ∧ x ≤ Real.sqrt t
    rw [← abs_le, Real.le_sqrt (abs_nonneg _) hp, sq_abs]
    exact and_iff_right_of_imp fun hx => abs_le.mp
      (((Real.le_sqrt (abs_nonneg x) hp).mpr (by simpa using hx)).trans hu)
  have hv : sublevelVol volume U (fun x => x ^ 2) t = 2 * llcScale (1 / 2) 1 t := by
    rw [sublevelVol, he, Real.volume_Icc, ENNReal.toReal_ofReal (by
      linarith [Real.sqrt_nonneg t]), llcScale, sub_self, Real.rpow_zero, ← Real.sqrt_eq_rpow]
    ring
  exact ⟨hv.ge, hv.le⟩

private theorem scale_eq {t : ℝ} (ht : 0 < t) (k : ℕ) :
    laplaceScale (1 / 2 * (k : ℝ)) 1 t = (Real.sqrt t ^ k)⁻¹ := by
  rw [laplaceScale, sub_self, Real.rpow_zero, mul_one, Real.rpow_neg ht.le,
    Real.rpow_mul_natCast ht.le, Real.sqrt_eq_rpow]

private theorem slice_bounds {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (D : ℝ)
    {μ : Measure ℝ} (hμ : μ U ≠ ⊤) {k : ℕ}
    (h : HasLLCExponentsOn μ U (fun x => x ^ 2) (1 / 2 * (k : ℝ)) 1) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ F : ℝ → ℝ, Continuous F →
      LikelihoodBounds U (fun x => x ^ 2) F c C D t →
      a * (Real.sqrt t ^ k)⁻¹ ≤ (∫ x in U, F x ∂μ) ∧
      (∫ x in U, F x ∂μ) ≤ b * (Real.sqrt t ^ k)⁻¹ := by
  obtain ⟨a, ha, b, hb, he⟩ := uniform_integral_bounds h measurableSet_Icc hμ
    (by fun_prop) (fun _ _ => sq_nonneg _) hc hC D
  refine ⟨a, ha, b, hb, fun t ht F hF hL => ?_⟩
  rw [← scale_eq (by linarith : 0 < t)]
  exact he t ht F hF.measurable hL

/-- One slice estimate, expressed with ordinary volume and a weight. -/
def Slice (g : ℝ → ℝ) (k : ℕ) (c C D : ℝ) : Prop :=
  ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ F : ℝ → ℝ, Continuous F →
    LikelihoodBounds U (fun x => x ^ 2) F c C D t →
    a * (Real.sqrt t ^ k)⁻¹ ≤ (∫ x in U, g x * F x) ∧
    (∫ x in U, g x * F x) ≤ b * (Real.sqrt t ^ k)⁻¹

theorem slices {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (D : ℝ) :
    Slice (fun _ => 1) 1 c C D ∧ Slice (fun x => x ^ 2) 3 c C D := by
  have hμ : volume U ≠ ⊤ := measure_Icc_lt_top.ne
  have h₁ := slice_bounds hc hC D hμ (k := 1) (by simpa using square_exponents)
  have h₂ := weightedPrior_loss square_exponents (by norm_num) measurableSet_Icc hμ
    (by fun_prop) (fun _ _ => sq_nonneg _)
  have hf : weightedPrior volume (fun x : ℝ => x ^ 2) U ≠ ⊤ :=
    weightedPrior_finite (c := 1) measurableSet_Icc hμ (fun x hx => by
      simpa using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2)
  obtain ⟨a, ha, b, hb, he⟩ := slice_bounds hc hC D hf (k := 3) (by
    convert h₂ using 1; norm_num)
  refine ⟨by simpa only [Slice, one_mul] using h₁, a, ha, b, hb, fun t ht F hF hL => ?_⟩
  have hw := he t ht F hF hL
  rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul (s := U)
    (f := fun x => ENNReal.ofReal (x ^ 2)) (by fun_prop)
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ measurableSet_Icc] at hw
  simpa only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul] using hw

/-- Exponential comparisons at the two scales, uniform in both coordinates. -/
def Bounds (T A m c C D : ℝ) (F : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, |x| ≤ 1 → |y| ≤ 1 →
    Real.exp (-D - C * (quad T A m y * x ^ 2)) ≤ F (x, y) ∧
    F (x, y) ≤ Real.exp (D - c * (quad T A m y * x ^ 2))

private theorem compare_inv {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (m : ℝ)
    {y : ℝ} (hy : |y| ≤ 1) (k : ℕ) :
    let d := minimum T A m
    let p := profile (Real.sqrt d) (Real.sqrt (d + A)) k (y - center m)
    p ≤ (Real.sqrt (quad T A m y) ^ k)⁻¹ ∧
    (Real.sqrt (quad T A m y) ^ k)⁻¹ ≤ 4 ^ k * p := by
  have hd := hT.trans_le (minimum_ge hA T m)
  have hp : 0 < quad T A m y := by unfold quad; positivity
  have h := comparison hT hA m hy
  dsimp only [profile]
  constructor
  · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h.1 _)
  · rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), inv_mul_le_iff₀ (by positivity),
      ← mul_pow]
    rw [mul_comm _ 4]
    exact pow_le_pow_left₀ (by positivity) h.2 _

/-- Integrate either direction of a one-dimensional power bound. No
restriction on the shape of the integrand beyond continuity is needed. -/
theorem integrate_slices {T A : ℝ} (hT : 2 ≤ T) (hA : 0 ≤ A) (m : ℝ) (k : ℕ)
    {H : ℝ × ℝ → ℝ} (hc : Continuous H) :
    let d := minimum T A m
    let J := ∫ y in (-1 : ℝ)..1, profile (Real.sqrt d) (Real.sqrt (d + A)) k (y - center m)
    (∀ a ≥ (0 : ℝ), (∀ y ∈ U,
      a * (Real.sqrt (quad T A m y) ^ k)⁻¹ ≤ ∫ x in U, H (x, y)) →
      a * J ≤ ∫ z in U ×ˢ U, H z) ∧
    (∀ b ≥ (0 : ℝ), (∀ y ∈ U,
      (∫ x in U, H (x, y)) ≤ b * (Real.sqrt (quad T A m y) ^ k)⁻¹) →
      (∫ z in U ×ˢ U, H z) ≤ b * 4 ^ k * J) := by
  let d := minimum T A m
  let f y := profile (Real.sqrt d) (Real.sqrt (d + A)) k (y - center m)
  have ht : 0 < T := by linarith
  have hd : 0 < d := ht.trans_le (minimum_ge hA _ _)
  have hf : Continuous f :=
    (profile_cont (by positivity : 0 < Real.sqrt d) (by positivity : 0 < Real.sqrt (d + A)) k).comp
      (continuous_id'.sub continuous_const)
  have hi : IntegrableOn f U := hf.integrableOn_Icc
  let G (y : ℝ) := ∫ x in U, H (x, y)
  have hH : Integrable H ((volume.restrict U).prod (volume.restrict U)) := by
    rw [Measure.prod_restrict]
    exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hG : IntegrableOn G U := hH.integral_prod_right
  have hv : (∫ z in U ×ˢ U, H z) = ∫ y in U, G y := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm H hH]
  dsimp only
  rw [hv, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
    ← integral_Icc_eq_integral_Ioc]
  constructor
  · intro a ha he
    rw [← integral_const_mul]
    exact setIntegral_mono_on (hi.const_mul a) hG measurableSet_Icc fun y hy =>
      (mul_le_mul_of_nonneg_left (compare_inv ht hA m (abs_le.mpr hy) k).1 ha).trans (he y hy)
  · intro b hb he
    rw [← integral_const_mul]
    refine setIntegral_mono_on hG (hi.const_mul (b * 4 ^ k)) measurableSet_Icc fun y hy => ?_
    rw [mul_assoc]
    exact (he y hy).trans (mul_le_mul_of_nonneg_left
      (compare_inv ht hA m (abs_le.mpr hy) k).2 hb)

variable {k : ℕ} {g : ℝ → ℝ} {c C D : ℝ}

/-- Integrate slice comparisons without losing uniformity in the shift.
The second coordinate may be arbitrarily close to a boundary. -/
theorem Slice.integrate (h : Slice g k c C D) (hg : Continuous g) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∀ A ≥ (0 : ℝ), ∀ m F,
      Continuous F → Bounds T A m c C D F →
      let d := minimum T A m
      let J := ∫ y in (-1 : ℝ)..1, profile (Real.sqrt d) (Real.sqrt (d + A)) k (y - center m)
      a * J ≤ (∫ z in U ×ˢ U, g z.1 * F z) ∧ (∫ z in U ×ˢ U, g z.1 * F z) ≤ b * J := by
  obtain ⟨a, ha, b, hb, he⟩ := h
  refine ⟨a, ha, b * 4 ^ k, by positivity, fun T hT A hA m F hF hL => ?_⟩
  have lift := integrate_slices hT hA m k ((hg.comp continuous_fst).mul hF)
  have step (y : ℝ) (hy : y ∈ U) := he (quad T A m y)
    (hT.trans (le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _))))
    (fun x => F (x, y)) (hF.comp (continuous_id'.prodMk continuous_const))
    (by
      intro x hx
      rw [mul_left_comm (quad T A m y) C, mul_left_comm (quad T A m y) c]
      exact hL x y (abs_le.mpr hx) (abs_le.mpr hy))
  exact ⟨lift.1 a ha.le fun y hy => (step y hy).1, lift.2 b hb.le fun y hy => (step y hy).2⟩

/-- Both partition functions with their exact two-scale orders. -/
theorem partition_bounds (hc : 0 < c) (hC : 0 < C) (D : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ u > (0 : ℝ), ∃ v > (0 : ℝ),
    ∀ T ≥ (2 : ℝ), ∀ A ≥ (0 : ℝ), ∀ m F, Continuous F → Bounds T A m c C D F →
      let d := minimum T A m
      a * evidence d A ≤ (∫ z in U ×ˢ U, F z) ∧
      (∫ z in U ×ˢ U, F z) ≤ b * evidence d A ∧
      u * second d A ≤ (∫ z in U ×ˢ U, z.1 ^ 2 * F z) ∧
      (∫ z in U ×ˢ U, z.1 ^ 2 * F z) ≤ v * second d A := by
  obtain ⟨h, h'⟩ := slices hc hC D
  obtain ⟨a, ha, b, hb, h₁⟩ := h.integrate continuous_const
  obtain ⟨u, hu, v, hv, h₂⟩ := h'.integrate (by fun_prop)
  refine ⟨a * (1 / 2), by positivity, b * 4, by positivity, u * (1 / 4), by positivity,
    v * 4, by positivity, fun T hT A hA m F hF hL => ?_⟩
  have hd := lt_of_lt_of_le (show 0 < T by linarith) (minimum_ge hA T m)
  have he := evidence_profile hd hA (center_mem m)
  have hs := second_profile hd hA (center_mem m)
  have ht := h₁ _ hT _ hA _ F hF hL
  simp only [one_mul] at ht
  have ht' := h₂ _ hT _ hA _ F hF hL
  dsimp only
  rw [mul_assoc, mul_assoc b, mul_assoc u, mul_assoc v]
  exact ⟨(mul_le_mul_of_nonneg_left he.1 ha.le).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_left he.2 hb.le),
    (mul_le_mul_of_nonneg_left hs.1 hu.le).trans ht'.1,
    ht'.2.trans (mul_le_mul_of_nonneg_left hs.2 hv.le)⟩

def rate (T A m : ℝ) :=
  let d := minimum T A m
  (d * Real.log (2 + A / d))⁻¹

theorem rate_pos {T A : ℝ} (hT : 0 < T) (hA : 0 ≤ A) (m : ℝ) : 0 < rate T A m := by
  have hd := hT.trans_le (minimum_ge hA T m)
  exact inv_pos.mpr (mul_pos hd (Real.log_pos (by linarith only [div_nonneg hA hd.le])))

/-- Uniform posterior rate, including zero columns and arbitrary shifts. -/
theorem posterior_bounds (hc : 0 < c) (hC : 0 < C) (D : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ T ≥ (2 : ℝ), ∀ A ≥ (0 : ℝ), ∀ m F,
      Continuous F → Bounds T A m c C D F →
      a * rate T A m ≤ posteriorMean volume (U ×ˢ U) (fun z => z.1 ^ 2) F ∧
      posteriorMean volume (U ×ˢ U) (fun z => z.1 ^ 2) F ≤ b * rate T A m := by
  obtain ⟨a, ha, b, hb, u, hu, v, hv, he⟩ := partition_bounds hc hC D
  refine ⟨u / b, by positivity, v / a, by positivity, fun T hT A hA m F hF hL => ?_⟩
  have hd := lt_of_lt_of_le (show 0 < T by linarith) (minimum_ge hA T m)
  have hp := evidence_pos hd hA
  have hq := second_pos hd hA
  obtain ⟨h₁, h₂, h₃, h₄⟩ := he _ hT _ hA _ F hF hL
  have hr : rate T A m = second (minimum T A m) A / evidence (minimum T A m) A := by
    have hlog := Real.log_pos (show 1 < 2 + A / minimum T A m by
      linarith only [div_nonneg hA hd.le])
    unfold rate second evidence
    dsimp only
    field_simp
  rw [posteriorMean, hr, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ ((mul_pos hu hq).le.trans h₃) h₃ ((mul_pos ha hp).trans_le h₁) h₂,
    div_le_div₀ (mul_pos hv hq).le h₄ (mul_pos ha hp) h₁⟩

end Rati.SLT.ShiftedQuadratic
