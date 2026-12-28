/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.CentralLimitTheorem

/-!
# A central limit theorem for bounded triangular arrays

The terms in a row are independent and centered. A common bound on their
absolute values goes to zero and the sum of their second moments converges.
No assumption links two different rows. We compare characteristic functions
one factor at a time, keeping a finite-sample error estimate.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory ProbabilityTheory Filter Finset Complex
open scoped NNReal Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {r : ℝ} {X : Ω → ℝ}

private theorem exp_imag_error {x : ℝ} (hx : |x| ≤ r) (hr : r ≤ 1) :
    ‖cexp (x * I) - (1 + I * x - (1 / 2 : ℂ) * ↑(x ^ 2))‖ ≤
      Real.exp 1 * r * x ^ 2 := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp (x * I) 3
  have ht : ∑ m ∈ range 3, ((x : ℂ) * I) ^ m / m.factorial =
      1 + I * x - (1 / 2 : ℂ) * ↑(x ^ 2) := by
    norm_num [sum_range_succ, Nat.factorial, mul_pow, I_sq]
    ring
  rw [ht, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_I, mul_one] at h
  refine h.trans ?_
  calc
    _ = Real.exp |x| * |x| * x ^ 2 := by
      rw [pow_succ, sq_abs]
      ring
    _ ≤ _ := by gcongr; exact hx.trans hr

private theorem exp_variance_error {v : ℝ} (hv : 0 ≤ v) (hvr : v ≤ r ^ 2)
    (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    ‖(1 - (1 / 2 : ℂ) * v) - cexp (-(v : ℂ) / 2)‖ ≤ r * v := by
  have hv' : v ≤ r := hvr.trans (by nlinarith)
  have hn : ‖(-(v : ℂ) / 2)‖ = v / 2 := by simp [abs_of_nonneg hv]
  rw [norm_sub_rev, show cexp (-(v : ℂ) / 2) - (1 - (1 / 2 : ℂ) * v) =
    cexp (-(v : ℂ) / 2) - 1 - (-(v : ℂ) / 2) by ring]
  refine (Complex.norm_exp_sub_one_sub_id_le (by rw [hn]; linarith)).trans ?_
  rw [hn]
  nlinarith [mul_le_mul_of_nonneg_right hv' hv]

private theorem centered_charFun_error (hm : Measurable X) (h0 : (∫ ω, X ω ∂P) = 0)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ r) (hr₀ : 0 ≤ r) (hr : r ≤ 1) :
    ‖charFun (P.map X) 1 - cexp (-↑(∫ ω, X ω ^ 2 ∂P) / 2)‖ ≤
      (Real.exp 1 + 1) * r * (∫ ω, X ω ^ 2 ∂P) := by
  have hi : Integrable X P :=
    (integrable_const r).mono' hm.aestronglyMeasurable (by simpa using hb)
  have hb' : ∀ᵐ ω ∂P, X ω ^ 2 ≤ r ^ 2 := by
    filter_upwards [hb] with ω hω
    simpa using pow_le_pow_left₀ (abs_nonneg _) hω 2
  have hi' : Integrable (fun ω => X ω ^ 2) P :=
    (integrable_const (r ^ 2)).mono' (by fun_prop) (by simpa using hb')
  have hv : 0 ≤ ∫ ω, X ω ^ 2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hvr : (∫ ω, X ω ^ 2 ∂P) ≤ r ^ 2 := by
    simpa using integral_mono_ae hi' (integrable_const _) hb'
  have he : Integrable (fun ω => cexp (X ω * I)) P := by
    exact Integrable.of_bound (f := fun ω => cexp (X ω * I))
      (Complex.continuous_exp.measurable.comp
        ((Complex.continuous_ofReal.measurable.comp hm).mul_const I)).aestronglyMeasurable 1
      (Eventually.of_forall fun ω => (norm_exp_ofReal_mul_I (X ω)).le)
  have h₁ : Integrable (fun ω => I * X ω) P := (hi.ofReal (𝕜 := ℂ)).const_mul I
  have h₂ : Integrable (fun ω => (1 / 2 : ℂ) * ↑(X ω ^ 2)) P :=
    (hi'.ofReal (𝕜 := ℂ)).const_mul (1 / 2)
  let F (ω : Ω) := cexp (X ω * I) - (1 + I * X ω - (1 / 2 : ℂ) * ↑(X ω ^ 2))
  let G (ω : Ω) := Real.exp 1 * r * X ω ^ 2
  have hiG : Integrable G P := hi'.const_mul (Real.exp 1 * r)
  have hbnd : ∀ᵐ ω ∂P, ‖F ω‖ ≤ G ω := by
    filter_upwards [hb] with ω hω using exp_imag_error (x := X ω) hω hr
  have h := norm_integral_le_of_norm_le (f := F) hiG hbnd
  unfold F G at h
  have ha : Integrable (fun ω => 1 + I * X ω) P := (integrable_const (1 : ℂ)).add h₁
  have hs : Integrable (fun ω => 1 + I * X ω - (1 / 2 : ℂ) * ↑(X ω ^ 2)) P := ha.sub h₂
  rw [integral_sub he hs, integral_sub ha h₂, integral_add (integrable_const (1 : ℂ)) h₁,
    integral_const, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_complex_ofReal, integral_complex_ofReal, h0] at h
  simp only [probReal_univ, one_smul, ofReal_zero, mul_zero, add_zero] at h
  rw [charFun_apply_real, integral_map hm.aemeasurable (by fun_prop)]
  simp only [ofReal_one, one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1 - (1 / 2 : ℂ) * ↑(∫ ω, X ω ^ 2 ∂P)) _).trans ?_
  exact (add_le_add h (exp_variance_error hv hvr hr₀ hr)).trans_eq (by ring)

private theorem norm_prod_diff (s : Finset ι) {a b : ι → ℂ}
    (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1) :
    ‖(∏ i ∈ s, a i) - (∏ i ∈ s, b i)‖ ≤ ∑ i ∈ s, ‖a i - b i‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [prod_insert hj, prod_insert hj, sum_insert hj]
    refine (norm_sub_le_norm_sub_add_norm_sub _ (b j * ∏ i ∈ s, a i) _).trans ?_
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul]
    exact add_le_add
      (mul_le_of_le_one_right (norm_nonneg _) ((s.norm_prod_le _).trans
        (prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => ha i))))
      ((mul_le_of_le_one_left (norm_nonneg _) (hb j)).trans ih)

private theorem charFun_error_single {t : ℝ}
    (hm : Measurable X) (h0 : (∫ ω, X ω ∂P) = 0)
    (hb : ∀ᵐ ω ∂P, |X ω| ≤ r) (hr₀ : 0 ≤ r) (hr : |t| * r ≤ 1) :
    ‖charFun (P.map X) t - cexp (-↑(∫ ω, X ω ^ 2 ∂P) * t ^ 2 / 2)‖ ≤
      (Real.exp 1 + 1) * (|t| * r) * t ^ 2 * (∫ ω, X ω ^ 2 ∂P) := by
  have h := centered_charFun_error (P := P) (X := fun ω => t * X ω)
    (by fun_prop) (by rw [integral_const_mul, h0, mul_zero])
    (hb.mono fun ω hω => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hω (abs_nonneg _))
    (mul_nonneg (abs_nonneg _) hr₀) hr
  simp_rw [charFun_map_mul_comp hm.aemeasurable, mul_one, mul_pow, integral_const_mul,
    ofReal_mul, ofReal_pow] at h
  rw [mul_assoc ((Real.exp 1 + 1) * (|t| * r)), neg_mul, mul_comm (↑(∫ ω, X ω ^ 2 ∂P) : ℂ)]
  exact h

/-- Gaussian approximation to the characteristic function of a sum of
independent centered terms bounded by r. -/
theorem charFun_error_bounded_sum [Fintype ι] {Y : ι → Ω → ℝ} {t : ℝ}
    (hm : ∀ i, Measurable (Y i)) (hi : iIndepFun Y P) (h0 : ∀ i, (∫ ω, Y i ω ∂P) = 0)
    (hb : ∀ i, ∀ᵐ ω ∂P, |Y i ω| ≤ r) (hr₀ : 0 ≤ r) (hr : |t| * r ≤ 1) :
    let V := ∑ i, ∫ ω, Y i ω ^ 2 ∂P
    ‖charFun (P.map (fun ω => ∑ i, Y i ω)) t - cexp (-↑V * t ^ 2 / 2)‖ ≤
      (Real.exp 1 + 1) * (|t| * r) * t ^ 2 * V := by
  let v (i : ι) := ∫ ω, Y i ω ^ 2 ∂P
  have hv (i : ι) : 0 ≤ v i := integral_nonneg fun _ => sq_nonneg _
  let a (i : ι) := charFun (P.map (Y i)) t
  let b (i : ι) := cexp (-↑(v i) * t ^ 2 / 2)
  have ha (i : ι) : ‖a i‖ ≤ 1 := by
    have : IsProbabilityMeasure (P.map (Y i)) :=
      (Measure.isProbabilityMeasure_map_iff (hm i).aemeasurable).mpr inferInstance
    exact norm_charFun_le_one _
  have hc (i : ι) : ‖b i‖ ≤ 1 := by
    unfold b
    rw [Complex.norm_exp, Real.exp_le_one_iff]
    have he : -↑(v i) * (t : ℂ) ^ 2 / 2 = ↑(-(v i) * t ^ 2 / 2 : ℝ) := by push_cast; rfl
    rw [he, ofReal_re]
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hv i)) (sq_nonneg _)) (by norm_num)
  dsimp only
  rw [(hi.restrict univ).charFun_map_fun_finsetSum_eq_prod (fun i _ => (hm i).aemeasurable),
    Finset.prod_apply (M := fun _ : ℝ => ℂ) t, ofReal_sum, ← sum_neg_distrib, sum_mul, sum_div,
    Complex.exp_sum, mul_sum]
  refine (norm_prod_diff univ ha hc).trans (sum_le_sum fun i _ => ?_)
  exact charFun_error_single (hm i) (h0 i) (hb i) hr₀ hr

/-- A bounded triangular array CLT. The variance may have a zero limit.
Only within-row independence is required. -/
theorem bounded_array_clt {A J : ℕ → Type*} [∀ n, MeasurableSpace (A n)]
    [∀ n, Fintype (J n)] {Q : (n : ℕ) → Measure (A n)} [∀ n, IsProbabilityMeasure (Q n)]
    {Y : (n : ℕ) → J n → A n → ℝ} {R : ℕ → ℝ} {b : ℝ≥0}
    (hm : ∀ n i, Measurable (Y n i)) (hi : ∀ n, iIndepFun (Y n) (Q n))
    (h0 : ∀ n i, (∫ ω, Y n i ω ∂Q n) = 0)
    (hb : ∀ n i, ∀ᵐ ω ∂Q n, |Y n i ω| ≤ R n)
    (hr₀ : ∀ n, 0 ≤ R n) (hr : Tendsto R atTop (𝓝 0))
    (hv : Tendsto (fun n => ∑ i, ∫ ω, Y n i ω ^ 2 ∂Q n) atTop (𝓝 (b : ℝ))) :
    TendstoInDistribution (fun n ω => ∑ i, Y n i ω) atTop id Q (gaussianReal 0 b) where
  forall_aemeasurable n := (Finset.measurable_fun_sum _ fun i _ => hm n i).aemeasurable
  tendsto := by
    apply ProbabilityMeasure.tendsto_iff_tendsto_charFun.mpr
    intro t
    let V (n : ℕ) := ∑ i, ∫ ω, Y n i ω ^ 2 ∂Q n
    let F (n : ℕ) := charFun ((Q n).map (fun ω => ∑ i, Y n i ω)) t
    let G (n : ℕ) := cexp (-↑(V n) * t ^ 2 / 2)
    change Tendsto F atTop (𝓝 (charFun ((gaussianReal 0 b).map id) t))
    rw [Measure.map_id, charFun_gaussianReal, ofReal_zero, mul_zero, zero_mul,
      zero_sub, ← neg_div, ← neg_mul]
    have hG : Tendsto G atTop (𝓝 (cexp (-(b : ℂ) * t ^ 2 / 2))) :=
      Complex.continuous_exp.continuousAt.tendsto.comp
        (((Complex.continuous_ofReal.continuousAt.tendsto.comp hv).neg.mul_const
          ((t : ℂ) ^ 2)).div_const 2)
    have hFG : Tendsto (fun n => F n - G n) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have htr : Tendsto (fun n => |t| * R n) atTop (𝓝 0) := by
        simpa using hr.const_mul |t|
      have hu := ((htr.const_mul (Real.exp 1 + 1)).mul_const (t^2)).mul hv
      simp only [mul_zero, zero_mul] at hu
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
        (Eventually.of_forall fun _ => norm_nonneg _) ?_
      filter_upwards [htr.eventually (gt_mem_nhds zero_lt_one)] with n hn
      exact charFun_error_bounded_sum (hm n) (hi n) (h0 n) (hb n) (hr₀ n) hn.le
    simpa only [sub_add_cancel, zero_add] using hFG.add hG

end Rati.SLT
