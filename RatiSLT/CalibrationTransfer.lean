/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationLimits
import RatiSLT.SignalRecovery

/-!
# Transporting contraction through a decision

The scalar fit and its width can be evaluated without reference to the
prior. When they concentrate at a signal, every finite prior with mass
near that signal learns costs determined there. The parameterization
need not be identifiable. The true law can be misspecified.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open Rati.Learning BinaryRegression MeasureTheory Filter Set
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {x u : ℝ}

private def separation (d : ι → ℝ) (s : ℝ) := size d + excess d s

private theorem precision_le (d : ι → ℝ) (s : ℝ) :
    precision d s ≤ separation d s := by
  have h := root_ge d
  have he := Real.sq_sqrt (size_pos d).le
  unfold precision separation
  exact add_le_add_left (by nlinarith only [h, he]) _

private theorem separation_pos (d : ι → ℝ) (s : ℝ) : 0 < separation d s :=
  (precision_pos d s).trans_le (precision_le d s)

private theorem exponent (a : ι → Bool) (hx : |x| ≤ 1) :
    let s := projection 0 d a
    let w := fit d s
    score d w a * (x - w) - divergence d w x =
      -(excess d s * |x - w|) + w * (x - w) - divergence d w x := by
  intro s w
  have h := log_ratio_fit d a hx
  change Real.log (likelihood d a x / likelihood d a w) = _ at h
  rwa [likelihood_ratio, Real.log_exp] at h

private theorem near (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hx : |x| ≤ 1) :
    let s := projection 0 d a
    let w := fit d s
    (-2) - separation d s * |x - w| ≤ score d w a * (x - w) - divergence d w x := by
  intro s w
  have hw : |w| ≤ 1 := fit_mem _ _
  have hl := (divergence_bounds hd hw hx).2
  have he : |x - w| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hv : |w * (x - w)| ≤ 2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans he
  have ht : (x - w) ^ 2 ≤ 2 * |x - w| := by
    nlinarith only [sq_abs (x - w), mul_le_mul_of_nonneg_right he (abs_nonneg (x - w))]
  rw [exponent a hx]
  change _ ≤ -(excess d s * |x - w|) + w * (x - w) - divergence d w x
  unfold separation size
  linarith only [hl, (abs_le.mp hv).1, abs_nonneg (x - w),
    mul_le_mul_of_nonneg_left ht (strength_nonneg d)]

private theorem far (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hx : |x| ≤ 1)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1)
    (hf : r ≤ |x - fit d (projection 0 d a)|) :
    let s := projection 0 d a
    let w := fit d s
    score d w a * (x - w) - divergence d w x ≤
      3 - curvature * r ^ 2 * separation d s := by
  intro s w
  have hw : |w| ≤ 1 := fit_mem _ _
  have hl := (divergence_bounds hd hw hx).1
  have he : |x - w| ≤ 2 := (abs_sub _ _).trans (by linarith)
  have hv : w * (x - w) ≤ 2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hw).trans he
  have hk := curvature_pos
  have ht := (pow_le_pow_left₀ hr.le hf 2).trans_eq (sq_abs _)
  have h₁ : curvature * r ^ 2 ≤ r := by
    nlinarith only [mul_le_mul_of_nonneg_right curvature_le_half (sq_nonneg r), hr, hr']
  have h₂ := mul_le_mul_of_nonneg_left (h₁.trans hf) (excess_nonneg d s)
  have h₃ := mul_le_mul_of_nonneg_left ht (mul_nonneg hk.le (strength_nonneg d))
  rw [exponent a hx]
  change -(excess d s * |x - w|) + w * (x - w) - divergence d w x ≤ _
  unfold separation size
  linarith only [h₁, h₂, h₃, hl, hv, hr']

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f g : W → ℝ}

/-- A sufficiently small scalar error forces a small posterior cost
under every prior with local mass. The threshold can depend on the prior
and cost and is uniform over the data and learner's design. -/
theorem small_scale (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hm : HasLocalMass μ S f u)
    (hlocal : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ), (∀ i, |d i| ≤ 1) →
      ∀ a, scale d (projection 0 d a) u ≤ δ → designCost μ S g f d a ≤ ε := by
  obtain ⟨b, hb', hc⟩ := hlocal (ε / 2) (half_pos hε)
  let r := min 1 (b / 2)
  have hr : 0 < r := lt_min zero_lt_one (half_pos hb')
  have hk := curvature_pos
  let p := curvature * r ^ 2 / 16
  have hp : 0 < p := by unfold p; positivity
  obtain ⟨T, hTS, hT, hpos, hnear⟩ := hm p hp
  have ht : Tendsto (fun t : ℝ => μ.real S / μ.real T * Real.exp (-(4 * p * t)))
      atTop (𝓝 0) := by
    simp_rw [Real.exp_neg]
    simpa using (Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by positivity : 0 < 4 * p))).inv_tendsto_atTop.const_mul
        (μ.real S / μ.real T)
  obtain ⟨B, hB⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos hε)))
  let M := max B p⁻¹
  have hM : 0 < M := (inv_pos.mpr hp).trans_le (le_max_right _ _)
  refine ⟨min r (min p M⁻¹), by positivity, fun d hd a ha => ?_⟩
  let s := projection 0 d a
  let w := fit d s
  let m := separation d s
  have hw : |w - u| ≤ min r (min p M⁻¹) := (distance_le_scale _ _ _).trans ha
  have h₀ : M ≤ m :=
    ((inv_le_inv₀ (precision_pos d s) hM).mp
      ((width_le_scale d s u).trans (ha.trans ((min_le_right _ _).trans
        (min_le_right _ _))))).trans (precision_le d s)
  have h₁ : 1 ≤ p * m := (inv_le_iff_one_le_mul₀' hp).mp
    ((le_max_right _ _).trans h₀)
  have h₂ := hB m ((le_max_left _ _).trans h₀)
  rw [designCost_eq_exp _ _ _ _ _ _ w]
  refine (posterior_tail_bound hS hμ hg hg' hT hTS hpos (half_pos hε).le
    (t := 4 * p * m) ?_ ?_ ?_).trans (by linarith only [h₂])
  · refine integrableOn_exp_of_le hS hμ
      ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ w))
      (M := 2 * |score d w a| + 2 * strength d) fun z hz => ?_
    exact (le_abs_self _).trans (logRatio_bound hd (fit_mem d s) (hb _ hz) a)
  · intro z hz
    have hx : |f z - w| ≤ 2 * p := by
      rw [two_mul]
      exact (abs_sub_le _ u _).trans (add_le_add (hnear z hz)
        ((abs_sub_comm u w).le.trans (hw.trans ((min_le_right _ _).trans (min_le_left _ _)))))
    have h := near hd a (hb z (hTS hz))
    change -2 - m * |f z - w| ≤ score d w a * (f z - w) - divergence d w (f z) at h
    exact le_trans (by linarith only [h₁, mul_le_mul_of_nonneg_left hx (hM.trans_le h₀).le]) h
  · intro z hz hg''
    have hx : r ≤ |f z - w| := by
      by_contra! h
      apply hg''.not_ge (hc z hz ((abs_sub_le _ w _).trans ?_))
      have h' := hw.trans (min_le_left _ _)
      linarith only [h, h', show r ≤ b / 2 from min_le_right _ _]
    have h := far hd a (hb z hz) hr (min_le_left _ _) hx
    change score d w a * (f z - w) - divergence d w (f z) ≤ 3 - curvature * r ^ 2 * m at h
    unfold p at h₁ ⊢
    linarith only [h, h₁]

variable {c : ℝ}

private theorem deviation_le {L : W → ℝ} (hS : MeasurableSet S) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hi : IntegrableOn (fun w => Real.exp (L w)) S μ) (c : ℝ) :
    |posteriorMean μ S g (fun w => Real.exp (L w)) - c| ≤
      posteriorMean μ S (fun w => |g w - c|) (fun w => Real.exp (L w)) := by
  have he := setIntegral_exp_pos hp hi
  have h := integrableOn_mul_exp hS hg hg' hi
  have hd := norm_integral_le_integral_norm (μ := μ.restrict S)
    (fun w => g w * Real.exp (L w) - c * Real.exp (L w))
  rw [integral_sub h (hi.const_mul c), integral_const_mul] at hd
  simp only [Real.norm_eq_abs, ← sub_mul, abs_mul, Real.abs_exp] at hd
  rw [posteriorMean, posteriorMean, div_sub' he.ne', abs_div, abs_of_pos he]
  rw [mul_comm c] at hd
  exact div_le_div_of_nonneg_right hd he.le

omit [MeasurableSpace W] in
private theorem deviation_unit (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1) (hc : c ∈ Icc (0 : ℝ) 1) :
    ∀ w ∈ S, |g w - c| ∈ Icc (0 : ℝ) 1 := fun w hw =>
  ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [(hg' w hw).1, hc.2],
    by linarith [(hg' w hw).2, hc.1]⟩⟩

/-- A single comparison that applies to both mean and in-probability
convergence, including parameters on a nonidentifiable fiber. -/
theorem cost_comparison (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hm : HasLocalMass μ S f u)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → |g w - c| ≤ ε)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∀ {ι : Type*} [Fintype ι] (d : ι → ℝ), (∀ i, |d i| ≤ 1) →
      ∀ a, |designCost μ S g f d a - c| ≤ ε + C * loss d a u := by
  obtain ⟨δ, hδ, hsmall⟩ := small_scale hS hμ (hg.sub_const c).abs (deviation_unit hg' hc)
    hf hb hm hlocal hε
  obtain ⟨l, hl, _, _, he⟩ := loss_bounds
  obtain ⟨T, hTS, _, hp, _⟩ := hm 1 zero_lt_one
  have hpos := hp.trans_le (measure_mono hTS)
  refine ⟨(l * δ ^ 2)⁻¹, by positivity, fun d hd a => ?_⟩
  let L w := score d 0 a * (f w - 0) - divergence d 0 (f w)
  have hi : IntegrableOn (fun w => Real.exp (L w)) S μ := by
    refine integrableOn_exp_of_le hS hμ
      ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ _))
      (M := 2 * |score d 0 a| + 2 * strength d) fun z hz => ?_
    exact (le_abs_self _).trans (logRatio_bound hd (by norm_num) (hb _ hz) a)
  rw [designCost_eq_exp _ _ _ _ _ _ 0]
  refine (deviation_le hS hpos hg hg' hi c).trans ?_
  rcases le_total (scale d (projection 0 d a) u) δ with h | h
  · have hs := hsmall d hd a h
    rw [designCost_eq_exp _ _ _ _ _ _ 0] at hs
    exact le_add_of_le_of_nonneg hs (mul_nonneg (by positivity) (loss_nonneg d a u))
  · refine le_add_of_nonneg_of_le hε.le
      ((posteriorMean_exp_mem hS hpos (hg.sub_const c).abs (deviation_unit hg' hc) hi).2.trans ?_)
    rw [← div_eq_inv_mul, one_le_div (by positivity)]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le h 2) hl.le).trans (he d hd a u).1

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {D : ∀ n, I n → ℝ} {V : ∀ n, I n → ℝ}

/-- Expected absolute deviation of a decision cost, computed under the
actual law of the record. -/
def deviation {ι : Type*} [Fintype ι] [DecidableEq ι] (v : ι → ℝ)
    (Y : (ι → Bool) → ℝ) (c : ℝ) :=
  (law v).expect (fun a => |Y a - c|)

theorem decision_limit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hm : HasLocalMass μ S f u)
    (hc : c ∈ Icc (0 : ℝ) 1)
    (hlocal : ∀ ε > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → |g w - c| ≤ ε)
    (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => rate (D n) (V n) u) atTop (𝓝 0)) :
    Tendsto (fun n => deviation (V n) (designCost μ S g f (D n)) c) atTop (𝓝 0) := by
  have hl := (mean_order V (fun _ => u) hd).tendsto_zero_iff.mpr ht
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (Finset.sum_nonneg fun a _ => mul_nonneg ((law _).nonneg _) (abs_nonneg _)), ?_⟩
  intro ε hε
  obtain ⟨C, _, h⟩ := cost_comparison hS hμ hg hg' hf hb hm hc hlocal (half_pos hε)
  have h' := hl.const_mul C
  rw [mul_zero] at h'
  filter_upwards [h'.eventually (gt_mem_nhds (half_pos hε))] with n hn
  have he := (law (V n)).expect_mono (h (D n) (hd n))
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul] at he
  refine he.trans_lt ?_
  change C * (law (V n)).expect (fun a => loss (D n) a u) < ε / 2 at hn
  linarith only [hn]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, Ω → I n → Bool} {Y : ∀ n, (I n → Bool) → ℝ}

theorem probability_of_deviation
    (h : ∀ n, MeasurePreserving (X n) P (law (V n)).toPMF.toMeasure)
    (ht : Tendsto (fun n => deviation (V n) (Y n) c) atTop (𝓝 0)) :
    TendstoInMeasure P (fun n ω => Y n (X n ω)) atTop (fun _ => c) := by
  rw [tendstoInMeasure_iff_measureReal_norm]
  intro ε hε
  have hi := ht.div_const ε
  rw [zero_div] at hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hi
    (fun _ => measureReal_nonneg) fun n => ?_
  let G (a : I n → Bool) := |Y n a - c|
  have he : (∫ ω, G (X n ω) ∂P) = deviation (V n) (Y n) c := by
    rw [← integral_map (h n).measurable.aemeasurable
      (measurable_of_finite G).aestronglyMeasurable, (h n).map_eq, ProbDist.integral_toPMF]
    rfl
  have hm := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω =>
    show 0 ≤ G (X n ω) from abs_nonneg _) ((h n).integrable_comp_of_integrable
      (g := G) Integrable.of_finite) ε
  simp only [Real.norm_eq_abs]
  exact (le_div_iff₀' hε).mpr (hm.trans_eq he)

end Rati.SLT.DiscountProbe.Calibration
