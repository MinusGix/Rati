/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Cumulative

/-!
# Consistency for costs determined near the true signal

The deterministic argument needs only local prior mass, diverging strength,
and a score negligible compared with strength. It applies in particular to
posterior tail probabilities and to bounded losses vanishing at the truth.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe

open MeasureTheory Filter
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  {S T : Set W} {μ : Measure W} {g f L : W → ℝ}
  {d : ℕ → ℝ} {u : ℝ}

/-- Positive prior mass in every neighborhood of the true *signal*.
No topology on parameter space is required. -/
def HasLocalMass (μ : Measure W) (S : Set W) (f : W → ℝ) (u : ℝ) : Prop :=
  ∀ r > (0 : ℝ), ∃ T ⊆ S, MeasurableSet T ∧ 0 < μ T ∧ ∀ w ∈ T, |f w - u| ≤ r

theorem posterior_tail_bound (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hT : MeasurableSet T) (hTS : T ⊆ S) (hpos : 0 < μ T)
    {c t : ℝ} (hc : 0 ≤ c) (hi : IntegrableOn (fun w => Real.exp (L w)) S μ)
    (hnear : ∀ w ∈ T, -t ≤ L w) (hfar : ∀ w ∈ S, c < g w → L w ≤ -(2 * t)) :
    posteriorMean μ S g (fun w => Real.exp (L w)) ≤
      c + μ.real S / μ.real T * Real.exp (-t) := by
  have hj := integrableOn_mul_exp hS hg hg' hi
  have hfin : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hμ.lt_top⟩
  have hfin' : IsFiniteMeasure (μ.restrict T) :=
    ⟨by simpa using (measure_mono hTS).trans_lt hμ.lt_top⟩
  have hlow : μ.real T * Real.exp (-t) ≤ ∫ w in S, Real.exp (L w) ∂μ := by
    rw [← smul_eq_mul, ← setIntegral_const]
    exact (setIntegral_mono_on (integrable_const _) (hi.mono_set hTS) hT
      (fun w hw => Real.exp_le_exp.mpr (hnear w hw))).trans
      (setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
        (Eventually.of_forall hTS))
  have hhigh : (∫ w in S, g w * Real.exp (L w) ∂μ) ≤
      c * (∫ w in S, Real.exp (L w) ∂μ) + μ.real S * Real.exp (-(2 * t)) := by
    have hk := integrable_const (μ := μ.restrict S) (Real.exp (-(2 * t)))
    rw [← integral_const_mul, ← smul_eq_mul, ← setIntegral_const,
      ← integral_add (hi.const_mul c) hk]
    refine setIntegral_mono_on hj ((hi.const_mul c).add hk) hS fun w hw => ?_
    rcases le_or_gt (g w) c with h | h
    · exact (mul_le_mul_of_nonneg_right h (Real.exp_pos _).le).trans
        (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (mul_le_of_le_one_left (Real.exp_pos _).le (hg' w hw).2).trans
        ((Real.exp_le_exp.mpr (hfar w hw h)).trans
          (le_add_of_nonneg_left (mul_nonneg hc (Real.exp_pos _).le)))
  have hT' : 0 < μ.real T :=
    ENNReal.toReal_pos hpos.ne' ((measure_mono hTS).trans_lt hμ.lt_top).ne
  rw [posteriorMean, div_le_iff₀ (setIntegral_exp_pos (hpos.trans_le (measure_mono hTS)) hi),
    add_mul]
  refine hhigh.trans (add_le_add le_rfl ?_)
  have hn : 0 ≤ μ.real S / μ.real T * Real.exp (-t) :=
    mul_nonneg (div_nonneg measureReal_nonneg hT'.le) (Real.exp_pos _).le
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow hn)
  rw [show -(2 * t) = -t + -t by ring, Real.exp_add]
  exact le_of_eq (by field_simp)

/-- Exponential separation away from a fixed signal neighborhood. -/
private theorem signal_exponent_bounds {ι : Type*} [Fintype ι] {a r v : ℝ}
    {D : ι → ℝ} {x : ι → Bool} (hd : ∀ i, |D i| ≤ 1) (hu : |u| ≤ 1) (hv : |v| ≤ 1)
    (hr : 0 < r) (ha : a = curvature * r ^ 2 / 4)
    (hs : |score D u x| ≤ a / 4 * strength D) :
    let L := score D u x * (v - u) - divergence D u v
    (|v - u| ≤ Real.sqrt a → -(a * strength D) ≤ L) ∧
    (r ≤ |v - u| → L ≤ -(2 * (a * strength D))) := by
  have hk := curvature_pos
  have ha' : 0 ≤ a := by rw [ha]; positivity
  have hB := strength_nonneg D
  have hprod : |score D u x * (v - u)| ≤ a / 4 * strength D * 2 := by
    rw [abs_mul]
    exact mul_le_mul hs ((abs_sub _ _).trans (by linarith)) (abs_nonneg _) (by positivity)
  obtain ⟨h₁, h₂⟩ := abs_le.mp hprod
  obtain ⟨hl, hh⟩ := divergence_bounds hd hu hv
  dsimp only
  constructor
  · intro h
    have hz := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, Real.sq_sqrt ha'] at hz
    linarith only [h₁, hh, mul_le_mul_of_nonneg_left hz hB]
  · intro h
    have hz := pow_le_pow_left₀ hr.le h 2
    rw [sq_abs] at hz
    rw [ha] at h₂ ⊢
    linarith only [h₂, hl, mul_le_mul_of_nonneg_left hz (mul_nonneg hk.le hB),
      mul_nonneg (mul_nonneg hk.le hB) (sq_nonneg r)]

/-- Consistency on any data sequence with negligible normalized score. -/
theorem designCost_recovers_signal (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hm : HasLocalMass μ S f u)
    (hsmall : ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ c)
    {D : Design} (hd : ∀ n i, |D n i| ≤ 1) (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    {x : (n : ℕ) → Fin n → Bool}
    (hx : Tendsto (fun n => score (D n) u (x n) / strength (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => designCost μ S g f (D n) (x n)) atTop (𝓝 0) := by
  have hnn (n : ℕ) : 0 ≤ designCost μ S g f (D n) (x n) := by
    exact div_nonneg (setIntegral_nonneg hS (fun w hw =>
      mul_nonneg (hg' w hw).1 (likelihood_pos _ _ _).le))
      (integral_nonneg fun _ => (likelihood_pos _ _ _).le)
  refine tendsto_order.mpr
    ⟨fun c hc => Eventually.of_forall fun n => hc.trans_le (hnn n), ?_⟩
  intro ε hε
  obtain ⟨r, hr, hc⟩ := hsmall (ε / 2) (half_pos hε)
  let a := curvature * r ^ 2 / 4
  have ha : 0 < a := by have := curvature_pos; unfold a; positivity
  obtain ⟨T, hTS, hT, hp, hnear⟩ := hm (Real.sqrt a) (by positivity)
  have he : Tendsto (fun n => μ.real S / μ.real T * Real.exp (-(a * strength (D n))))
      atTop (𝓝 0) := by
    simp_rw [Real.exp_neg]
    simpa using (Real.tendsto_exp_atTop.comp (hB.const_mul_atTop ha)).inv_tendsto_atTop.const_mul
      (μ.real S / μ.real T)
  have hs := (tendsto_zero_iff_abs_tendsto_zero _).mp hx
  filter_upwards [he.eventually (gt_mem_nhds (half_pos hε)),
    hs.eventually (gt_mem_nhds (show 0 < a / 4 by positivity)),
    hB.eventually (eventually_gt_atTop 0)] with n hn hx' hB'
  change |score (D n) u (x n) / strength (D n)| < a / 4 at hx'
  rw [abs_div, abs_of_pos hB', div_lt_iff₀ hB'] at hx'
  have hbound (w : W) (hw : w ∈ S) :=
    signal_exponent_bounds (hd n) hu (hb w hw) hr (show a = _ from rfl) hx'.le
  rw [designCost_eq_exp _ _ _ _ _ _ u]
  refine lt_of_le_of_lt (posterior_tail_bound hS hμ hg hg' hT hTS hp (half_pos hε).le
    (t := a * strength (D n)) ?_ ?_ ?_) (by linarith only [hn])
  · refine integrableOn_exp_of_le hS hμ
      ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ u))
      (M := 2 * |score (D n) u (x n)| + 2 * strength (D n)) fun w hw => ?_
    exact (le_abs_self _).trans (logRatio_bound (hd n) hu (hb w hw) (x n))
  · exact fun w hw => (hbound w (hTS hw)).1 (hnear w hw)
  · exact fun w hw hgt => (hbound w hw).2
      (le_of_not_ge fun hle => hgt.not_ge (hc w hw hle))

/-- Almost sure consistency for one retained history. -/
theorem IsProbeSample.ae_signal_recovery (hx : IsProbeSample P (fun i => d (i + 1)) u X)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Set.Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (hu : |u| ≤ 1)
    (hm : HasLocalMass μ S f u)
    (hsmall : ∀ c > (0 : ℝ), ∃ r > (0 : ℝ), ∀ w ∈ S, |f w - u| ≤ r → g w ≤ c)
    (hd : ∀ i, |d (i + 1)| ≤ 1) (hB : Tendsto (fun n => strength (cumulative d n)) atTop atTop) :
    ∀ᵐ ω ∂P, Tendsto (fun n => designCost μ S g f (cumulative d n) (fun i => X i ω))
      atTop (𝓝 0) := by
  filter_upwards [hx.ae_score_div_strength hB] with ω hω
  exact designCost_recovers_signal hS hμ hg hg' hf hb hu hm hsmall
    (fun _ i => hd i.val) hB (x := fun _ i => X i ω) hω

end Rati.SLT.DiscountProbe
