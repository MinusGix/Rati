/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CalibrationCurve
import RatiSLT.EffectCurve

/-! # Inverting the average relative effect of adding a latent model

The null weight can even be chosen on the data. Its magnitude need
not stabilize. The latent weight is deterministic but can vary
arbitrarily with the sample size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {R : ℕ → Ω → ℝ} {S : ℕ → ℝ}
  {q : ℝ}

def fractionAverage (P : Measure Ω) (Z : ℕ → Ω → ℝ) (n : ℕ) (q : ℝ) :=
  ∫ ω, fraction q (Z n ω) ∂P

theorem fraction_curve {Z : ℕ → Ω → ℝ} (hz : ∀ n, Measurable (Z n))
    (h : TendstoInDistribution Z atTop id (fun _ => P) (gaussianReal 0 1)) :
    CalibrationCurve atTop (fractionAverage P Z) gaussianEffect := by
  have hi (n : ℕ) {q : ℝ} (hq : 0 ≤ q) : Integrable (fun ω => fraction q (Z n ω)) P :=
    integrable_fraction measurable_const (fun _ => hq) (hz n)
  refine ⟨fun n x hx y hy hxy => integral_mono (hi n hx) (hi n hy)
    (fun ω => (fraction_strict _).monotoneOn hx hy hxy),
    ?_, ?_, gaussianEffect_strict, gaussianEffect_range, gaussianEffect_onto⟩
  · intro n q hq
    refine ⟨integral_nonneg (fun ω => (fraction_mem hq _).1), ?_⟩
    have hu := integral_mono (hi n hq) (integrable_const (1 : ℝ))
      (fun ω => (fraction_mem hq (Z n ω)).2)
    rwa [integral_const, probReal_univ, one_smul] at hu
  intro q hq
  have hb (x y : ℝ) : dist (fraction q x) (fraction q y) ≤ 1 := by
    obtain ⟨hx, hx'⟩ := fraction_mem hq x
    obtain ⟨hy, hy'⟩ := fraction_mem hq y
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  let g := BoundedContinuousFunction.mkOfBound ⟨fraction q, continuous_fraction hq⟩ 1 hb
  exact (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h g

theorem sample_curve (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    CalibrationCurve atTop (fractionAverage P (statistic D Y)) gaussianEffect :=
  fraction_curve (fun n => (measurable_of_finite (tilt (D n))).comp (hx n).joint_law.measurable)
    (clt hx hd ht)

def relativeMean (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (R : ℕ → Ω → ℝ) (n : ℕ) (ρ : ℝ) :=
  ∫ ω, relative (D n) (fun i => Y n i ω) (R n ω) ρ ∂P

theorem relativeMean_approx (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ n, Measurable (R n)) (hr' : ∀ᶠ n in atTop, ∀ ω, 0 ≤ R n ω)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => relativeMean P D Y R n (S n) -
      fractionAverage P (statistic D Y) n (time (D n) * S n)) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simp only [sub_zero, Real.norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) ?_
    (meanError_zero.comp (time_top (n := id) ht))
  filter_upwards [hr', hs] with n hn hn'
  exact (relative_L1 (hx n) (hd n) (hr n) hn measurable_const fun _ => hn').2.2

theorem relativeMean_profile (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ n, Measurable (R n)) (hr' : ∀ᶠ n in atTop, ∀ ω, 0 ≤ R n ω)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (fun n => relativeMean P D Y R n (S n) -
      gaussianEffect (time (D n) * S n)) atTop (𝓝 0) := by
  have hu := Metric.tendstoUniformlyOn_iff.mp (sample_curve hx hd ht).uniform
  have he : Tendsto (fun n => fractionAverage P (statistic D Y) n (time (D n) * S n) -
      gaussianEffect (time (D n) * S n)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [hu ε hε, hs] with n hn hn'
    rw [dist_zero_right, ← dist_eq_norm, dist_comm]
    exact hn _ (mul_nonneg (time_pos _).le hn')
  simpa using (relativeMean_approx hx hd ht hr hr' hs).add he


theorem relativeMean_calibration (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ n, Measurable (R n)) (hr' : ∀ᶠ n in atTop, ∀ ω, 0 ≤ R n ω)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    let V := fun n => relativeMean P D Y R n (S n)
    let Q := fun n => time (D n) * S n
    (∀ q ≥ 0, Tendsto V atTop (𝓝 (gaussianEffect q)) ↔ Tendsto Q atTop (𝓝 q)) ∧
      (Tendsto V atTop (𝓝 1) ↔ Tendsto Q atTop atTop) := by
  intro V Q
  have hu : ∀ᶠ n in atTop, 0 ≤ Q n := hs.mono fun n hn => mul_nonneg (time_pos _).le hn
  have hc := sample_curve hx hd ht
  have he := relativeMean_approx hx hd ht hr hr' hs
  have iff_limit (a : ℝ) : Tendsto V atTop (𝓝 a) ↔
      Tendsto (fun n => fractionAverage P (statistic D Y) n (Q n)) atTop (𝓝 a) := by
    unfold V Q
    constructor
    · intro hv
      simpa only [sub_sub_cancel, sub_zero] using hv.sub he
    · intro hv
      simpa only [sub_add_cancel, zero_add] using he.add hv
  exact ⟨fun _ hq => (iff_limit _).trans (hc.finite_iff hu hq),
    (iff_limit _).trans (hc.one_iff hu)⟩

end Rati.SLT.DiscountProbe.Local
