/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalLog
import RatiSLT.LatentLimit
import Rati.Learning.WeakMean

/-! # Joint fluctuation of the latent Bayes factor and risk

The log correction is a common random term. Convergence holds
also for every moment, even if the observations across rows
have arbitrary dependence.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}

theorem evidenceCorrection_powers (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) → 1 ≤ strength d →
      (probeChannel d 0).expect (fun a => |evidenceCorrection d a| ^ m) ≤ C := by
  obtain ⟨C, hc, he⟩ := score_powers m
  have hp := momentBound_pos 1 1
  let K := 2 * Real.exp (1 / 2) + momentBound 1 1
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K ^ m * C, by positivity, fun {_} _ _ d hd ht => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he d) (by positivity : 0 ≤ K ^ m))
  rw [← ProbDist.expect_const_mul]
  refine (probeChannel d 0).expect_mono fun a => ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (abs_nonneg _)
  have hb : 1 ≤ time d := ht.trans (le_add_of_nonneg_left zero_le_two)
  have hl := factor_lower (continuous_likelihood d a) (likelihood_pos d a) hb
  have hu := (scaled_square_le hd a).trans (momentBound_le _ _)
  have hv : 0 ≤ 2 * Real.exp (1 / 2) := by positivity
  rw [evidenceCorrection, abs_le]
  unfold K
  constructor
  · linarith only [factor_upper hd ht a, hp, mul_nonneg (add_nonneg hv hp.le)
      (sq_nonneg (tilt d a))]
  linarith only [hl, hu, mul_nonneg hv (show 0 ≤ 1 + tilt d a ^ 2 by positivity)]

theorem corrections (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    TendstoInDistribution (fun n ω => (statistic D Y n ω,
      evidenceCorrection (D n) (fun i => Y n i ω), riskCorrection (D n) (fun i => Y n i ω)))
      atTop (fun z => (z, logShift z, logShift z)) (fun _ => P) (gaussianReal 0 1) := by
  refine (tight hx).limit (clt hx hd ht) ?_
    (continuous_id'.prodMk (continuous_logShift.prodMk continuous_logShift)) fun z => ?_
  · intro n
    exact ((measurable_of_finite fun a => (tilt (D n) a,
      evidenceCorrection (D n) a, riskCorrection (D n) a)).comp
        (hx n).joint_law.measurable).aemeasurable
  have hz := atStatistic.stat P atTop (statistic D Y) z
  have ht' := ht.comp (atStatistic.fst P atTop (statistic D Y) z)
  exact hz.prodMk_nhds ((evidenceCorrection_tendsto hd (n := Prod.fst)
    (a := fun i j => Y i.1 j i.2) ht' hz).prodMk_nhds
    (riskCorrection_tendsto hd (n := Prod.fst) (a := fun i j => Y i.1 j i.2) ht' hz))

theorem riskCorrection_moment (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) (m : ℕ) :
    Integrable (fun z => logShift z ^ m) (gaussianReal 0 1) ∧
      Tendsto (fun n => ∫ ω, riskCorrection (D n) (fun i => Y n i ω) ^ m ∂P)
        atTop (𝓝 (∫ z, logShift z ^ m ∂gaussianReal 0 1)) := by
  obtain ⟨C, hc, he⟩ := latent_error_powers (m * 2)
  have h := (corrections hx hd ht).continuous_comp ((continuous_snd.comp continuous_snd).pow m)
  refine weak_mean_sq h hc.le (Eventually.of_forall fun n => ?_)
  let f := fun a => (riskCorrection (D n) a ^ m) ^ 2
  refine ⟨(hx n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite, ?_⟩
  refine ((hx n).integral_joint f).trans_le ?_
  simpa only [f, riskCorrection, pow_mul, mul_pow, ← abs_pow,
    fun u : ℝ => abs_of_nonneg (sq_nonneg u)]
    using he (D n) (hd n)

theorem evidenceCorrection_moment (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) (m : ℕ) :
    Tendsto (fun n => ∫ ω, evidenceCorrection (D n) (fun i => Y n i ω) ^ m ∂P)
      atTop (𝓝 (∫ z, logShift z ^ m ∂gaussianReal 0 1)) := by
  obtain ⟨C, hc, he⟩ := evidenceCorrection_powers (m * 2)
  have h := (corrections hx hd ht).continuous_comp ((continuous_fst.comp continuous_snd).pow m)
  refine (weak_mean_sq h hc.le ?_).2
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with n hn
  let f := fun a => (evidenceCorrection (D n) a ^ m) ^ 2
  refine ⟨(hx n).joint_law.integrable_comp_of_integrable (g := f) Integrable.of_finite, ?_⟩
  refine ((hx n).integral_joint f).trans_le ?_
  simpa only [f, pow_mul, ← abs_pow,
    fun u : ℝ => abs_of_nonneg (sq_nonneg u)] using he (D n) (hd n) hn

end Rati.SLT.DiscountProbe.Local
