/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeScale
import RatiSLT.LogMomentRate
import RatiSLT.RareEvents
import RatiSLT.MovingPrices

/-! # Decision implications of the first-moment gap -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {T : ℕ → ℝ} {a b d : ℝ}

structure Rates (P : Measure Ω) (Y : ℕ → Ω → ℝ) (T : ℕ → ℝ) (a b : ℝ) : Prop where
  scale : ∀ᶠ n in atTop, 1 < T n
  nonneg : ∀ᶠ n in atTop, 0 ≤ ∫ ω, Y n ω ∂P
  typical : HasRateInProbability P Y (fun n => laplaceScale a b (T n))
  arithmetic : (fun n => ∫ ω, Y n ω ∂P) =Θ[atTop] (fun n => laplaceScale a (b + a) (T n))

theorem scale_div {t : ℝ} (ht : 1 < t) :
    laplaceScale a b t / laplaceScale a (b + d) t = Real.log t ^ (-d) := by
  have hp := zero_lt_one.trans ht
  rw [laplaceScale, laplaceScale, mul_div_mul_left _ _ (Real.rpow_pos_of_pos hp _).ne',
    ← Real.rpow_sub (Real.log_pos ht)]
  ring_nf

theorem scale_div_zero_iff (a b : ℝ) (hd : 0 < d) (ht : ∀ᶠ n in atTop, 1 < T n) :
    Tendsto (fun n => laplaceScale a b (T n) / laplaceScale a (b + d) (T n)) atTop (𝓝 0) ↔
      Tendsto T atTop atTop := by
  have he : (fun n => laplaceScale a b (T n) / laplaceScale a (b + d) (T n)) =ᶠ[atTop]
      fun n => Real.log (T n) ^ (-d) := ht.mono fun _ hn => scale_div hn
  rw [tendsto_congr' he]
  refine ⟨fun h => ?_, fun h => (tendsto_rpow_neg_atTop hd).comp (Real.tendsto_log_atTop.comp h)⟩
  refine tendsto_atTop.mpr fun r => ?_
  by_cases hr : 1 < r
  · have hp := Real.rpow_pos_of_pos (Real.log_pos hr) (-d)
    filter_upwards [ht, h.eventually (gt_mem_nhds hp)] with n hn hlt
    exact le_of_not_gt fun hlt' => hlt.not_ge (Real.rpow_le_rpow_of_nonpos
      (Real.log_pos hn) (Real.log_le_log (by linarith) hlt'.le) (by linarith))
  exact ht.mono fun _ hn => (le_of_not_gt hr).trans hn.le

namespace Rates

omit [IsProbabilityMeasure P] in
theorem mean_pos (h : Rates P Y T a b) : ∀ᶠ n in atTop, 0 < ∫ ω, Y n ω ∂P := by
  obtain ⟨C, _, he⟩ := h.arithmetic.2.exists_pos
  filter_upwards [h.nonneg, h.scale, he.bound] with n hn ht hb
  refine lt_of_le_of_ne hn fun hz => ?_
  rw [Real.norm_eq_abs, abs_of_pos (laplaceScale_pos ht),
    Real.norm_eq_abs, ← hz, abs_zero, mul_zero] at hb
  exact (laplaceScale_pos ht).not_ge hb

omit [IsProbabilityMeasure P] in
theorem relative_iff (h : Rates P Y T a b) (ha : 0 < a) :
    Tendsto (fun n => laplaceScale a b (T n) / ∫ ω, Y n ω ∂P) atTop (𝓝 0) ↔
      Tendsto T atTop atTop :=
  ((isTheta_refl (fun n => laplaceScale a b (T n)) atTop).div h.arithmetic).tendsto_zero_iff.trans
    (scale_div_zero_iff a b ha h.scale)

/-- Normalization by the arithmetic mean gives zero in probability
exactly in experiments of diverging information. -/
theorem gap_iff (h : Rates P Y T a b) (ha : 0 < a) :
    TendstoInMeasure P (fun n ω => Y n ω / ∫ ω, Y n ω ∂P) atTop (fun _ => 0) ↔
      Tendsto T atTop atTop := by
  have ht := h.typical.div_eventually h.mean_pos
  exact (ht.tendstoInMeasure_zero_iff ((h.scale.and h.mean_pos).mono fun _ hn =>
    (div_pos (laplaceScale_pos hn.1) hn.2).le)).trans (h.relative_iff ha)

/-- Every price strictly between the two log powers is above typical
cost, yet negligible relative to mean cost. -/
theorem prices (h : Rates P Y T a b) (ht : Tendsto T atTop atTop) (hd : 0 < d) (hd' : d < a) :
    let s := fun n => laplaceScale a (b + d) (T n)
    Tendsto (fun n => P.real {ω | s n ≤ Y n ω}) atTop (𝓝 0) ∧
      Tendsto (fun n => s n / ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
  intro s
  have hp : ∀ᶠ n in atTop, 0 < s n := h.scale.mono fun _ hn => laplaceScale_pos hn
  refine ⟨h.typical.below_moving hp ?_, ?_⟩
  · exact (isLittleO_iff_tendsto' (hp.mono fun _ hn he => (hn.ne' he).elim)).mpr
      ((scale_div_zero_iff a b hd h.scale).mpr ht)
  · apply ((isTheta_refl s atTop).div h.arithmetic).tendsto_zero_iff.mpr
    have he := (scale_div_zero_iff a (b + d) (sub_pos.mpr hd') h.scale).mpr ht
    rw [show b + d + (a - d) = b + a by ring] at he
    exact he

/-- The scaled statistic cannot have a bounded first moment when the
logarithmic penalty grows. In particular the endpoint of a fractional
log-moment theorem cannot simply be included. -/
theorem no_endpoint (h : Rates P Y T a b) (ht : Tendsto T atTop atTop) (ha : 0 < a)
    {q : ℝ} (hq : 1 ≤ q) : ¬ HasLogMomentRate P Y (fun n => laplaceScale a b (T n)) q := by
  intro hm
  obtain ⟨C, hC, hb⟩ := (hm.mean_order hq).1.exists_pos
  have hr := (h.relative_iff ha).mpr ht
  obtain ⟨n, hn, hp, he, hl⟩ := (h.scale.and (h.mean_pos.and (hb.bound.and
    (hr.eventually (gt_mem_nhds (inv_pos.mpr hC)))))).exists
  rw [Real.norm_eq_abs, abs_of_pos hp, Real.norm_eq_abs, abs_of_pos (laplaceScale_pos hn)] at he
  rw [div_lt_iff₀ hp, lt_inv_mul_iff₀ hC] at hl
  exact hl.not_ge he

end Rates

end Rati.SLT.Spike
