/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AlarmSlope

/-! # Relative regret under a common evaluation prior

Compare a learner to the posterior optimized for the test
population law. Both face exactly the same price and data.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def relativeRegret (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (Q : ℕ → unitInterval) (n : ℕ) :=
  predictionRisk S (equalMeanPrior (Q n) uniformWeight 0) C f n / switchRisk S (Q n) n (C n)

theorem AtOffset.relative_eq (h : AtOffset S C u) (hq : ∀ᶠ n in atTop, (Q n).val < 1)
    (f : Predictor S) :
    ∀ᶠ n in atTop, relativeRegret S C f Q n =
      scaledPolicy S C f n (Q n) / scaledPolicy S C (mixedPosterior S Q C) n (Q n) := by
  filter_upwards [hq, h.price, h.pooled.exposure.eventually (eventually_gt_atTop 0)]
    with n hn hc hb
  rw [relativeRegret, scaledPolicy_posterior, scaledPolicy,
    div_div_div_cancel_right₀ (fisherUnit_pos hn hb hc).ne']

theorem AtOffset.relative (h : AtOffset S C u) (hq : WindowOdds S Q z) (f : Predictor S) :
    ∀ᶠ n in atTop, relativeRegret S C f Q n =
      scaledPolicy S C f n (Q n) / scaledPolicy S C (mixedPosterior S Q C) n (Q n) :=
  h.relative_eq (hq.interior.mono fun _ hn => hn.2) f

theorem AtOffset.relative_limit (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : Tendsto (fun n => scaledPolicy S C f n (Q n)) atTop (𝓝 r)) :
    Tendsto (relativeRegret S C f Q) atTop (𝓝 (r / windowPenalty (u + z))) :=
  (hf.div (h.posterior hq) (windowPenalty_pos _).ne').congr'
    ((h.relative hq f).mono fun _ hn => hn.symm)

theorem AtOffset.log_from_scaled (h : AtOffset S C u)
    (hq : ∀ᶠ n in atTop, (Q n).val < 1) (ha : 0 < a)
    (ht : Tendsto (fun n => scaledPolicy S C (mixedPosterior S Q C) n (Q n)) atTop (𝓝 a))
    (hf : Tendsto (fun n => log (scaledPolicy S C f n (Q n)) / √(log (S.exposure n)))
      atTop (𝓝 r)) :
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 r) := by
  have he := hf.sub ((ht.log ha.ne').div_atTop (window_root_log.comp h.pooled.exposure))
  rw [sub_zero] at he
  refine he.congr' ?_
  filter_upwards [h.relative_eq hq f, ht.eventually_const_lt ha, hq, h.price,
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn hx hp hc hb
  have hy := scaledPolicy_lower hp hb hc f
  rw [← scaledPolicy_posterior S C Q n] at hy
  rw [hn, log_div (hx.trans_le hy).ne' hx.ne', sub_div]
  rfl

theorem AtOffset.relative_log (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : Tendsto (fun n => log (scaledPolicy S C f n (Q n)) / √(log (S.exposure n)))
      atTop (𝓝 r)) :
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 r) :=
  h.log_from_scaled (hq.interior.mono fun _ hn => hn.2) (windowPenalty_pos _) (h.posterior hq) hf

theorem AtOffset.relative_diverges (h : AtOffset S C u) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) r) (hr : r < windowPenalty (u + z)) :
    Tendsto (relativeRegret S C f Q) atTop atTop :=
  ((h.diverges hq hf hr).atTop_mul_pos (inv_pos.mpr (windowPenalty_pos _))
    ((h.posterior hq).inv₀ (windowPenalty_pos _).ne')).congr'
      ((h.relative hq f).mono fun _ hn => by rw [hn, div_eq_mul_inv])

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
