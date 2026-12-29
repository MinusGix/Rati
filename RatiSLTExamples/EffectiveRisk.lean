/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ProtectionFloor

/-! # Evaluation priors with arbitrarily small or zero mass

Use effective odds on both sides of the comparison. The
normalized evaluation risk lies between continuous risk
and the risk with the clipped evaluation prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem EffectiveOdds.interior (hq : EffectiveOdds S Q u z) :
    ∀ᶠ n in atTop, (Q n).val < 1 := by
  filter_upwards [WindowOdds.interior hq] with n hn
  exact lt_of_le_of_lt (show (Q n).val ≤ (effectiveMass S Q u n).val from le_max_left _ _) hn.2

theorem AtOffset.effective_bounds (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (f : Predictor S) :
    ∀ᶠ n in atTop, scaledPolicy S C f n (Q n) ∈ Icc (scaledPolicy S C f n 0)
      (scaledPolicy S C f n (effectiveMass S Q u n)) := by
  filter_upwards [h.affine f, h.price, hq.interior, WindowOdds.interior hq] with n ha hc hn hx
  rw [ha _ hn, ha _ hx.2]
  exact ⟨le_add_of_nonneg_right (mul_nonneg (atomOdds_nonneg _) (alarmCost_nonneg hc f)),
    add_le_add le_rfl (mul_le_mul_of_nonneg_right (atomOdds_mono (le_max_left _ _) hx.2)
      (alarmCost_nonneg hc f))⟩

theorem AtOffset.effective_positive (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (f : Predictor S) : ∀ᶠ n in atTop, 0 < scaledPolicy S C f n (Q n) := by
  filter_upwards [h.effective_bounds hq f, h.slab_positive f] with n hn ht
  exact (half_pos one_pos).trans (ht.trans_le hn.1)

theorem AtOffset.effective_log (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : Tendsto (fun n => log (scaledPolicy S C f n (Q n)) / √(log (S.exposure n)))
      atTop (𝓝 r)) :
    Tendsto (fun n => log (relativeRegret S C f Q n) / √(log (S.exposure n))) atTop (𝓝 r) :=
  h.log_from_scaled hq.interior (windowPenalty_pos _) (h.effective_regret hq) hf

theorem AtOffset.effective_limit (h : AtOffset S C u) (hq : EffectiveOdds S Q u z)
    (hf : Tendsto (fun n => scaledPolicy S C f n (Q n)) atTop (𝓝 r)) :
    Tendsto (relativeRegret S C f Q) atTop (𝓝 (r / windowPenalty (u + z))) :=
  (hf.div (h.effective_regret hq) (windowPenalty_pos _).ne').congr'
    ((h.relative_eq hq.interior f).mono fun _ hn => hn.symm)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
