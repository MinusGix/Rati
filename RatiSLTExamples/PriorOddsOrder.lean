/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.OffsetExperiment

/-! # Comparing priors in the transition window

Halving the odds preserves their displacement. Any strict
difference in displacements makes the ratio of odds diverge
in the corresponding direction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem atomOdds_pos (hp : p.val ∈ Ioo (0 : ℝ) 1) : 0 < atomOdds p :=
  div_pos hp.1 (sub_pos.mpr hp.2)

theorem atomOdds_nonneg (p : unitInterval) : 0 ≤ atomOdds p :=
  div_nonneg p.property.1 (sub_nonneg.mpr p.property.2)

def halfAtom (p : unitInterval) : unitInterval :=
  have h : 0 < 2 - p.val := by linarith only [p.property.2]
  ⟨p.val / (2 - p.val), div_nonneg p.property.1 h.le,
    (div_le_one h).mpr (by linarith only [p.property.2])⟩

theorem halfAtom_mem (hp : p.val ∈ Ioo (0 : ℝ) 1) :
    (halfAtom p).val ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < 2 - p.val := by linarith only [hp.2]
  exact ⟨div_pos hp.1 h, (div_lt_one h).mpr (by linarith only [hp.2])⟩

theorem halfAtom_eq (hp : p.val < 1) : atomOdds (halfAtom p) = atomOdds p / 2 := by
  have h : 0 < 2 - p.val := by linarith
  have h' := sub_pos.mpr hp
  change p.val / (2 - p.val) / (1 - p.val / (2 - p.val)) = _ / 2
  rw [show 1 - p.val / (2 - p.val) = 2 * (1 - p.val) / (2 - p.val) by field_simp; ring]
  unfold atomOdds
  field_simp

theorem WindowOdds.half (h : WindowOdds S P v) (hs : Pooled S 1) :
    WindowOdds S (fun n => halfAtom (P n)) v := by
  refine ⟨h.interior.mono fun _ hn => halfAtom_mem hn, ?_⟩
  have ht := h.limit.sub ((tendsto_const_nhds (x := log 2)).div_atTop
    (window_root_log.comp hs.exposure))
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.interior] with n hn
  rw [halfAtom_eq hn.2, log_div (atomOdds_pos hn).ne' (by norm_num), sub_div]
  rfl

theorem WindowOdds.log_ratio (h : WindowOdds S P v) (hq : WindowOdds S Q z) :
    Tendsto (fun n => log (atomOdds (Q n) / atomOdds (P n)) / √(log (S.exposure n)))
      atTop (𝓝 (z - v)) := by
  refine (hq.limit.sub h.limit).congr' ?_
  filter_upwards [h.interior, hq.interior] with n hp hq'
  rw [log_div (atomOdds_pos hq').ne' (atomOdds_pos hp).ne', sub_div]

theorem WindowOdds.ratio_top (h : WindowOdds S P v) (hq : WindowOdds S Q z)
    (hs : Pooled S 1) (hz : v < z) :
    Tendsto (fun n => atomOdds (Q n) / atomOdds (P n)) atTop atTop := by
  have ht := (h.log_ratio hq).pos_mul_atTop (sub_pos.mpr hz) (window_root_log.comp hs.exposure)
  refine (tendsto_exp_atTop.comp ht).congr' ?_
  filter_upwards [h.interior, hq.interior, hs.exposure.eventually (eventually_gt_atTop 1)]
    with n hp hq' hn
  simp only [Function.comp_apply]
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr (log_pos hn)).ne',
    exp_log (div_pos (atomOdds_pos hq') (atomOdds_pos hp))]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
