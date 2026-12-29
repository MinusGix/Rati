/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriceCoordinates

/-! # A moving atom contributes an additive displacement

Log prior odds on the scale of square root log exposure
survive in the limiting normalized decision threshold.
Every fixed interior atom has displacement zero on this scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {p : unitInterval}
    {c a b u : ℝ}

def atomOdds (p : unitInterval) := p.val / (1 - p.val)

structure WindowOdds (S : Schedule) (P : ℕ → unitInterval) (u : ℝ) : Prop where
  interior : ∀ᶠ n in atTop, (P n).val ∈ Ioo (0 : ℝ) 1
  limit : Tendsto (fun n => log (atomOdds (P n)) / √(log (S.exposure n))) atTop (𝓝 u)

theorem WindowOdds.fixed (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1) :
    WindowOdds S (fun _ => p) 0 :=
  ⟨.of_forall fun _ => hp, tendsto_const_nhds.div_atTop (window_root_log.comp hs.exposure)⟩

theorem stake_parts (hp : p.val ∈ Ioo (0 : ℝ) 1) (hb : 1 < S.exposure n) (hc : 0 ≤ c) :
    let D := designFactor (S.exposure n) (S.contaminationFisher n) c
    let x := p.val / switchUnit p (S.contaminationFisher n) c
    0 < x ∧ 0 < D ∧ log x - √(log (S.exposure n)) ^ 2 / 2 = log (atomOdds p) + log D := by
  intro D x
  have hj := (show 0 < 4 * S.exposure n by linarith).trans_le (S.fisher_lower n)
  have ht := zero_lt_one.trans hb
  have hd : 0 < D := by unfold D designFactor; positivity
  have hv := sub_pos.mpr hp.2
  have he : x = atomOdds p * D * √(S.exposure n) := by
    unfold x D atomOdds switchUnit designFactor
    field_simp
  refine ⟨div_pos hp.1 (switchUnit_pos hp.2 hj hc), hd, ?_⟩
  have ho : 0 < atomOdds p := div_pos hp.1 hv
  rw [he, log_mul (mul_pos ho hd).ne' (by positivity), log_sqrt ht.le,
    log_mul ho.ne' hd.ne', sq_sqrt (log_pos hb).le]
  ring

theorem WindowOdds.stake (h : WindowOdds S P u) (hw : InWindow S C)
    (hi : BoundedInfo S) (hs : Pooled S 1) :
    Tendsto (fun n => √(2 * switchLog (P n) (S.contaminationFisher n) (C n)) -
      √(log (S.exposure n))) atTop (𝓝 u) := by
  obtain ⟨a, ha, b, hb, he⟩ := hw.factors hi hs
  have ht := window_root_log.comp hs.exposure
  have hl := log_factor ht ha hb (x := fun n =>
    designFactor (S.exposure n) (S.contaminationFisher n) (C n)) (he.mono fun _ hn => hn.1)
  have hj := (h.interior.and ((hs.exposure.eventually (eventually_gt_atTop 1)).and
    ((hw.grows hs).eventually (eventually_ge_atTop 0)))).mono
      (fun n hn => stake_parts hn.1 hn.2.1 hn.2.2)
  refine log_root_limit ht (hj.mono fun _ hn => hn.1) ?_
  have hx := h.limit.add hl
  rw [add_zero] at hx
  refine hx.congr' ?_
  filter_upwards [hj] with n hn
  rw [hn.2.2, add_div]
  rfl

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
