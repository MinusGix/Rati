/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.TransitionConstant

/-! # A family realizing all finite price and prior displacements

The price is clipped at zero at short horizons. For a negative
odds displacement the atom vanishes. It can still contribute a
nonzero limiting penalty when the price displacement is larger.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {P : ℕ → unitInterval} {p : unitInterval} {C : ℕ → ℝ} {c u v : ℝ}

def offsetPrice (S : Schedule) (u : ℝ) (n : ℕ) :=
  max (criticalSwitch S n + u * informationWidth S n) 0

def windowAtom (S : Schedule) (v : ℝ) (n : ℕ) : unitInterval :=
  let z := exp (v * √(log (S.exposure n)))
  have hz : 0 < z := exp_pos _
  ⟨z / (1 + z), by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩

theorem offsetPrice_limit (hs : Pooled S 1) (u : ℝ) :
    Tendsto (fun n => informationOffset S n (offsetPrice S u n)) atTop (𝓝 u) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1),
    (window_root_log.comp hs.exposure).eventually (eventually_ge_atTop (-u))] with n hn ht
  have hp := informationWidth_pos hn
  have he : 0 ≤ criticalSwitch S n + u * informationWidth S n := by
    have hl := log_pos hn
    have h₁ := mul_le_mul_of_nonneg_left ht hp.le
    simp only [Function.comp_apply] at h₁
    rw [informationWidth_eq hn, div_mul_cancel₀ _ (sqrt_pos.mpr hl).ne',
      ← informationWidth_eq hn] at h₁
    linarith only [h₁]
  rw [informationOffset, offsetPrice, max_eq_left he, add_sub_cancel_left,
    mul_div_cancel_right₀ _ hp.ne']

theorem windowAtom_mem (S : Schedule) (v : ℝ) (n : ℕ) :
    (windowAtom S v n).val ∈ Ioo (0 : ℝ) 1 := by
  unfold windowAtom
  dsimp only
  exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩

theorem windowAtom_odds (hs : Pooled S 1) (v : ℝ) : WindowOdds S (windowAtom S v) v := by
  refine ⟨.of_forall (windowAtom_mem S v), tendsto_const_nhds.congr' ?_⟩
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1)] with n hn
  have hl := log_pos hn
  let z := exp (v * √(log (S.exposure n)))
  have hz : 0 < z := exp_pos _
  have he : atomOdds (windowAtom S v n) = z := by
    change z / (1 + z) / (1 - z / (1 + z)) = z
    rw [show 1 - z / (1 + z) = 1 / (1 + z) by field_simp; ring]
    field_simp
  rw [he, show log z = v * √(log (S.exposure n)) from log_exp _,
    mul_div_cancel_right₀ _ (sqrt_pos.mpr hl).ne']

theorem windowAtom_vanishes (hs : Pooled S 1) (hv : v < 0) :
    Tendsto (fun n => (windowAtom S v n).val) atTop (𝓝 0) := by
  have he := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    ((window_root_log.comp hs.exposure).const_mul_atTop (neg_pos.mpr hv)))
  have ht := he.div (he.const_add 1) (by norm_num)
  rw [zero_div] at ht
  exact ht.congr fun n => by simp only [Function.comp_apply, neg_mul, neg_neg, windowAtom,
    Pi.div_apply]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
