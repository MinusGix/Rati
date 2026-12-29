/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AlarmWeight
import RatiSLTExamples.OddsPrior
import RatiSLT.QuadraticOffset

/-! # The prior obtained by inverting a stake in the price window

Multiplication by the design factor in the inverse map removes
exactly half the log exposure, up to a negligible correction.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}
variable {X : ℕ → ℝ} {B : ℝ}

theorem stakeMass_odds (hb : 0 < B) (hc : 0 ≤ c) (hr : 0 < r) :
    (stakeMass B c r).val ∈ Ioo (0 : ℝ) 1 ∧
    atomOdds (stakeMass B c r) = r / (√B * (√B / (1 + c))) := by
  have hz : 0 < (1 + c) * r / B := by positivity
  have he : 0 < stakeOdds B c r := hz.trans_le (le_max_left _ _)
  refine ⟨⟨div_pos he (by positivity), stakeMass_lt _ _ _⟩, ?_⟩
  have ht := stakeMass_ratio hb hc hr.le
  conv_rhs => lhs; rw [← ht]
  have hh := sub_pos.mpr (stakeMass_lt B c r)
  rw [← mul_div_assoc, mul_self_sqrt hb.le, atomOdds, switchUnit]
  field_simp

theorem InWindow.inverse_scale (hw : InWindow S C) (hs : Pooled S 1) :
    LogOffset S.exposure (fun n => √(S.exposure n) * (√(S.exposure n) / (1 + C n))) 0 := by
  have hc := (hw.grows hs).eventually (eventually_ge_atTop 1)
  have ht := hs.exposure.eventually (eventually_gt_atTop 1)
  obtain ⟨a, ha, b, hb, he⟩ := hw
  have hh := log_factor (x := fun n => √(S.exposure n) / (1 + C n))
    (window_root_log.comp hs.exposure) (by positivity : 0 < 1 / (2 * b))
    (by positivity : 0 < 1 / a) (by
      filter_upwards [ht, hc, he] with n hn hc' he'
      have h₁ := he'.1.trans (le_add_of_nonneg_left zero_le_one)
      have h₂ : 1 + C n ≤ (2 * b) * windowScale (S.exposure n) := by linarith only [he'.2, hc']
      have hl := log_pos hn
      have hr := zero_lt_one.trans hn
      simp only [Function.comp_apply]
      rw [windowScale] at h₁ h₂
      refine ⟨le_trans ?_ (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) h₂),
        (div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) h₁).trans ?_⟩ <;>
        field_simp <;> exact le_rfl)
  refine ⟨(ht.and hc).mono fun _ hn => by obtain ⟨h₁, h₂⟩ := hn; positivity, hh.congr' ?_⟩
  filter_upwards [ht, hc] with n hn hc'
  have hb' := zero_lt_one.trans hn
  rw [log_mul (by positivity) (by positivity), log_sqrt hb'.le, add_sub_cancel_left]
  rfl

theorem InWindow.stake_odds (hw : InWindow S C) (hs : Pooled S 1)
    (hx : LogOffset S.exposure X v) :
    WindowOdds S (fun n => stakeMass (S.exposure n) (C n) (X n)) v := by
  have hh := hx.log_ratio (hw.inverse_scale hs)
  rw [sub_zero] at hh
  have he := (hs.exposure.eventually (eventually_gt_atTop 0)).and
    (((hw.grows hs).eventually (eventually_ge_atTop 0)).and hx.positive)
  exact ⟨he.mono fun _ hn => (stakeMass_odds hn.1 hn.2.1 hn.2.2).1, hh.congr'
    (he.mono fun _ hn => by simp only [(stakeMass_odds hn.1 hn.2.1 hn.2.2).2])⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
