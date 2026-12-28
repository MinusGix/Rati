/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SpeedPhase

/-!
# Uniform consistency for speed estimation

An exact criterion for arbitrary moving bands and positive signal
floors. When the criterion holds, use two rounded contrasts. Otherwise
even access to every action does not suffice.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter Set
open scoped Topology

def admissible (δ a b : ℕ → ℝ) (n : ℕ) :=
  Valid (b n) n ∧ 0 ≤ a n ∧ a n ≤ b n ∧ 0 < δ n ∧ δ n ≤ 1 / 2

def uniformSpeed (δ a b : ℕ → ℝ) : Prop :=
  ∃ est : (n : ℕ) → (Fin n → Bool) → ℝ, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ w ∈ visible (δ n) (a n) (b n), speedMse n (est n) w < ε

variable {δ a b : ℕ → ℝ} (h : ∀ᶠ n in atTop, admissible δ a b n)
include h

theorem uniform_iff_resolution : uniformSpeed δ a b ↔
    Tendsto (fun n => resolution (δ n) (a n) (b n) n) atTop (𝓝 0) := by
  classical
  constructor
  · rintro ⟨est, he⟩
    refine tendsto_order.mpr ⟨fun ε hε => ?_, fun ε hε => ?_⟩
    · filter_upwards [h] with n hn
      exact hε.trans_le (hn.1.resolution_nonneg hn.2.2.1 hn.2.2.2.1)
    filter_upwards [h, he (ε ^ 2 / 32768) (by positivity)] with n hn hg
    obtain ⟨w, hw, hl⟩ := hn.1.speed_lower hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2 (est n)
    have ht := hl.trans_lt (hg w hw)
    change resolution (δ n) (a n) (b n) n < ε
    nlinarith only [ht, hε]
  intro hr
  let est (n : ℕ) := if hn : admissible δ a b n then
    speedRule hn.1.nonneg hn.2.2.1 (hn.2.2.2.2.trans (by norm_num)) n else fun _ => 0
  have ht : Tendsto (fun n => speedUpper * resolution (δ n) (a n) (b n) n ^ 2)
      atTop (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using (hr.pow 2).const_mul speedUpper
  refine ⟨est, fun ε hε => ?_⟩
  filter_upwards [h, ht.eventually (gt_mem_nhds hε)] with n hn hg w hw
  unfold est
  rw [dite_eq_left hn]
  exact (hn.1.speed_upper hn.2.1 hn.2.2.1 hn.2.2.2.1 _ hw).trans_lt hg

theorem ambiguity_error :
    Tendsto (fun n => resolution (δ n) (a n) (b n) n - speedAmbiguity (δ n) (a n) (b n) n)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds phaseError_zero
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [h] with n hn using hn.1.phase_error hn.2.2.2.1

theorem uniform_iff_ambiguity : uniformSpeed δ a b ↔
    Tendsto (fun n => speedAmbiguity (δ n) (a n) (b n) n) atTop (𝓝 0) := by
  rw [uniform_iff_resolution h]
  constructor
  · intro ht
    simpa only [sub_sub_cancel, sub_zero] using ht.sub (ambiguity_error h)
  · intro ht
    simpa only [sub_add_cancel, add_zero] using (ambiguity_error h).add ht

omit h in
theorem power_threshold {a b γ : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2) (hγ : 0 < γ) :
    uniformSpeed (fun n => (n : ℝ) ^ (-γ)) (fun _ => a) (fun _ => b) ↔
      b + γ ≤ 1 / 2 := by
  have hv := eventually_valid (show b ∈ Icc 0 (1 / 2) from ⟨ha.trans hab.le, hb⟩)
  have hu : ∀ᶠ n in atTop, admissible (fun n => (n : ℝ) ^ (-γ)) (fun _ => a) (fun _ => b) n := by
    filter_upwards [hv, ((tendsto_rpow_neg_atTop hγ).comp
      tendsto_natCast_atTop_atTop).eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))]
      with n hn he
    exact ⟨hn, ha, hab.le, Real.rpow_pos_of_pos hn.np _, he⟩
  rw [uniform_iff_ambiguity hu]
  have he : (fun n : ℕ => speedAmbiguity ((n : ℝ) ^ (-γ)) a b n) =ᶠ[atTop]
      fun _ => min (b - a) (max 0 (b + γ - 1 / 2)) := by
    filter_upwards [hv] with n hn
    rw [speedAmbiguity, Real.log_rpow hn.np, mul_div_cancel_right₀ _ hn.lp.ne']
    ring_nf
  rw [tendsto_congr' he, tendsto_const_nhds_iff]
  constructor
  · intro ht
    by_contra! hx
    exact (lt_min (sub_pos.mpr hab) (lt_max_of_lt_right (sub_pos.mpr hx))).ne' ht
  intro ht
  rw [max_eq_left (sub_nonpos.mpr ht), min_eq_right (sub_nonneg.mpr hab.le)]

end Rati.SLT.DiscountProbe.Ages.SpeedBand
