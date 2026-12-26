/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagCost
import Rati.Condensation.ParityPinning

/-!
# Scale at the first pinned flag

We use the *actual* first pinned probability as the center, including
at very small correlation. Both the absolute size and its ratio to
the correlation matter in the collision argument.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Priority

/-- First flag probability at the pinned budget. -/
def pinMass (n : Noise) := firstMark n (pinScore n) / 2

theorem pinMass_eq (n : Noise) : firstMark n (pinScore n) = 2 * pinMass n := by
  unfold pinMass
  ring

theorem log_cap {s : ℝ} (h : 0 < s) (u v : ℕ) (b : s ^ u ≤ ((2 : ℝ) ^ v)⁻¹) :
    (v:ℝ)*0.693 ≤ u*(-log s) := by
  have p := log_le_log (pow_pos h u) b
  rw [log_inv,log_pow,log_pow] at p
  linarith only [p,mul_le_mul_of_nonneg_left ln_two.1 (Nat.cast_nonneg (α := ℝ) v)]

theorem log_small_cap : 3.9 ≤ -log 0.02 := by
  have h := log_cap (by norm_num : (0 : ℝ) < 0.02) 11 62 (by norm_num)
  norm_num at h ⊢
  linarith

private theorem log_pinMass_cap : 4.05 ≤ -log (1/58) := by
  have h := log_cap (by norm_num : (0 : ℝ) < 1/58) 13 76 (by norm_num)
  norm_num at h
  linarith

namespace High
variable {n : Noise} (h : High n)
include h

theorem pin : Pinned n (pinScore n) := by
  have v := h.bound
  unfold corr at v
  exact pinScore_pinned n (star.hp.2.trans (by linarith))

theorem pin_lt : pinScore n < information n := by
  have t := remaining_strict n (start_mem n) h.pin.1 h.pin.pos
  rw [remaining_zero,(pinned_iff n h.pin.1).mp h.pin] at t
  exact t

theorem pinMass_pos : 0 < pinMass n := half_pos h.pin.biases.1

theorem pinMass_small : pinMass n ≤ 1 / 58 := by
  have k : pinScore n ≤ side n.p (2*(1/58)) := by
    refine le_trans ?_ (h.side_floor (x := 1/58) (by norm_num))
    linarith only [h.pin_lt,h.cap,log_pinMass_cap]
  rw [← left_zero,← fill_le_iff n h.pin.1 zero_lt_one (by norm_num : (2*(1/58):ℝ) ∈ Icc 0 1),
    ← firstMark,pinMass_eq] at k
  linarith

theorem pinMass_unit : pinMass n ∈ Ioc (0 : ℝ) 0.02 :=
  ⟨h.pinMass_pos,h.pinMass_small.trans (by norm_num)⟩

theorem pinMass_cost : side n.p (2 * pinMass n) = pinScore n := by
  rw [← pinMass_eq]
  exact h.pin.costs.2.1

theorem pinMass_depth : 4.05 ≤ -log (pinMass n) :=
  log_pinMass_cap.trans (neg_le_neg (log_le_log h.pinMass_pos h.pinMass_small))

theorem pinMass_corr : pinMass n ≤ corr n ^ 2 / 9 := by
  have b := h.side_floor (show pinMass n ∈ Ioc (0 : ℝ) (1 / 4) from
    ⟨h.pinMass_pos,h.pinMass_small.trans (by norm_num)⟩)
  have p := h.pinMass_pos.le
  linarith only [h.pinMass_cost,b,h.pin_lt,h.info,p,
    mul_le_mul_of_nonneg_left h.pinMass_depth p,mul_le_mul_of_nonneg_left h.cap p,
    mul_le_mul_of_nonneg_left h.pinMass_small p]

theorem pinMass_log : pinMass n * -log (pinMass n) ≤ 0.072 := by
  have a := envelope_gap h.pinMass_pos (by norm_num : (0 : ℝ) < 1/58)
  have b := log_le_log (by norm_num) (by norm_num : ((2:ℝ)^6)⁻¹ ≤ 1/58)
  rw [log_inv,log_pow] at b
  norm_num at b
  rw [envelope_eq,envelope_eq] at a
  linarith only [a,h.pinMass_small,mul_le_mul_of_nonneg_right (neg_le_neg b) h.pinMass_pos.le,
    mul_le_mul_of_nonneg_left ln_two.2 h.pinMass_pos.le]

end High

end Rati.Condensation.NoisyParity.Masks.Weak
