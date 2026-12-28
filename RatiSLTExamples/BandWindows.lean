/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandScale

/-!
# Two informative log-age windows

Use weights i^(-b) inside either of two windows. Each captures at
least a fixed fraction of all the information, uniformly up to the
critical exponent. The integer endpoints use floors.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Finset Set

def edge (b : ℝ) (n : ℕ) (k : ℝ) := Real.exp (Real.log n - k * width b n)

def inside (b : ℝ) (n : ℕ) (k : ℝ) (i : Fin n) : Prop :=
  ⌊edge b n (k + 1)⌋₊ ≤ i.val ∧ i.val < ⌊edge b n k⌋₊

instance (b : ℝ) (n : ℕ) (k : ℝ) (i : Fin n) : Decidable (inside b n k i) := by
  unfold inside
  infer_instance

def window (b : ℝ) (n : ℕ) (k : ℝ) (i : Fin n) :=
  if inside b n k i then cumulative (decay b) n i else 0

variable {b k : ℝ} {n : ℕ}

theorem age_bounds {i : Fin n} (hi : inside b n k i) :
    edge b n (k + 1) < (↑(i.val + 1) : ℝ) ∧ (↑(i.val + 1) : ℝ) ≤ edge b n k :=
  ⟨(Nat.floor_lt (by unfold edge; positivity)).mp (Nat.succ_le_succ hi.1),
    le_trans (by exact_mod_cast (show i.val + 1 ≤ ⌊edge b n k⌋₊ from hi.2))
      (Nat.floor_le (by unfold edge; positivity : 0 ≤ edge b n k))⟩

theorem window_le (b : ℝ) (n : ℕ) (k : ℝ) :
    strength (window b n k) ≤ endpointStrength b n := by
  exact Finset.sum_le_sum fun i _ => by
    unfold window
    split
    · exact le_rfl
    · exact (by norm_num : (0 : ℝ) ^ 2 ≤ 0).trans (sq_nonneg _)

private theorem harmonic_window {s t : ℕ} (hs : s ≤ n) (ht : t ≤ n) (hst : s ≤ t) :
    (∑ i : Fin n, if s ≤ i.val ∧ i.val < t then exposure n i ^ 2 else 0) =
    (harmonic t : ℝ) - harmonic s := by
  rw [← exposure_sum t, ← exposure_sum s, ← prefix_sum hs, ← prefix_sum ht, ← sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by
    simp only [exposure, cumulative]
    split_ifs <;> first | omega | simp

namespace Valid

variable (h : Valid b n)
include h

theorem edge_anti : Antitone (edge b n) := fun _ _ huv => Real.exp_le_exp.mpr
  (sub_le_sub_left (mul_le_mul_of_nonneg_right huv h.wp.le) _)

theorem edge_one (hk : k ≤ 4) : 1 ≤ edge b n k :=
  Real.one_le_exp_iff.mpr (sub_nonneg.mpr
    ((mul_le_mul_of_nonneg_right hk h.wp.le).trans h.width_short))

theorem edge_le (hk : 0 ≤ k) : ⌊edge b n k⌋₊ ≤ n := by
  have ht := Nat.floor_mono (h.edge_anti hk)
  simpa only [edge, zero_mul, sub_zero, Real.exp_log h.np, Nat.floor_natCast] using ht

theorem harmonic_lower (hk : k ≤ 2) :
    width b n / 2 ≤ (harmonic ⌊edge b n k⌋₊ : ℝ) - harmonic ⌊edge b n (k + 1)⌋₊ := by
  have hh : Real.log (edge b n k) ≤ (harmonic ⌊edge b n k⌋₊ : ℝ) := by
    refine (Real.log_le_log (Real.exp_pos _) ?_).trans (log_add_one_le_harmonic _)
    rw [Nat.cast_succ]
    exact (Nat.lt_floor_add_one _).le
  have hp : 0 < (⌊edge b n (k + 1)⌋₊ : ℝ) := by
    exact_mod_cast (show 1 ≤ ⌊edge b n (k + 1)⌋₊ from Nat.le_floor
      (by rw [Nat.cast_one]; exact h.edge_one (by linarith)))
  have ht := (harmonic_le_one_add_log ⌊edge b n (k + 1)⌋₊).trans
    (add_le_add_right (Real.log_le_log hp
      (Nat.floor_le (by unfold edge; positivity : 0 ≤ edge b n (k + 1)))) 1)
  simp only [edge, Real.log_exp] at hh ht
  unfold edge
  linarith only [h.two, hh, ht]

theorem window_decay {i : Fin n} (hk : k ≤ 2) (hi : inside b n k i) :
    Real.exp (-12) * (n : ℝ) ^ (1 - 2 * b) * exposure n i ^ 2 ≤
      cumulative (decay b) n i ^ 2 := by
  have he : Real.exp (-12) * (n : ℝ) ^ (1 - 2 * b) ≤
      (↑(i.val + 1) : ℝ) ^ (1 - 2 * b) := by
    refine le_trans ?_ (Real.rpow_le_rpow (Real.exp_pos _).le (age_bounds hi).1.le h.gap)
    rw [Real.rpow_def_of_pos h.np, ← Real.exp_add, Real.rpow_def_of_pos (Real.exp_pos _),
      Real.log_exp, Real.exp_le_exp]
    linarith only [h.gap_width,
      mul_le_mul_of_nonneg_right hk (mul_nonneg h.gap h.wp.le)]
  rw [cumulative, decay_factor b (1 / 2), mul_pow, ← Real.rpow_mul_natCast (by positivity),
    Nat.cast_ofNat, show (1/2 - b) * 2 = 1 - 2*b by ring]
  exact mul_le_mul_of_nonneg_right he (sq_nonneg _)

theorem window_lower (hk : k ∈ Set.Icc 0 2) :
    Real.exp (-12) / 2 * info b n ≤ strength (window b n k) := by
  have ht := h.harmonic_lower hk.2
  have he := Nat.floor_mono (h.edge_anti (show k ≤ k + 1 by linarith))
  rw [← harmonic_window (h.edge_le (by linarith [hk.1])) (h.edge_le hk.1) he] at ht
  have hu := mul_le_mul_of_nonneg_left ht
    (by positivity : 0 ≤ Real.exp (-12) * (n : ℝ) ^ (1 - 2 * b))
  refine (le_of_eq ?_).trans (hu.trans ?_)
  · unfold info
    ring
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  change _ * (if inside b n k i then exposure n i ^ 2 else 0) ≤ _
  unfold window
  split_ifs with hi
  · exact h.window_decay hk.2 hi
  · simp

theorem info_lower : Real.exp (-12) / 2 * info b n ≤ endpointStrength b n :=
  (h.window_lower (by norm_num : (0 : ℝ) ∈ Set.Icc 0 2)).trans (window_le _ _ _)

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
