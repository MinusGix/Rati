/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryDecision
import Rati.Learning.Channel

/-! # Using a noisy gap estimate with one bounded side

If the positive stake is bounded by b, always choosing false
risks b. Give true some probability unless the estimated stake
is sufficiently negative. A finite mean absolute error suffices
for a strict improvement uniform in the negative stakes.
-/

noncomputable section
namespace Rati.Learning.BinaryDecision
open Set

variable {A : Type*} [Fintype A] {b e g z : ℝ} {Z : A → ℝ}

def cautious (b e z : ℝ) :=
  if -(b / 2 + 2 * e) ≤ z then b / (b + 3 * e) else 0

theorem cautious_mem (hb : 0 < b) (he : 0 ≤ e) (z : ℝ) :
    cautious b e z ∈ Icc (0 : ℝ) 1 := by
  unfold cautious
  split
  · exact ⟨by positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
  exact ⟨le_rfl, zero_le_one⟩

private theorem good_signal (hb : 0 < b) (he : 0 ≤ e) (hg : g ∈ Icc (0 : ℝ) b) (z : ℝ) :
    regret g (cautious b e z) ≤ b * (1 - b / (b + 3 * e)) +
      (b * (b / (b + 3 * e)) / (b / 2 + 2 * e)) * |z - g| := by
  rw [regret_positive hg.1, cautious]
  split
  · have hh : b / (b + 3 * e) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_right hg.2 (sub_nonneg.mpr hh)).trans
      (le_add_of_nonneg_right (by positivity))
  rename_i hn
  have hh : b / 2 + 2 * e ≤ |z - g| := by
    linarith only [lt_of_not_ge hn, neg_le_abs (z - g), hg.1]
  have ht := mul_le_mul_of_nonneg_left hh
    (show 0 ≤ b * (b / (b + 3 * e)) / (b / 2 + 2 * e) by positivity)
  rw [div_mul_cancel₀ _ (by positivity : b / 2 + 2 * e ≠ 0)] at ht
  linarith only [ht, hg.2]

private theorem bad_signal (hb : 0 < b) (he : 0 ≤ e) (hg : g ≤ 0) (z : ℝ) :
    regret g (cautious b e z) ≤ (b / (b + 3 * e)) * (b / 2 + 2 * e) +
      (b / (b + 3 * e)) * |z - g| := by
  rw [regret_negative hg, cautious, ← mul_add]
  split
  · rename_i hz
    rw [mul_comm (-g)]
    exact mul_le_mul_of_nonneg_left (by linarith only [hz, le_abs_self (z - g)]) (by positivity)
  rw [mul_zero]
  positivity

theorem cautious_bound (p : ProbDist A ℝ) (hb : 0 < b) (he : 0 ≤ e)
    (hg : g ≤ b) (hz : p.expect (fun y => |Z y - g|) ≤ e) :
    p.expect (fun y => regret g (cautious b e (Z y))) ≤ b - b * (b / (b + 3 * e)) / 2 := by
  rcases le_total 0 g with hn | hn
  · apply (p.expect_mono (fun y => good_signal hb he ⟨hn, hg⟩ (Z y))).trans
    rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hz (by positivity :
      0 ≤ b * (b / (b + 3 * e)) / (b / 2 + 2 * e))) _).trans
    have hh : e ≤ (b / 2 + 2 * e) / 2 := by linarith
    apply (add_le_add_right (mul_le_mul_of_nonneg_left hh (by positivity :
      0 ≤ b * (b / (b + 3 * e)) / (b / 2 + 2 * e))) _).trans
    field_simp
    linarith
  apply (p.expect_mono (fun y => bad_signal hb he hn (Z y))).trans
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
  apply (add_le_add_right (mul_le_mul_of_nonneg_left hz
    (by positivity : 0 ≤ b / (b + 3 * e))) _).trans
  field_simp
  linarith

end Rati.Learning.BinaryDecision
