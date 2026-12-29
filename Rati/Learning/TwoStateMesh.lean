/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateTangent
import Rati.Learning.TwoStateSpacing

/-!
# Only one split per observation

For each observation keep the boundary closest to the midpoint
of its posterior atom. When a reader uses a different boundary,
both adjacent labels on the retained boundary already give the
correct answer for this observation.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y : Type*} [Fintype Y] (K : Channel Bool Y ℝ)

def middle (x : ℝ) := position K x + jump K x / 4

theorem middle_lt {x t : ℝ} (h : x < t) : middle K x < position K t := by
  unfold middle
  linarith only [before K h, jump_nonneg K x]

theorem lt_middle {t x : ℝ} (h : t < x) : position K t < middle K x := by
  unfold middle
  linarith only [before K h, jump_nonneg K t, jump_nonneg K x]

namespace Budget

variable (b : Budget)

private theorem nearer_right {x l r s : ℝ} (p : 0 < s)
    (h : l + 2 * s ≤ r) (d : |x - r| ≤ |x - l|) : l + s ≤ x := by
  have e := (neg_le_abs (x - r)).trans d
  rcases le_total l x with a | a
  · rw [abs_of_nonneg (sub_nonneg.mpr a)] at e
    linarith
  rw [abs_of_nonpos (sub_nonpos.mpr a)] at e
  linarith

private theorem nearer_left {x l r s : ℝ} (p : 0 < s)
    (h : l + 2 * s ≤ r) (d : |x - l| ≤ |x - r|) : x ≤ r - s := by
  have e := (le_abs_self (x - l)).trans d
  rcases le_total x r with a | a
  · rw [abs_of_nonpos (sub_nonpos.mpr a)] at e
    linarith
  rw [abs_of_nonneg (sub_nonneg.mpr a)] at e
  linarith

/-- The final index k is a sentinel. Its two adjacent labels coincide. -/
def closest (k : ℕ) (x : ℝ) : Fin (k + 1) :=
  (Finset.exists_min_image Finset.univ (fun i : Fin (k + 1) =>
    |x - b.mark k i.val|) Finset.univ_nonempty).choose

theorem closest_le (k : ℕ) (x : ℝ) (i : Fin (k + 1)) :
    |x - b.mark k (b.closest k x).val| ≤ |x - b.mark k i.val| :=
  (Finset.exists_min_image Finset.univ (fun j : Fin (k + 1) =>
    |x - b.mark k j.val|) Finset.univ_nonempty).choose_spec.2 i (Finset.mem_univ i)

def slot (k : ℕ) (y : Y) := b.closest k (middle K (cut K y))

theorem slot_after {k i : ℕ} {t : ℝ} (hi : i < k)
    (h : |position K t - b.mark k i| ≤ b.scale k) {y : Y}
    (e : i < (b.slot K k y).val) : t ≤ cut K y := by
  have d := b.closest_le k (middle K (cut K y)) ⟨i, by omega⟩
  have g := nearer_right (b.scale_pos k) (b.separated k e) d
  by_contra! a
  linarith only [g, middle_lt K a, (abs_le.mp h).2]

theorem slot_before {k i : ℕ} {t : ℝ} (hi : i < k)
    (h : |position K t - b.mark k i| ≤ b.scale k) {y : Y}
    (e : (b.slot K k y).val < i) : cut K y ≤ t := by
  have d := b.closest_le k (middle K (cut K y)) ⟨i, by omega⟩
  have g := nearer_left (b.scale_pos k) (b.separated k e) d
  by_contra! a
  linarith only [g, lt_middle K a, (abs_le.mp h).1]

end Budget

end Rati.Learning.Channel.TwoState.Storage
