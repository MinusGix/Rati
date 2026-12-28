/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberStep

/-! # Occupation near a moving level of the score

U is the increasing scale and W the half width. The score S
has increments D. Its predictable transform M multiplies each
increment by the current slope of the smoothed absolute value.
-/

noncomputable section
namespace Rati.Learning.Huber
open Set Filter Real
open scoped Topology

variable {S U W M D F : ℕ → ℝ} {a b : ℝ} {i k n : ℕ}

structure Path (a : ℝ) (S U W M D : ℕ → ℝ) : Prop where
  scale : Monotone U
  pos : ∀ n, 0 < W n
  width : Monotone W
  score : ∀ n, S (n + 1) = S n + D n
  transform : ∀ n, M (n + 1) = M n + slope (W n) (S n - a * U n) * D n

def adjusted (a : ℝ) (S U W M : ℕ → ℝ) (n : ℕ) :=
  energy (W n) (S n - a * U n) - M n + |a| * U n

namespace Path
variable (h : Path a S U W M D)
include h

theorem one (hn : n < k) :
    gain (W n) (S n - a * U n) (D n) ≤
      2 * W k * (adjusted a S U W M (n + 1) - adjusted a S U W M n) := by
  have he := step (h.pos n) (h.width (Nat.le_succ n)) (h.width hn)
    (S n - a * U n) (D n) (-(a * (U (n + 1) - U n)))
  rw [show S n - a * U n + D n + -(a * (U (n + 1) - U n)) =
    S (n + 1) - a * U (n + 1) by rw [h.score]; ring,
    abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.mpr (h.scale (Nat.le_succ n)))] at he
  rw [adjusted, adjusted, h.transform]
  exact he.trans_eq (by ring)

theorem difference (hi : i ≤ k) :
    adjusted a S U W M k - adjusted a S U W M i ≤
      |S k - S i| + |M k - M i| + 2 * |a| * (U k - U i) + W k / 2 := by
  have hb := abs_sub_abs_le_abs_sub (S k - a * U k) (S i - a * U i)
  rw [show S k - a * U k - (S i - a * U i) = S k - S i - a * (U k - U i) by ring] at hb
  have hu := hb.trans (abs_sub _ _)
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (h.scale hi))] at hu
  unfold adjusted
  linarith only [hu, upper (h.pos k).le (S k - a * U k), lower (h.pos i) (S i - a * U i),
    neg_le_abs (M k - M i)]

theorem collect (hi : i ≤ k)
    (hF : ∀ n ∈ Ico i k, F (n + 1) - F n ≤ gain (W n) (S n - a * U n) (D n)) :
    F k - F i ≤ 2 * W k *
      (|S k - S i| + |M k - M i| + 2 * |a| * (U k - U i) + W k / 2) := by
  have hh (j) (hij : i ≤ j) (hjk : j ≤ k) :
      F j - F i ≤ 2 * W k * (adjusted a S U W M j - adjusted a S U W M i) := by
    induction j, hij using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      have hs := (hF n ⟨hn, hjk⟩).trans (h.one hjk)
      linarith only [hs, ih (Nat.le_of_succ_le hjk)]
  exact (hh k hi le_rfl).trans (mul_le_mul_of_nonneg_left (h.difference hi)
    (mul_nonneg zero_le_two (h.pos k).le))

end Path

end Rati.Learning.Huber
