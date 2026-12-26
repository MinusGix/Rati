/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Bundle

/-! # Trading entropy for downstream decision risk

These are the affine comparisons used in docs/PARITY_PHASE.md. The
four-bit enumeration and logarithm bounds are checked separately.
-/

noncomputable section
namespace Rati.Condensation.Phase

structure Point where
  entropy : ℝ
  risk : ℝ

def Point.cost (a : Point) (price : ℝ) := a.entropy + price * a.risk

/-- A higher penalty can only lower the chosen risk and raise the
entropy. The choices need only be optimal relative to one another. -/
theorem monotone {a b : Point} {p q : ℝ} (nonneg : 0 ≤ p) (lt : p < q)
    (first : a.cost p ≤ b.cost p) (second : b.cost q ≤ a.cost q) :
    b.risk ≤ a.risk ∧ a.entropy ≤ b.entropy := by
  unfold Point.cost at first second
  have le : b.risk ≤ a.risk := by
    apply le_of_mul_le_mul_left _ (sub_pos.mpr lt)
    linarith only [first, second]
  exact ⟨le, by linarith only [first, mul_le_mul_of_nonneg_left le nonneg]⟩

/-- If a rule wins at both ends of a price interval, it wins throughout. -/
theorem between {a b : Point} {p q r : ℝ} (lo : p ≤ r) (hi : r ≤ q)
    (left : a.cost p ≤ b.cost p) (right : a.cost q ≤ b.cost q) :
    a.cost r ≤ b.cost r := by
  unfold Point.cost at *
  rcases le_total a.risk b.risk with le | le
  · linarith only [left, mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr le)]
  · linarith only [right, mul_nonneg (sub_nonneg.mpr hi) (sub_nonneg.mpr le)]

def switch (a b : Point) := (b.entropy - a.entropy) / (a.risk - b.risk)

theorem wins_iff {a b : Point} (order : b.risk < a.risk) (p : ℝ) :
    a.cost p ≤ b.cost p ↔ p ≤ switch a b := by
  rw [switch, le_div_iff₀ (sub_pos.mpr order)]
  unfold Point.cost
  constructor <;> intro h <;> linarith only [h]

/-- With risks in descending order, the middle rule has an open interval
of strict preference exactly when its two boundary prices are ordered.
Prices here range over all reals, before restriction to nonnegative prices. -/
theorem middle_iff {a b c : Point} (ab : b.risk < a.risk) (bc : c.risk < b.risk) :
    (∃ p, b.cost p < a.cost p ∧ b.cost p < c.cost p) ↔ switch a b < switch b c := by
  have right (p : ℝ) : b.cost p < c.cost p ↔ p < switch b c := by
    rw [switch, lt_div_iff₀ (sub_pos.mpr bc)]
    unfold Point.cost
    constructor <;> intro h <;> linarith only [h]
  simp_rw [show ∀ p, b.cost p < a.cost p ↔ switch a b < p from
    fun p => by rw [← not_le, wins_iff ab, not_le], right]
  exact ⟨fun ⟨_, h, k⟩ => h.trans k, exists_between⟩

/-- A determinant certificate for discarding a competitor at every price.
The inputs may be lower bounds on the two entropy advantages. No ordering
assumption on the first risk is necessary. -/
theorem discard {a b s : Point} {u v : ℝ} (hu : u ≤ s.entropy - a.entropy)
    (hv : v ≤ s.entropy - b.entropy) (good : 0 < u) (safe : b.risk ≤ s.risk)
    (det : 0 < u * (s.risk - b.risk) - v * (s.risk - a.risk))
    {p : ℝ} (hp : 0 ≤ p) : a.cost p < s.cost p ∨ b.cost p < s.cost p := by
  by_contra! h
  unfold Point.cost at h
  have left : u + p * (s.risk - a.risk) ≤ 0 := by linarith only [hu, h.1]
  have right : v + p * (s.risk - b.risk) ≤ 0 := by linarith only [hv, h.2]
  have lt : s.risk < a.risk := by
    by_contra! le
    linarith only [left, good, mul_nonneg hp (sub_nonneg.mpr le)]
  linarith only [det, mul_le_mul_of_nonneg_right left (sub_nonneg.mpr safe),
    mul_le_mul_of_nonneg_right right (sub_nonneg.mpr lt.le)]

end Rati.Condensation.Phase
