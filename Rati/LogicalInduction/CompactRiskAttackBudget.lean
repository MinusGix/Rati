/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskAttackOrders

/-!
# Loss allowances for one finite attack

Add back the feasible purchase loss and the maximum sale loss for
each cell. These adjusted gains are nonnegative on arbitrary paths.
Their sum exceeds twice realized profit by at most two. If all masks
are on, no sale allowance is needed.
-/

namespace Rati.LogicalInduction.Compact.Risk.Attack

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ}
  {f g : Gates Φ} {P : Market Φ ℚ} {w : World} {u H : ℕ × Φ → ℚ} {i : ℕ × Φ}

def credit (eval : World → Φ → ℚ) (f g : Gates Φ) (x : ℕ × Φ → ℚ) (H : ℕ × Φ → ℚ)
    (P : Market Φ ℚ) (n : ℕ) (w : World) (i : ℕ × Φ) : ℚ :=
  mark eval (order f g x H) P n w i + x i * loss eval n w i + (g i).eval P

private theorem purchase {p v a : ℚ} (cap : v ≤ 1) (unit : 0 ≤ a ∧ a ≤ 1)
    (active : a ≠ 0 → p ≤ 1) : 0 ≤ a * (v - p) + (1 - v) := by
  by_cases zero : a = 0
  · simpa [zero] using sub_nonneg.mpr cap
  linarith only [mul_nonneg unit.1 (sub_nonneg.mpr (active zero)),
    mul_nonneg (sub_nonneg.mpr unit.2) (sub_nonneg.mpr cap)]

theorem credit_nonneg (h : Limits W eval)
    (size : ∀ i ∈ S, 0 < H i ∧ H i * u i ≤ 1)
    (ok : Feasible W eval S x) (a : Masks S D d u f) (b : Sales S f g)
    (P : Market Φ ℚ) (hw : w ∈ W.atDay n) (hi : i ∈ S) :
    0 ≤ credit eval f g x H P n w i := by
  have sell := b.nonneg P i hi
  by_cases active : i.1 ≤ n
  · have cap := h.top w (W.anti (Nat.zero_le _) hw) i.2
    have buy := mul_nonneg (ok.1 i hi) (purchase cap (a.unit P i hi) (a.buy P i hi))
    have short : 0 ≤ (g i).eval P * (1 - H i * (eval w i.2 - P i.1 i.2)) := by
      by_cases full : (f i).eval P = 1
      · simp [b.off P i hi full]
      have lt : eval w i.2 - P i.1 i.2 < u i := by linarith only [a.sell P i hi full, cap]
      exact mul_nonneg sell (sub_nonneg.mpr
        ((mul_le_mul_of_nonneg_left lt.le (size i hi).1.le).trans (size i hi).2))
    refine (add_nonneg buy short).trans_eq ?_
    simp only [credit, mark, order, loss, ite_eq_left active, ExpressibleFeature.eval_sub,
      ExpressibleFeature.eval]
    ring
  simpa [credit, mark, loss, active] using sell

theorem allowance (ok : Feasible W eval S x) (hw : w ∈ W.atDay n)
    (f g : Gates Φ) (H : ℕ × Φ → ℚ) (P : Market Φ ℚ) :
    ∑ i ∈ S, credit eval f g x H P n w i ≤
      (∑ i ∈ S, mark eval (order f g x H) P n w i) + 1 + ∑ i ∈ S, (g i).eval P := by
  simp only [credit, sum_add_distrib]
  exact add_le_add_left (add_le_add_right (ok.2 n w hw) _) _

theorem total (ok : Feasible W eval S x) (b : Sales S f g) (P : Market Φ ℚ)
    (hw : w ∈ W.atDay n) :
    ∑ i ∈ S, credit eval f g x H P n w i ≤
      (∑ i ∈ S, mark eval (order f g x H) P n w i) + 2 := by
  apply (allowance ok hw f g H P).trans
  linarith only [b.mass P]

/-- A sale beats the target in the world used to size that sale.
The strict inequality comes from the top of the missing interval. -/
theorem winner (size : 0 < H i ∧ H i * u i ≤ 1) (ok : Feasible W eval S x)
    (a : Masks S D d u f) (hi : i ∈ S) (zero : (f i).eval P = 0)
    (one : (g i).eval P = 1) (top : eval w i.2 ≤ 1) :
    H i * (1 - eval w i.2) < credit eval f g x H P i.1 w i := by
  have gap := a.sell P i hi (by rw [zero]; norm_num)
  simp only [credit, mark, order, loss, ite_eq_left le_rfl, ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval, zero, one]
  linarith only [mul_lt_mul_of_pos_left gap size.1, size.2,
    mul_nonneg (ok.1 i hi) (sub_nonneg.mpr top)]

/-- If every cell buys, collect all discounts except the one unit of
feasible loss in the current world. -/
theorem collected (ok : Feasible W eval S x) (a : Masks S D d u f) (b : Sales S f g)
    (fit : Fits D P) (hw : w ∈ W.atDay n) (late : ∀ i ∈ S, i.1 ≤ n)
    (full : ∀ i ∈ S, (f i).eval P = 1) (H : ℕ × Φ → ℚ) :
    ∑ i ∈ S, x i * d i ≤ (∑ i ∈ S, mark eval (order f g x H) P n w i) + 1 := by
  have none : (∑ i ∈ S, (g i).eval P) = 0 := sum_eq_zero fun i hi => b.off P i hi (full i hi)
  have cost := allowance ok hw f g H P
  rw [none, add_zero] at cost
  refine le_trans (sum_le_sum ?_) cost
  intro i hi
  have price := ((a.edge P fit i hi).resolve_left (by rw [full i hi]; norm_num)).2
  simp only [credit, mark, order, loss, ite_eq_left (late i hi), ExpressibleFeature.eval_sub,
    ExpressibleFeature.eval, full i hi, b.off P i hi (full i hi)]
  linarith only [mul_le_mul_of_nonneg_left price (ok.1 i hi)]

end Rati.LogicalInduction.Compact.Risk.Attack
