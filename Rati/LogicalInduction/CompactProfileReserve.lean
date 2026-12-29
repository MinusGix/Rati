/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileSyntax

/-!
# Enforcing a uniform loss limit with continuous features

Charge a geometric amount for losses when the current bit settles true.
Reserve the other half unit for the single outstanding false outcome.
The scale factor is a safe reciprocal. It leaves every order with zero
possible loss untouched.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
open Diagonal (discount mark orders)

namespace Syntax

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {P Q : Path} {f g : Bits → Bits}
variable {a : Path → ℕ → ℚ} {H : ℕ → Feature}

/-- The geometric reserve remaining before date n. -/
def reserve (n : ℕ) := (1 / 2 : ℚ) ^ (n + 1)

theorem positive (n : ℕ) : 0 < reserve n := by unfold reserve; positivity

def burden (n : ℕ) (p x : ℚ) :=
  max 1 (max (x * (p - 1) * (reserve (n + 1))⁻¹) (x * p * 2))

def adjust (n : ℕ) (p x : ℚ) := x * (1 / burden n p x)

theorem costs (n : ℕ) (p x : ℚ) :
    adjust n p x * (p - 1) ≤ reserve (n + 1) ∧ adjust n p x * p ≤ 1 / 2 := by
  have pos : 0 < burden n p x := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have left : x * (p - 1) * (reserve (n + 1))⁻¹ ≤ burden n p x :=
    (le_max_left ..).trans (le_max_right ..)
  have right : x * p * 2 ≤ burden n p x :=
    (le_max_right ..).trans (le_max_right ..)
  rw [← div_eq_mul_inv, div_le_iff₀ (positive _)] at left
  have norm (z : ℚ) : adjust n p x * z = x * z / burden n p x := by
    simp only [adjust, div_eq_mul_inv]
    ring
  rw [norm, norm, div_le_iff₀ pos, div_le_iff₀ pos]
  constructor <;> linarith only [left, right]

theorem unchanged {p x : ℚ} (a : x * (p - 1) ≤ 0) (b : x * p ≤ 0) (n : ℕ) :
    adjust n p x = x := by
  have le : max (x * (p - 1) * (reserve (n + 1))⁻¹) (x * p * 2) ≤ 1 := by
    exact max_le ((mul_nonpos_of_nonpos_of_nonneg a (inv_nonneg.mpr (positive _).le)).trans
      zero_le_one) ((mul_nonpos_of_nonpos_of_nonneg b (by norm_num)).trans zero_le_one)
  simp [adjust, burden, max_eq_left le]

def protect (H : ℕ → Feature) (n : ℕ) : Feature :=
  let p : Feature := .price n n
  let cost : Feature := .mul (.mul (H n) (p.sub (.const 1))) (.const (reserve (n + 1))⁻¹)
  let openCost : Feature := .mul (.mul (H n) p) (.const 2)
  .mul (H n) (.safeInv (.max cost openCost))

theorem Legal.protect (legal : Legal H) : Legal (protect H) := by
  intro n
  simp [Syntax.protect, ExpressibleFeature.rank, legal n]

theorem eval (H : ℕ → Feature) (P : Path) (n : ℕ) :
    (protect H n).eval P = adjust n (P n n) ((H n).eval P) := by
  simp only [protect, ExpressibleFeature.eval, ExpressibleFeature.eval_sub, adjust, burden]

theorem safe_orders (H : ℕ → Feature) :
    Funded (fun P => orders (fun n => (protect H n).eval P)) := by
  intro P
  let a (n) := (protect H n).eval P
  have loss (n) : a n * (P n n - 1) ≤ reserve (n + 1) ∧ a n * P n n ≤ 1 / 2 := by
    rw [show a n = _ from eval H P n]
    exact costs ..
  have floor (n) : reserve n - 1 / 2 ≤ mark (discount P) a n := by
    induction n with
    | zero => norm_num [mark, reserve]
    | succ n ih =>
      rw [mark, sum_range_succ, discount]
      unfold mark at ih
      have shift : reserve (n + 1) = reserve n * (1 / 2) := pow_succ _ _
      linarith only [(loss n).1, ih, shift]
  apply (Diagonal.marks_iff P a (fun x => -1 ≤ x)).mpr
  intro n
  constructor
  · linarith only [floor (n + 1), positive (n + 1)]
  have prev := floor n
  unfold mark at prev ⊢
  rw [sum_range_succ, discount]
  linarith only [prev, (loss n).2, positive n]

theorem funded (legal : Legal H) : Funded (code legal.protect).toTrader := by
  intro P
  rw [code_eq]
  exact safe_orders H P

theorem preserve (legal : Legal H) (P : Path)
    (free : ∀ n, (H n).eval P * (P n n - 1) ≤ 0 ∧ (H n).eval P * P n n ≤ 0) :
    (code legal.protect).toTrader P = (code legal).toTrader P := by
  rw [code_eq, code_eq]
  refine congrArg orders (funext fun n => ?_)
  rw [eval, unchanged (free n).1 (free n).2]

end Syntax

end Rati.LogicalInduction.Compact.Profile
