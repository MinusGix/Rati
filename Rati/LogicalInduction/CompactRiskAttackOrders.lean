/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskAttackChoice

/-!
# Compiling a finite set of dated orders

Add each feature to the orders on its own date, with half the
indicated quantity. The factor of two in the profit identity pays
for two independent unit loss allowances, one for purchases and
one for sales. Several cells may share a date.
-/

namespace Rati.LogicalInduction.Compact.Risk.Attack

open Finset

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ}

variable {f g q : Gates Φ} {i : ℕ × Φ}

def order (f g : Gates Φ) (x H : ℕ × Φ → ℚ) : Gates Φ :=
  fun i => .sub (.mul (.const (x i)) (f i)) (.mul (.const (H i)) (g i))

theorem order_rank {u : ℕ × Φ → ℚ} (a : Masks S D d u f) (b : Sales S f g)
    (H : ℕ × Φ → ℚ) (hi : i ∈ S) :
    (order f g x H i).rank ≤ i.1 := by
  rw [order, ExpressibleFeature.rank_sub]
  exact max_le (max_le (Nat.zero_le _) (a.rank i hi)) (max_le (Nat.zero_le _) (b.rank i hi))

def mark (eval : World → Φ → ℚ) (q : Gates Φ) (P : Market Φ ℚ)
    (n : ℕ) (w : World) (i : ℕ × Φ) : ℚ :=
  if i.1 ≤ n then (q i).eval P * (eval w i.2 - P i.1 i.2) else 0

private def attach (C : ExprStrategy Φ ℚ) (i : ℕ × Φ) (q : Gates Φ)
    (legal : (q i).rank ≤ i.1) : ExprStrategy Φ ℚ where
  day n := if i.1 = n then ⟨(i.2, .mul (.const (1/2)) (q i)) :: (C.day n).orders⟩
    else C.day n
  causal n := by
    split
    · next eq =>
      exact max_le (max_le (Nat.zero_le _) (legal.trans_eq eq)) (C.causal n)
    exact C.causal n

private theorem one (C : ExprStrategy Φ ℚ) (legal : (q i).rank ≤ i.1)
    (P : Market Φ ℚ) (w : World) (k : ℕ) :
    2 * dayProfit P eval ((attach C i q legal).toTrader P) w k =
      (if i.1 = k then (q i).eval P * (eval w i.2 - P i.1 i.2) else 0) +
        2 * dayProfit P eval (C.toTrader P) w k := by
  by_cases eq : i.1 = k
  · subst k
    simp [attach, dayProfit, ExprStrategy.toTrader, DayStrategy.toPortfolio,
      portfolioProfit_add, ExpressibleFeature.eval]
    ring
  simp [attach, dayProfit, ExprStrategy.toTrader, eq]

private theorem added (C : ExprStrategy Φ ℚ) (legal : (q i).rank ≤ i.1)
    (P : Market Φ ℚ) (w : World) (n : ℕ) :
    2 * worldProfit P eval ((attach C i q legal).toTrader P) w n =
      mark eval q P n w i + 2 * worldProfit P eval (C.toTrader P) w n := by
  simp only [worldProfit, mul_sum, one, sum_add_distrib]
  simp [sum_ite_eq, mark]

/-- Turn legal quantities into one trader with no orders before the start. -/
theorem assemble (eval : World → Φ → ℚ) (late : ∀ i ∈ S, m ≤ i.1)
    (legal : ∀ i ∈ S, (q i).rank ≤ i.1) :
    ∃ C : ExprStrategy Φ ℚ, (∀ n < m, (C.day n).orders = []) ∧
      ∀ P n w, 2 * worldProfit P eval (C.toTrader P) w n = ∑ i ∈ S, mark eval q P n w i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    let zero : ExprStrategy Φ ℚ := ⟨fun _ => ⟨[]⟩, fun _ => Nat.zero_le _⟩
    refine ⟨zero, fun _ _ => rfl, fun P n w => ?_⟩
    simp [worldProfit, dayProfit, zero, ExprStrategy.toTrader, DayStrategy.toPortfolio]
  | @insert i S fresh ih =>
    obtain ⟨C, quiet, profit⟩ := ih (fun j hj => late j (mem_insert_of_mem hj))
      (fun j hj => legal j (mem_insert_of_mem hj))
    refine ⟨attach C i q (legal i (mem_insert_self ..)), ?_, fun P n w => ?_⟩
    · intro n hn
      have ne := (hn.trans_le (late i (mem_insert_self ..))).ne'
      simp [attach, ne, quiet n hn]
    rw [added, profit, sum_insert fresh]

end Rati.LogicalInduction.Compact.Risk.Attack
