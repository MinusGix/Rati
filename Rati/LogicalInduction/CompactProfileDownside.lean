/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileRealization
import Rati.LogicalInduction.EffectiveReaderTransfer

/-!
# A trader with unbounded downside

A second schedule can require the trader to risk more than the
whole prior mark. If this happens infinitely often there is no
lower bound. If it stops, the finite change in orders leaves the
first schedule's exploitation status unchanged.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal Universal.Effective
open Diagonal (discount mark orders)

namespace Downside

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {f g : Bits → Bits} {P Q : Path}

/-- On an override, choose the side exposing at least half the size
to a loss. Earlier claims have all settled by the current date. -/
def order (f g : Bits → Bits) (P : Path) (n : ℕ) (b : ℚ) :=
  let size := 2 * (|b| + (n : ℚ) + 1)
  if g (tape P) n then
    if 1 / 2 ≤ P n n then size else -size
  else Pulse.quantity (f (tape P)) P n

def cash (f g : Bits → Bits) (P : Path) : ℕ → ℚ
  | 0 => 0
  | n + 1 => cash f g P n + order f g P n (cash f g P n) * discount P n

def size (f g : Bits → Bits) (P : Path) (n : ℕ) := order f g P n (cash f g P n)

noncomputable def trade (f g : Bits → Bits) (P : Path) := orders (size f g P)

theorem cash_eq (f g : Bits → Bits) (P : Path) (n : ℕ) :
    mark (discount P) (size f g P) n = cash f g P n := by
  induction n with
  | zero => simp [mark, cash]
  | succ n ih =>
    rw [mark, sum_range_succ]
    exact congrArg (fun b => b + size f g P n * discount P n) ih

theorem risk (f : Bits → Bits) (act : g (tape P) n = true) :
    cash f g P (n+1) ≤ -((n : ℚ)+1) ∨ cash f g P (n+1) - size f g P n ≤ -((n : ℚ)+1) := by
  let b := cash f g P n
  have pos : 0 ≤ 2 * (|b| + (n : ℚ) + 1) := by positivity
  rw [cash, size, order, act, discount]
  by_cases high : 1 / 2 ≤ P n n
  · right
    simp only [ite_true, ite_eq_left high]
    linarith only [le_abs_self b, mul_le_mul_of_nonneg_left high pos]
  left
  simp only [ite_true, ite_eq_right high]
  linarith only [le_abs_self b, mul_le_mul_of_nonneg_left (le_of_not_ge high) pos]

theorem broke (f : Bits → Bits) (often : ¬ Quiet (g (tape P))) :
    ¬ BoundedBelowStream bits bitPayoff P (trade f g P) := by
  rintro ⟨B, floor⟩
  obtain ⟨N, lt⟩ := exists_nat_gt B
  obtain ⟨n, late, act⟩ := not_not.mp (mt quiet_iff.mpr often) N
  have over : B < (n : ℚ) := lt.trans_le (Nat.cast_le.mpr late)
  have ok := (Diagonal.marks_iff P (size f g P) (fun x => -B ≤ x)).mp floor n
  rw [cash_eq] at ok
  rcases risk f act with bound | bound <;> linarith only [ok.1, ok.2, over, bound]

theorem ordinary (f : Bits → Bits) (stop : Quiet (g (tape P))) :
    ExploitsStream bits bitPayoff P (trade f g P) ↔ ExploitsStream bits bitPayoff P (run f P) := by
  obtain ⟨i, off⟩ := stop
  have bounded (j : ℕ) : ∃ b : ℚ, ∀ w ∈ bits.atDay 0, |bitPayoff w j| ≤ b := by
    refine ⟨1, fun w _ => ?_⟩
    unfold bitPayoff
    split <;> norm_num
  have zero : FiniteCost (fun _ => (0 : ℚ)) := ⟨fun _ => le_rfl, 0, by simp⟩
  have eq (n) (le : i ≤ n) : trade f g P n = run f P n := by
    simp [trade, run, Pulse.trade_eq, orders, size, order, off n le]
  obtain ⟨M, _, cap⟩ := Reader.close_of_tail (P := P) (Q := P)
    (T := trade f g P) (T' := run f P) bounded zero
    ⟨i, fun n le _ _ => by simp [dayProfit, eq n le]⟩
  refine ⟨fun win => Reader.exploits_of_gap (M := M) win fun n w hw => ?_,
    fun win => Reader.exploits_of_gap (M := M) win fun n w hw => (le_abs_self _).trans (cap n w hw)⟩
  exact (le_abs_self _).trans ((abs_sub_comm ..).trans_le (cap n w hw))

theorem safe (f g : Bits → Bits) (P : Path) :
    ¬ ExploitsStream bits bitPayoff P (trade f g P) ↔
      Quiet (f (tape P)) ∨ ¬ Quiet (g (tape P)) := by
  by_cases stop : Quiet (g (tape P))
  · rw [ordinary f stop, run_safe, or_iff_left (not_not.mpr stop)]
  exact iff_of_true (fun win => broke f stop win.1) (.inr stop)

end Downside

end Rati.LogicalInduction.Compact.Profile
