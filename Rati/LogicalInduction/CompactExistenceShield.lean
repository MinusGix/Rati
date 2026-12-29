/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceCash

/-!
# Expressing and verifying the wealth adjustment

The expression for today's balance is built from the earlier
adjusted orders. The operation is causal and preserves local
observation of the program text.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

open Profile.Syntax
open Diagonal (orders)
variable {C : Programs I}
variable {H : Bits → I → ℕ → Feature}

namespace Shield

open Diagonal (mark discount)
variable {b p x : ℚ} {r : ℕ → Feature}

def order (n : ℕ) (balance x : Feature) : Feature :=
  let p : Feature := .price n n
  let left : Feature := .mul (.const 2) (.mul x (p.sub (.const 1)))
  let right : Feature := .mul (.const 2) (.mul x p)
  let money : Feature := .mul (.const 2) (.add (.const 1) balance)
  .mul x ((ExpressibleFeature.const 1).min (.mul money (.safeInv (.max left right))))

def update (n : ℕ) (balance x : Feature) : Feature :=
  .add balance (.mul (order n balance x) ((ExpressibleFeature.const 1).sub (.price n n)))

def balance (r : ℕ → Feature) : ℕ → Feature
  | 0 => .const 0
  | n+1 => update n (balance r n) (r n)

def guarded (r : ℕ → Feature) (n : ℕ) := order n (balance r n) (r n)

theorem rank (n : ℕ) (a x : Feature) (ha : a.rank ≤ n) (hx : x.rank ≤ n) :
    (order n a x).rank ≤ n := by
  simp [order, ExpressibleFeature.rank_min, ExpressibleFeature.rank, ha, hx]

theorem legal (ok : Legal r) : Legal (guarded r) := by
  have cash (n) : (balance r n).rank ≤ n := by
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      apply Nat.le_succ_of_le
      rw [balance]
      simp [update, ExpressibleFeature.rank, ih, rank n _ _ ih (ok n)]
  exact fun n => rank _ _ _ (cash n) (ok n)

theorem list (visible : FormulaList H) : FormulaList (fun u i => guarded (H u i)) := by
  intro i n
  have see (k) : Reads fun u => balance (H u i) k := by
    induction k with
    | zero => exact Reads.const _
    | succ k ih => exact (ih.pair (visible i k)).map fun z => update k z.1 z.2
  exact ((see n).pair (visible i n)).map fun z => order n z.1 z.2

theorem eval (r : ℕ → Feature) (P : Path) (n : ℕ) :
    (guarded r n).eval P = clip ((balance r n).eval P) (P n n) ((r n).eval P) := by
  simp [guarded, order, clip, factor, debt, ExpressibleFeature.eval]

theorem next (r : ℕ → Feature) (P : Path) (n : ℕ) :
    (balance r (n+1)).eval P =
      (balance r n).eval P + (guarded r n).eval P * (1 - P n n) := by
  simp [balance, update, guarded, ExpressibleFeature.eval]

theorem actual (r : ℕ → Feature) (P : Path) (n : ℕ) :
    (balance r n).eval P = mark (discount P) (fun j => (guarded r j).eval P) n := by
  induction n with
  | zero => simp [balance, mark, ExpressibleFeature.eval]
  | succ n ih =>
    rw [next, ih]
    exact (sum_range_succ _ _).symm

theorem floor (ok : Legal r) : Profile.Funded (code (legal ok)).toTrader := by
  intro P
  rw [code_eq]
  apply (Diagonal.marks_iff _ _ (fun x => -1 ≤ x)).mpr
  have bound (n) : -1 ≤ (balance r n).eval P := by
    induction n with
    | zero => norm_num [balance, ExpressibleFeature.eval]
    | succ n ih =>
      rw [next, eval]
      exact (limits ih _ _).1
  intro n
  rw [← actual, next, eval]
  exact limits (bound n) _ _

theorem unchanged (ok : Legal r)
    (matchOrders : orders (fun n => (r n).eval P) = Pulse.trade u P) :
    (code (legal ok)).toTrader P = Pulse.trade u P := by
  have same (n) : (r n).eval P = Pulse.quantity u P n := by
    rw [Pulse.trade_eq] at matchOrders
    simpa only [orders, Finsupp.single_eq_same] using
      congrArg (fun t : Trader ℕ ℚ => t n n) matchOrders
  have equal (n) : (balance r n).eval P = Pulse.cash u P n := by
    induction n with
    | zero => simp [balance, ExpressibleFeature.eval, Pulse.cash, mark]
    | succ n ih =>
      rw [next, eval, ih, same, pulse]
      exact (sum_range_succ _ _).symm
  rw [code_eq, Pulse.trade_eq]
  exact congrArg orders (funext fun n => by rw [eval, equal, same, pulse])

end Shield

end Language

end Existence

end Rati.LogicalInduction.Compact
