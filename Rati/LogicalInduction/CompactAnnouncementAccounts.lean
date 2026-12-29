/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementPool
import Rati.LogicalInduction.CompactAnnouncementPolicies

/-!
# Entering and continuing adaptive trading accounts

The initial purchase buys the full current holdings at the entry
scale, using only the assigned cash. A continuing account places
the trader's new order at its original scale. No quote has to
price every nonnegative position nonnegatively.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Barrier (balance deposit weight share book Active account pool)
open Game.Replay (Request request)
open Function (update)

variable {f g : Family Φ}

noncomputable def previous (f : Family Φ) (H : Market Φ ℚ) (i n : ℕ) : Gamble Φ ℚ :=
  (deposit i - ∑ t ∈ range n, Universal.value (H t) (f i.unpair.1 H t),
   ∑ t ∈ range n, f i.unpair.1 H t)

theorem previous_succ (f : Family Φ) (H : Market Φ ℚ) (i n : ℕ) :
    previous f H i (n+1) = book f H i n := rfl

theorem previous_eq (ok : ∀ j, Legal (f j)) (same : ∀ t < n, P t = Q t) (i : ℕ) :
    previous f P i n = previous f Q i n := by
  have orders (t) (ht : t ∈ range n) : f i.unpair.1 P t = f i.unpair.1 Q t :=
    (ok _).causal _ _ _ fun d le => same d (le.trans_lt (mem_range.mp ht))
  unfold previous
  congr 1
  · congr 1
    exact sum_congr rfl fun t ht => by rw [same t (mem_range.mp ht), orders t ht]
  exact sum_congr rfl orders

theorem current (ok : ∀ j, Legal (f j)) (i n) (H : Market Φ ℚ) (p : Φ → ℚ) :
    book f (update H n p) i n =
      next (previous f H i n) p (request (f i.unpair.1) n H p) := by
  have before : ∀ t < n, update H n p t = H t := fun _ ht => Function.update_of_ne ht.ne ..
  rw [← previous_eq ok before]
  unfold book balance Universal.holdings previous next trade request
  simp only [sum_range_succ, Function.update_self, Prod.mk_add_mk, sub_eq_add_neg,
    neg_add, add_comm, add_left_comm]

theorem entry_bid (ok : ∀ j, Legal (f j)) (H : Market Φ ℚ) (n) :
    Bid Φ (fun p => share f (update H n p) n • (book f (update H n p) n n).2) := by
  let a := previous f H n n
  have bid := (ok n.unpair.1).bid n H
  have price : Scalar Φ (fun p => value a p) := (Scalar.const a.1).add (.cost a.2)
  have amount : Scalar Φ (fun p => share f (update H n p) n) := by
    have scalar := (Scalar.const (weight n)).mul (((Scalar.const 1).add price.abs).safeInv)
    have eq (p : Φ → ℚ) : share f (update H n p) n =
        weight n * (1 / max 1 (1 + |value a p|)) := by
      rw [share, current ok, Function.update_self, self_financing,
        max_eq_right (le_add_of_nonneg_right (abs_nonneg _)), mul_one_div]
    simp only [eq]
    exact scalar
  simp only [current ok, next, Prod.snd_add, trade]
  exact ((Bid.fixed a.2).add bid).scale amount

theorem entry (ok : ∀ j, Legal (f j)) (H : Market Φ ℚ) (n) :
    Covers W eval n (weight n, 0) (fun p => account W eval f (update H n p) n n) := by
  refine ⟨_, entry_bid ok H n, fun p => ?_⟩
  let P := update H n p
  by_cases on : Active W eval f P n n
  case neg => exact .inl (ite_eq_right on)
  refine .inr fun w hw => ⟨Barrier.solvent W eval f P n n w hw, ?_⟩
  have cap := Barrier.entry (W := W) (eval := eval) (f := f) (P := P) n
  have paid : P n = p := Function.update_self ..
  rw [paid, account, ite_eq_left on, value_scale] at cap
  change value (account W eval f P n n) _ ≤
    value (next (weight n, 0) p (share f P n • (book f P n n).2)) _
  rw [account, ite_eq_left on, value_scale, mark_next, value_cash, Universal.value_smul,
    Universal.value_smul]
  change share f P n * ((book f P n n).1 + Universal.value p (book f P n n).2) ≤ _ at cap
  change share f P n * ((book f P n n).1 + Universal.value (eval w) (book f P n n).2) ≤ _
  linarith only [cap]

theorem continue_account (ok : ∀ j, Legal (f j)) (H : Market Φ ℚ) (le : i ≤ n) :
    Covers W eval (n+1) (account W eval f H i n)
      (fun p => account W eval f (update H (n+1) p) i (n+1)) := by
  have bid := ((ok i.unpair.1).bid (n+1) H).scale (.const (share f H i))
  refine ⟨_, bid, fun p => ?_⟩
  let P := update H (n+1) p
  by_cases on : Active W eval f P i (n+1)
  case neg => exact .inl (ite_eq_right on)
  have same (t) (ht : t ≤ n) : P t = H t := Function.update_of_ne (Nat.lt_succ_of_le ht).ne ..
  have before (t) (ht : t ≤ n) : book f P i t = book f H i t :=
    previous_eq (n := t+1) ok (fun _ h => same _ ((Nat.le_of_lt_succ h).trans ht)) i
  have active : Active W eval f H i n := fun t ht => by
    rw [← before t ht]
    exact on t (Nat.le_succ_of_le ht)
  have eq : share f P i = share f H i := by rw [share, before i le, same i le]; rfl
  refine .inr fun w hw => ⟨Barrier.solvent W eval f P i (n+1) w hw, ?_⟩
  change value (account W eval f P i (n+1)) _ ≤
    value (next _ p (share f H i • request (f i.unpair.1) (n+1) H p)) _
  rw [account, account, ite_eq_left on, ite_eq_left active, value_scale, eq]
  unfold P
  rw [current ok, previous_succ, mark_next, mark_next, value_scale,
    Universal.value_smul, Universal.value_smul]
  exact le_of_eq (by ring)

theorem first_account (ok : ∀ j, Legal (f j)) (H : Market Φ ℚ) (le : i ≤ m) :
    Covers W eval m (weight i, 0)
      (fun p => account W eval (Game.delay m f) (update H m p) i m) := by
  rcases le.eq_or_lt with rfl | early
  · exact entry (delay ok _) _ _
  refine ⟨_, .fixed 0, fun p => .inr fun w hw => ⟨Barrier.solvent W eval _ _ _ _ w hw, ?_⟩⟩
  let P := update H m p
  have cash (t) : book (Game.delay m f) P i t = (deposit i, 0) := by
    simp only [book, Game.delay, ite_eq_left ((Nat.unpair_left_le i).trans_lt early),
      Game.balance_zero]
  have cap := Barrier.entry (W := W) (eval := eval) (f := Game.delay m f) (P := P) i
  rw [mark_next, value_cash, Universal.value_zero, Universal.value_zero, sub_self, add_zero]
  change value (account W eval (Game.delay m f) P i m) _ ≤ _
  by_cases on : Active W eval (Game.delay m f) P i m
  · have active : Active W eval (Game.delay m f) P i i := fun _ ht => on _ (ht.trans early.le)
    rw [account, ite_eq_left active, cash, value_scale, value_cash] at cap
    rw [account, ite_eq_left on, cash, value_scale, value_cash]
    exact cap
  rw [account, ite_eq_right on, Barrier.zero]
  exact (Barrier.positive _).le

end Announcement

end Rati.LogicalInduction.Compact
