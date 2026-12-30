/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPulse

/-!
# Effective implementation of the activation trader

The only state is the number of sales. The state update and order
are primitive recursive in that count, today's activation bit and
the current quote. They can be evaluated uniformly from finite input
lists, or along any computable pair of input streams.
-/

namespace Rati.LogicalInduction.Compact.Pulse

open Universal.Effective
open scoped Universal.Groups.Program
open Universal.Groups.Program (mkRat_prim mul_prim sub_prim le_prim)

variable {α : Type*} [Primcodable α] {f : α → ℕ → Bool} {M : α → Market ℕ ℚ}

open Primrec in
theorem limit_prim : Primrec Signal.limit := by
  have fraction : Primrec fun n : ℕ => 1 / (n : ℚ) := by
    refine (mkRat_prim.comp (const 1) Primrec.id).of_eq ?_
    intro n
    simp [Rat.mkRat_eq_divInt, Rat.divInt_eq_div]
  have power : Primrec fun n : ℕ => (1 / 2 : ℚ)^n := by
    refine (Primrec.nat_rec₁ (1 : ℚ)
      (mul_prim.comp₂ Primrec₂.right (Primrec₂.const (1 / 2)))).of_eq ?_
    intro n
    induction n with
    | zero => exact (pow_zero _).symm
    | succ n ih => rw [pow_succ, ← ih]
  refine (mul_prim.comp (power.comp succ) (fraction.comp succ)).of_eq fun n => ?_
  simp [Signal.limit, div_eq_mul_inv]

/-- One comparison on the current date. -/
def sell (x : Bool × ℚ) (k : ℕ) : Bool := x.1 && decide (1 - x.2 ≤ Signal.limit k)

def advance (x : Bool × ℚ) (k : ℕ) : ℕ := if sell x k then k + 1 else k

def emit (x : Bool × ℚ) (k : ℕ) : ℚ :=
  if sell x k then -((k : ℚ) + 1) / 2 else if x.1 then 1 / 2 else 0

theorem sales_advance (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    sales fire P (n + 1) = advance (fire n, P n n) (sales fire P n) := by
  rw [sales, Spread.Stage.count]
  rfl

theorem trade_emit (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    trade fire P n = Finsupp.single n (emit (fire n, P n n) (sales fire P n)) := by
  rw [trade_eq]
  rfl

open Primrec in
theorem sell_prim : Primrec₂ sell :=
  Primrec.and.comp (fst.comp fst)
    (le_prim.decide.comp (sub_prim.comp (const 1) (snd.comp fst)) (limit_prim.comp snd))

open Primrec in
theorem advance_prim : Primrec₂ advance :=
  Primrec.ite (Primrec.eq.comp sell_prim (const true)) (succ.comp snd) snd

open Primrec in
theorem emit_prim : Primrec₂ emit := by
  have short : Primrec fun k : ℕ => -((k : ℚ) + 1) / 2 := by
    refine (mul_prim.comp (natCast_prim.comp succ) (const (-(1 / 2)))).of_eq ?_
    intro k
    rw [Nat.cast_succ]
    ring
  exact Primrec.ite (Primrec.eq.comp sell_prim (const true)) (short.comp snd)
    (Primrec.ite (Primrec.eq.comp (fst.comp fst) (const true)) (const (1 / 2)) (const 0))

private theorem sales_rec (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    Nat.rec (motive := fun _ => ℕ) 0 (fun i k => advance (fire i, P i i) k) n =
      sales fire P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change advance (fire n, P n n) _ = _
    rw [ih, sales_advance]

open Primrec in
theorem sales_prim (act : Primrec₂ f) (diag : Primrec₂ fun a i => M a i i) :
    Primrec₂ fun a i => sales (f a) (M a) i := by
  let step (a : α) (v : ℕ × ℕ) := advance (f a v.1, M a v.1 v.1) v.2
  have cs : Primrec₂ step :=
    advance_prim.comp ((act.comp fst (fst.comp snd)).pair (diag.comp fst (fst.comp snd)))
      (snd.comp snd)
  exact (nat_rec (const 0) cs).of_eq fun a i => sales_rec (f a) (M a) i

open Primrec in
theorem quantity_prim (act : Primrec₂ f) (diag : Primrec₂ fun a i => M a i i) :
    Primrec₂ fun a i => quantity (f a) (M a) i := by
  have previous := (sales_prim (M := M) act diag).comp fst snd
  exact (emit_prim.comp ((act.comp fst snd).pair (diag.comp fst snd)) previous).to₂.of_eq
    fun _ _ => rfl

open Computable in
theorem sales_comp (act : Computable₂ f) (diag : Computable₂ fun a i => M a i i) :
    Computable₂ fun a i => sales (f a) (M a) i := by
  let step (a : α × ℕ) (v : ℕ × ℕ) := advance (f a.1 v.1, M a.1 v.1 v.1) v.2
  have cs : Computable₂ step :=
    advance_prim.to_comp.comp ((act.comp (fst.comp fst) (fst.comp snd)).pair
      (diag.comp (fst.comp fst) (fst.comp snd))) (snd.comp snd)
  exact (nat_rec snd (const 0) cs).of_eq fun v => sales_rec (f v.1) (M v.1) v.2

open Computable in
theorem quantity_comp (act : Computable₂ f) (diag : Computable₂ fun a i => M a i i) :
    Computable₂ fun a i => quantity (f a) (M a) i := by
  have previous := (sales_comp (M := M) act diag).comp fst snd
  exact (emit_prim.to_comp.comp ((act.comp fst snd).pair (diag.comp fst snd)) previous).of_eq
    fun _ => rfl

/-- Send the whole order in the encoding used by effective schedules. -/
def order (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) : Order ℕ := [(n, quantity fire P n)]

theorem shares_order (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    shares (order fire P n) = trade fire P n := by
  simp [order, trade_eq, Diagonal.orders]

theorem order_prim (act : Primrec₂ f) (diag : Primrec₂ fun a i => M a i i) :
    Primrec₂ fun a i => order (f a) (M a) i :=
  Primrec.list_cons.comp (Primrec.snd.pair (quantity_prim (M := M) act diag)) (.const [])

theorem order_comp (act : Computable₂ f) (diag : Computable₂ fun a i => M a i i) :
    Computable₂ fun a i => order (f a) (M a) i :=
  Computable.list_cons.comp (Computable.snd.pair (quantity_comp (M := M) act diag)) (.const [])

theorem trade_mem {fire : ℕ → Bool} {P : Market ℕ ℚ} (act : Computable fire)
    (diag : Computable fun i => P i i) : trade fire P ∈ schedules ℕ := by
  have comp := order_comp (f := fun _ : ℕ => fire) (M := fun _ => P)
    (act.comp Computable.snd) (diag.comp Computable.snd)
  exact ⟨_, comp.comp (.const 0) .id, shares_order fire P⟩

/-- Read the activation bits and fresh prices in chronological order
through today. The empty input produces a zero order. -/
def read (xs : List (Bool × ℚ)) : Order ℕ :=
  order (fun i => (xs.getD i (false, 0)).1)
    (fun i _ => (xs.getD i (false, 0)).2) (xs.length - 1)

open Primrec in
theorem read_prim : Primrec read := by
  let F (xs : List (Bool × ℚ)) (i : ℕ) := (xs.getD i (false, 0)).1
  let P (xs : List (Bool × ℚ)) (i _ : ℕ) := (xs.getD i (false, 0)).2
  have input := (list_getD (false, (0 : ℚ))).comp fst snd
  have output := order_prim (f := F) (M := P) (fst.comp input) (snd.comp input)
  exact output.comp Primrec.id (nat_sub.comp list_length (const 1))

theorem read_eq (fire : ℕ → Bool) (P : Market ℕ ℚ) (n : ℕ) :
    shares (read ((List.range (n + 1)).map fun i => (fire i, P i i))) = trade fire P n := by
  rw [read, List.length_map, List.length_range, Nat.add_sub_cancel, shares_order]
  have entry (i : ℕ) (le : i ≤ n) :
      ((List.range (n + 1)).map fun j => (fire j, P j j)).getD i (false, 0) = (fire i, P i i) := by
    have small : i < ((List.range (n + 1)).map fun j => (fire j, P j j)).length := by
      simpa using Nat.lt_succ_of_le le
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem small]
    simp
  exact congr (fun i le => congrArg Prod.fst (entry i le))
    (fun i le => congrArg Prod.snd (entry i le))

end Rati.LogicalInduction.Compact.Pulse
