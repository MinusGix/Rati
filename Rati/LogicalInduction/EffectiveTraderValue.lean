/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderBlock
import Rati.LogicalInduction.EffectiveSearch

/-!
# Recognizable payoff bounds and computable order values

A strict floor needs one positive margin valid in every surviving world.
A strict win only needs a single witness. Both tests concern the payoff
of a finite order before any market price is subtracted.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program
open Groups.Program (add_prim mul_prim)

variable {Φ World α : Type*}

/-- The rational bound has uniform slack over the whole evidence set. -/
def StrictFloor (W : WorldStream World) (eval : World → Φ → ℚ)
    (n : ℕ) (o : Order Φ) (b : ℚ) : Prop :=
  ∃ d > b, ∀ w ∈ W.atDay n, d ≤ value (eval w) (shares o)

/-- The evidence admits a semidecision procedure for strict lower bounds. -/
def Floors [Primcodable Φ] (W : WorldStream World) (eval : World → Φ → ℚ) : Prop :=
  REPred fun x : ℕ × Order Φ × ℚ => StrictFloor W eval x.1 x.2.1 x.2.2

/-- The evidence admits a semidecision procedure for attainable strict gains. -/
def Winners [Primcodable Φ] (W : WorldStream World) (eval : World → Φ → ℚ) : Prop :=
  REPred fun x : ℕ × Order Φ × ℚ =>
    ∃ w ∈ W.atDay x.1, x.2.2 < value (eval w) (shares x.2.1)

theorem natCast_prim : Primrec (fun n : ℕ => (n : ℚ)) := by
  refine (Primrec.nat_rec₁ (0 : ℚ) (add_prim.comp₂ Primrec₂.right (Primrec₂.const 1))).of_eq ?_
  intro n
  induction n with
  | zero => exact Nat.cast_zero.symm
  | succ n ih => rw [Nat.cast_succ, ← ih]

open Computable in
/-- Add a computable number of computable rational terms. -/
theorem sum_computable [Primcodable α] {f : α → ℕ → ℚ} {m : α → ℕ}
    (hf : Computable₂ f) (hm : Computable m) :
    Computable fun a => ∑ i ∈ range (m a), f a i := by
  let step (a : α) (s : ℕ × ℚ) := s.2 + f a s.1
  have hs : Computable₂ step := add_prim.to_comp.comp (snd.comp snd) (hf.comp fst (fst.comp snd))
  refine (nat_rec hm (const (0 : ℚ)) hs).of_eq ?_
  intro a
  induction m a with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih]

private def entry (p : Φ → ℚ) (o : Order Φ) (i : ℕ) : ℚ :=
  Option.casesOn o[i]? 0 (fun u => u.2 * p u.1)

private theorem entry_sum (p : Φ → ℚ) (o : Order Φ) :
    ∑ i ∈ range o.length, entry p o i = value p (shares o) := by
  induction o with
  | nil => simp
  | cons u o ih =>
    rw [List.length_cons, sum_range_succ', shares_cons, value_add, value_single, add_comm]
    simpa [entry] using congrArg (u.2 * p u.1 + ·) ih

open Computable in
/-- Evaluate orders entry by entry. This allows repeated claims and an empty language. -/
theorem price_computable [Primcodable α] [Primcodable Φ] {p : α → Φ → ℚ}
    (comp : Computable₂ p) : Computable₂ fun a (o : Order Φ) => value (p a) (shares o) := by
  have xs : Computable fun v : (α × Order Φ) × ℕ => v.1.2 := snd.comp fst
  have item : Computable₂ fun v : (α × Order Φ) × ℕ => fun u : Φ × ℚ => u.2 * p v.1.1 u.1 :=
    mul_prim.to_comp.comp (snd.comp snd) (comp.comp (fst.comp (fst.comp fst)) (fst.comp snd))
  have terms : Computable₂ fun v : α × Order Φ => entry (p v.1) v.2 :=
    option_casesOn (list_getElem?.comp xs snd) (const 0) item
  exact (sum_computable terms (list_length.comp snd)).of_eq fun u => entry_sum (p u.1) u.2

end Rati.LogicalInduction.Universal.Effective
