/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderAnytime

/-!
# Computing an anytime trader

The construction only searches the bounded range of exponents that
can be pursued in its current window. The sparsity constant is a
parameter and no proof of sparsity is used during execution.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {T : ℕ → ℕ} {C B k : ℕ}

theorem dyadic_prim : Primrec (fun t : ℕ => (2 : ℕ)^t) := by
  refine (Primrec.nat_rec₁ (1 : ℕ)
    (Primrec.nat_mul.comp₂ Primrec₂.right (Primrec₂.const 2))).of_eq ?_
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ, ← ih]

namespace Plan

private theorem best_find (T : ℕ → ℕ) (b n : ℕ) :
    best T b n = Nat.findGreatest (fun k => T k ≤ b) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [best, Nat.findGreatest_succ, ih]

open Primrec in
theorem index_prim (comp : Primrec T) : Primrec (index T) := by
  have test : PrimrecRel fun t k => T k ≤ 2^(t+1) :=
    nat_le.comp (comp.comp snd) (dyadic_prim.comp (succ.comp fst))
  exact (nat_findGreatest Primrec.id test).of_eq fun t => (best_find T (2^(t+1)) t).symm

open Computable in
theorem index_comp (comp : Computable T) : Computable (index T) := by
  let step (t : ℕ) (p : ℕ × ℕ) := if T (p.1 + 1) ≤ 2^(t+1) then p.1 + 1 else p.2
  have check : Computable₂ step := by
    have i : Computable fun x : ℕ × ℕ × ℕ => x.2.1 + 1 := succ.comp (fst.comp snd)
    have ok : Computable fun x : ℕ × ℕ × ℕ => decide (T (x.2.1+1) ≤ 2^(x.1+1)) :=
      Primrec.nat_le.decide.to_comp.comp (comp.comp i) (dyadic_prim.to_comp.comp (succ.comp fst))
    exact (ok.cond i (snd.comp snd)).of_eq fun _ => Bool.cond_decide _ _ _
  have eq (t n : ℕ) : Nat.rec (motive := fun _ => ℕ) 0
      (fun i x => step t (i, x)) n = best T (2^(t+1)) n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change step t (n, _) = _
      rw [best, ih]
  exact (nat_rec Computable.id (const 0) check).of_eq fun t => eq t t

open Primrec in
theorem start_prim (C : ℕ) : Primrec (start C) :=
  nat_mul.comp (const (4 * (2*C + 3))) (nat_sub.comp dyadic_prim (const 1))

/-- All arithmetic besides choosing the index is primitive recursive. -/
def plan (C : ℕ) (x : (ℕ × ℕ) × List ℚ × ℚ) : ℚ :=
  phase (2^(x.1.2+1)) ((2*C+2) * 2^(x.1.1 - x.1.2)) x.2.1 x.2.2

open Primrec in
theorem plan_prim (C : ℕ) : Primrec (plan C) := by
  have params : Primrec fun x : ℕ × ℕ => (2^(x.2+1), (2*C+2) * 2^(x.1 - x.2)) :=
    (dyadic_prim.comp (succ.comp snd)).pair
      (nat_mul.comp (const (2*C+2)) (dyadic_prim.comp (nat_sub.comp fst snd)))
  have inputs : Primrec fun x : (ℕ × ℕ) × List ℚ × ℚ =>
      ((2^(x.1.2+1), (2*C+2) * 2^(x.1.1 - x.1.2)), x.2) :=
    (params.comp fst).pair snd
  exact (phase_prim.comp inputs).of_eq fun _ => rfl

open Primrec in
theorem run_prim (comp : Primrec T) (C : ℕ) : Primrec₂ (run T C) :=
  series_prim (g := fun t => phase (height T t) (bits T C t)) (start_prim C) (by
    have inputs : Primrec fun x : ℕ × List ℚ × ℚ => ((x.1, index T x.1), x.2) :=
      (fst.pair ((index_prim comp).comp fst)).pair snd
    exact ((plan_prim C).comp inputs).of_eq fun _ => rfl)

open Computable in
theorem run_comp (comp : Computable T) (C : ℕ) : Computable₂ (run T C) :=
  series_comp (g := fun t => phase (height T t) (bits T C t)) (start_prim C) (by
    have inputs : Computable fun x : ℕ × List ℚ × ℚ => ((x.1, index T x.1), x.2) :=
      (fst.pair ((index_comp comp).comp fst)).pair snd
    exact ((plan_prim C).to_comp.comp inputs).of_eq fun _ => rfl)

end Plan

theorem trader_prim (comp : Primrec T) (C : ℕ) : Primrec₂ (trader T C) :=
  Plan.run_prim (Primrec.nat_max.comp dyadic_prim comp) C

theorem trader_comp (comp : Computable T) (C : ℕ) : Computable₂ (trader T C) :=
  Plan.run_comp (Primrec.nat_max.to_comp.comp dyadic_prim.to_comp comp) C

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
