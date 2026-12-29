/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderHorizon

/-!
# Computing a finite-horizon strategy

A bounded recursion through past quotes computes the capital and
records whether either branch has reached the target. Stopping at
this first hit preserves primitive recursiveness.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {f : Rule} {s t : List ℚ} {q b w H d : ℚ} {N : ℕ}
open Groups.Program (mkRat_prim le_prim add_prim sub_prim mul_prim)

open Primrec in
theorem capital_prim (comp : Primrec₂ f) (b : ℚ) : Primrec (capital b f) := by
  let advance (_ : List ℚ) (v : ℚ × List ℚ × ℚ) := v.2.2 + f v.2.1 v.1 * v.1
  have step : Primrec₂ advance := by
    have price : Primrec fun x : List ℚ × ℚ × List ℚ × ℚ => x.2.1 := fst.comp snd
    have cash : Primrec fun x : List ℚ × ℚ × List ℚ × ℚ => x.2.2.2 := snd.comp (snd.comp snd)
    have trade := comp.comp (fst.comp (snd.comp snd)) price
    exact (add_prim.comp cash (mul_prim.comp trade price)).to₂
  refine (list_rec Primrec.id (const b) step).of_eq ?_
  intro s
  simp only [id_eq, advance]
  induction s with
  | nil => rfl
  | cons d s ih => simp only [capital, ih]

open Primrec in
theorem branch_prim (comp : Primrec₂ f) (b : ℚ) : Primrec₂ (branch b f) :=
  (sub_prim.comp ((capital_prim comp b).comp (list_cons.comp snd fst))
    (comp.comp fst snd)).to₂

namespace Horizon

open Primrec in
private theorem less (H : ℚ) : Primrec (fun x : ℚ => decide (x < H)) := by
  refine (PrimrecPred.decide (le_prim.comp (const H) Primrec.id).not).of_eq ?_
  intro x
  simp

open Primrec in
theorem unfinished_prim (comp : Primrec₂ f) (b H : ℚ) : Primrec (unfinished b H f) := by
  let advance (_ : List ℚ) (v : ℚ × List ℚ × Bool) :=
    v.2.2 && decide (capital b f (v.1 :: v.2.1) < H) && decide (branch b f v.2.1 v.1 < H)
  have step : Primrec₂ advance := by
    have price : Primrec fun x : List ℚ × ℚ × List ℚ × Bool => x.2.1 := fst.comp snd
    have tape : Primrec fun x : List ℚ × ℚ × List ℚ × Bool => x.2.2.1 := fst.comp (snd.comp snd)
    have cash := (capital_prim comp b).comp (list_cons.comp price tape)
    have win := (branch_prim comp b).comp tape price
    exact (Primrec.and.comp (Primrec.and.comp (snd.comp (snd.comp snd)) ((less H).comp cash))
      ((less H).comp win)).to₂
  refine (list_rec Primrec.id (const (decide (b < H))) step).of_eq ?_
  intro s
  simp only [id_eq, advance]
  induction s with
  | nil => rfl
  | cons d s ih => simp only [unfinished, ih]

open Primrec in
theorem stop_prim (comp : Primrec₂ f) (b H : ℚ) : Primrec₂ (stop b H f) := by
  have test := (unfinished_prim comp b H).comp (Primrec.fst (β := ℚ))
  exact (Primrec.ite (Primrec.eq.comp test (const true)) (comp.comp fst snd) (const 0)).to₂

open Primrec in
private theorem inverse : Primrec (fun n : ℕ => 1 / (n : ℚ)) := by
  refine (mkRat_prim.comp (const 1) Primrec.id).of_eq ?_
  intro n
  simp [Rat.mkRat_eq_divInt, Rat.divInt_eq_div]

open Primrec in
theorem plan_prim (T : ℕ) (K : ℚ) : Primrec₂ (plan T K) := by
  have len : Primrec fun x : List ℚ × ℚ => x.1.length := list_length.comp fst
  have t := nat_sub.comp (const T) len
  have sell := le_prim.comp snd (inverse.comp (succ.comp t))
  have buy := mul_prim.comp (const K) (inverse.comp t)
  refine (Primrec.ite (nat_lt.comp len (const T))
    (Primrec.ite sell (const (-K)) buy) (const 0)).to₂.of_eq ?_
  intro s d
  simp [plan, stake, div_eq_mul_inv]

theorem rule_prim (b : ℚ) (T : ℕ) : Primrec₂ (rule b T) :=
  stop_prim (plan_prim T _) _ _

end Horizon

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
