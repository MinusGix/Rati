/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderLocal

/-!
# Computing a locally constant simulation

Each round reads the previous synthetic history and its remaining
budget. The entire simulation uses a fold in chronological order.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open scoped Groups.Program

variable {f : Rule} {s t : List ℚ} {q b w H d : ℚ} {N : ℕ}
open Groups.Program (mul_prim)

namespace Simulation

private theorem half_prim : Primrec (fun x : ℚ => x / 2) :=
  (mul_prim.comp (.id) (.const (1/2))).of_eq fun x => by simp only [id_eq]; ring

open Primrec in
private theorem step_prim (comp : Primrec₂ f) : Primrec₂ (step f) := by
  have budget : Primrec (fun x : ℚ × ℚ × List ℚ => x.2.1 / 2) :=
    half_prim.comp (fst.comp snd)
  have tape : Primrec (fun x : ℚ × ℚ × List ℚ => x.2.2) := snd.comp snd
  have price := (round_prim comp).comp (budget.pair (tape.pair fst))
  exact budget.pair (list_cons.comp price tape)

open Computable in
private theorem step_comp (comp : Computable₂ f) : Computable₂ (step f) := by
  have budget : Computable (fun x : ℚ × ℚ × List ℚ => x.2.1 / 2) :=
    half_prim.to_comp.comp (fst.comp snd)
  have tape : Computable (fun x : ℚ × ℚ × List ℚ => x.2.2) := snd.comp snd
  have price := (round_comp comp).comp (budget.pair (tape.pair fst))
  exact budget.pair (list_cons.comp price tape)

open Computable in
/-- Primitive recursion on the size of the suffix already read gives
a computable fold for an arbitrary total computable update. -/
theorem fold_comp {α β : Type*} [Primcodable α] [Primcodable β]
    {F : α → β → β} (comp : Computable₂ F) (x : α) (b : β) :
    Computable (fun s : List α => s.foldr F b) := by
  let next (s : List α) (v : ℕ × β) := F (s.getD (s.length - (v.1 + 1)) x) v.2
  have step : Computable₂ next := by
    have i : Computable (fun z : List α × ℕ × β => z.1.length - (z.2.1 + 1)) :=
      Primrec.nat_sub.to_comp.comp (list_length.comp fst) (succ.comp (fst.comp snd))
    exact (comp.comp ((Primrec.list_getD x).to_comp.comp fst i) (snd.comp snd)).to₂
  have spec (s : List α) (i : ℕ) (le : i ≤ s.length) :
      Nat.rec (motive := fun _ => β) b (fun j y => next s (j,y)) i =
        (s.drop (s.length - i)).foldr F b := by
    induction i with
    | zero => simp
    | succ i ih =>
      change next s (i, _) = _
      rw [ih (by omega)]
      have h : s.length - (i+1) < s.length := by omega
      rw [List.drop_eq_getElem_cons h, List.foldr_cons, show s.length - (i+1) + 1 =
        s.length - i by omega]
      simp [next, List.getD, List.getElem?_eq_getElem h]
  exact (nat_rec list_length (const b) step).of_eq fun s => by
    simpa only [Nat.sub_self, List.drop_zero] using spec s s.length le_rfl

open Primrec in
theorem state_prim (comp : Primrec₂ f) (q : ℚ) : Primrec (state f q) := by
  have ok : Primrec₂ fun _ : List ℚ => fun x : ℚ × ℚ × List ℚ => step f x.1 x.2 :=
    (step_prim comp).comp (fst.comp snd) (snd.comp snd)
  exact list_foldr Primrec.id (const (q, [])) ok

theorem state_comp (comp : Computable₂ f) (q : ℚ) : Computable (state f q) :=
  fold_comp (step_comp comp) 0 (q, [])

end Simulation

open Simulation

open Primrec in
theorem imitate_prim (comp : Primrec₂ f) (q w : ℚ) : Primrec₂ (imitate f q w) := by
  have v : Primrec fun x : List ℚ × ℚ => state f q x.1 := (state_prim comp q).comp fst
  have tape := snd.comp v
  have r := Simulation.half_prim.comp (fst.comp v)
  have price := (round_prim comp).comp (r.pair (tape.pair snd))
  exact (mul_prim.comp (const w) (comp.comp tape price)).to₂

open Computable in
theorem imitate_comp (comp : Computable₂ f) (q w : ℚ) : Computable₂ (imitate f q w) := by
  have v : Computable fun x : List ℚ × ℚ => state f q x.1 := (state_comp comp q).comp fst
  have tape := snd.comp v
  have r := Simulation.half_prim.to_comp.comp (fst.comp v)
  have price := (round_comp comp).comp (r.pair (tape.pair snd))
  exact (mul_prim.to_comp.comp (const w) (comp.comp tape price)).to₂

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
