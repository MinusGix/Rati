/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupWait
import Rati.LogicalInduction.UniversalGroupSearch
import Rati.LogicalInduction.UniversalGroupInspect

/-!
# A decidable test for an effective waiting time

Try a date, a bound on the input coordinates inspected, and a simulation
timeout. Check every sublist, with one extra output request at claim zero
even for the empty list. This supplies a dependence bound on the whole
output at every earlier date, regardless of the requested coordinates.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program

open Finset
open Nat.Partrec (Code)
open Encodable (encode)
open Primrec

variable {a : Trial} {ask publish : Code} {ys xs : List ℕ}
  {j n i t : ℕ} {F : Finset ℕ} {S : Set (Finset ℕ)}

private theorem finite_function {n : ℕ} {p : ℕ → ℚ} (off : ∀ j ≥ n, p j = 0) :
    Primrec p := by
  induction n generalizing p with
  | zero => exact (const 0).of_eq fun j => (off j (Nat.zero_le _)).symm
  | succ n ih =>
    let q (j : ℕ) := if j = n then 0 else p j
    have done : ∀ j ≥ n, q j = 0 := by
      intro j hj
      rcases hj.eq_or_lt with eq | lt
      · simp [q, eq]
      simp [q, off j lt]
    apply (Primrec.ite (Primrec.eq.comp .id (const n)) (const (p n)) (ih done)).of_eq
    intro j
    by_cases h : j = n <;> simp [q, h]

theorem seed_prim (a : Trial) : Primrec (Coding.price ℚ a.seed) := by
  let n := (range a.steps).sup fun u => (a.seed u).val.sup Nat.succ
  apply finite_function (n := n)
  intro j hj
  apply sum_eq_zero
  intro u _
  have off : j ∉ (a.seed u).val := by
    by_cases early : u < a.steps
    · intro mem
      have inside : j < (a.seed u).val.sup Nat.succ := le_sup (f := Nat.succ) mem
      exact inside.not_ge ((le_sup (f := fun t => (a.seed t).val.sup Nat.succ)
        (mem_range.mpr early)).trans hj)
    simp [Trial.seed, early]
  simp [Coding.bump, off]

def input (a : Trial) (ys : List ℕ) : ℕ → ℚ :=
  Coding.price ℚ a.seed + Coding.bump ℚ a.steps ys.toFinset

private theorem member_prim : PrimrecRel fun (ys : List ℕ) (j : ℕ) => j ∈ ys :=
  (Primrec.eq (α := ℕ)).exists_mem_list.of_eq fun _ _ => by simp

theorem input_prim (a : Trial) : Primrec₂ (input a) := by
  have present : PrimrecPred fun u : List ℕ × ℕ => a.steps ≤ u.2 ∧ u.2 ∈ u.1.toFinset :=
    (nat_le.comp (const a.steps) snd).and
      ((member_prim.comp fst snd).of_eq fun _ => by simp)
  exact add_prim.comp ((seed_prim a).comp snd)
    (Primrec.ite present (const (Coding.mass ℚ a.steps)) (const 0))

def Accept (a : Trial) (j n : ℕ) (p : ℚ) (r : Option (ℕ × ℚ)) : Prop :=
  r.isSome = true ∧ (r.getD (0, 0)).1 ≤ n ∧
    (j < a.steps ∨ |(r.getD (0, 0)).2 - p| ≤ Coding.mass ℚ a.steps / 4)

theorem accept_some {m : ℕ} {p x : ℚ} :
    Accept a j n p (some (m, x)) ↔
    m ≤ n ∧ (a.steps ≤ j → |x - p| ≤ Coding.mass ℚ a.steps / 4) := by
  simp [Accept, imp_iff_not_or]

theorem accept_prim {α : Type*} [Primcodable α] (a : Trial)
    {j n : α → ℕ} {p : α → ℚ} {r : α → Option (ℕ × ℚ)}
    (hj : Primrec j) (hn : Primrec n) (hp : Primrec p) (hr : Primrec r) :
    PrimrecPred fun u => Accept a (j u) (n u) (p u) (r u) := by
  have result := option_getD.comp hr (const (0, 0))
  have delta := sub_prim.comp (snd.comp result) hp
  have near : PrimrecPred fun u =>
      |((r u).getD (0, 0)).2 - p u| ≤ Coding.mass ℚ a.steps / 4 := by
    let e := Coding.mass ℚ a.steps / 4
    exact ((le_prim.comp (const (-e)) delta).and (le_prim.comp delta (const e))).of_eq
      fun _ => abs_le.symm
  exact (Primrec.eq.comp (option_isSome.comp hr) (const true)).and
    ((nat_le.comp (fst.comp result) hn).and ((nat_lt.comp hj (const a.steps)).or near))

def AttemptOK (a : Trial) (ask publish : Code) (xs : List ℕ) (d : Attempt) : Prop :=
  a.start ≤ d.1 ∧ (∀ j ∈ xs, j < d.1) ∧ d.1 < d.2.1 ∧ a.steps ≤ d.2.1 ∧
  ∀ ys ∈ subsets xs, ∀ j ∈ 0 :: xs,
    Accept a j d.2.1 (input a ys j)
      (Inspection.check ask publish (input a ys) d.1 j d.2.2)

theorem attemptOK_prim (a : Trial) (ask publish : Code) : PrimrecRel (AttemptOK a ask publish) := by
  have inner : PrimrecRel fun (j : ℕ) (z : List ℕ × List ℕ × Attempt) =>
      Accept a j z.2.2.2.1 (input a z.1 j)
        (Inspection.check ask publish (input a z.1) z.2.2.1 j z.2.2.2.2) := by
    have d : Primrec fun u : ℕ × List ℕ × List ℕ × Attempt => u.2.2.2 :=
      snd.comp (snd.comp snd)
    exact accept_prim a fst (fst.comp (snd.comp d))
      ((input_prim a).comp (fst.comp snd) fst)
      (Inspection.check_prim (const ask) (const publish) (input_prim a)
        (fst.comp snd) (fst.comp d) fst (snd.comp (snd.comp d)))
  have all : PrimrecRel fun (ys : List ℕ) (z : List ℕ × Attempt) =>
      ∀ j ∈ 0 :: z.1, Accept a j z.2.2.1 (input a ys j)
        (Inspection.check ask publish (input a ys) z.2.1 j z.2.2.2) :=
    inner.forall_mem_list.comp (list_cons.comp (const 0) (fst.comp snd)) .id
  have date : Primrec fun u : List ℕ × Attempt => u.2.1 := fst.comp snd
  have index : Primrec fun u : List ℕ × Attempt => u.2.2.1 := fst.comp (snd.comp snd)
  exact (nat_le.comp (const a.start) date).and
    ((nat_lt.forall_mem_list.comp fst date).and ((nat_lt.comp date index).and
      ((nat_le.comp (const a.steps) index).and
        (all.forall_mem_list.comp (subsets_prim.comp fst) .id))))

end Rati.LogicalInduction.Universal.Groups.Program
