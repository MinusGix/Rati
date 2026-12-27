/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskRegion

/-!
# The four possible replies to a binary first mark
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Local

variable {U : Type}

/-- The first local flag, then the bit on a chosen set of branches.
The two switches control the reply after a miss and a hit respectively. -/
def record (u : Bool × U → Bool) (a b : Bool) (w : World U Unit) :=
  (u w.1, (if u w.1 then b else a) && w.2.1)

theorem record_reply (u : Bool × U → Bool) (a b : Bool) : Transcript.Reply (record u a b) :=
  ⟨Bool,Bool,inferInstance,inferInstance,u,fun k j => (if k then b else a) && j.1,
    fun _ _ => Iff.rfl⟩

theorem stop_eq (u : Bool × U → Bool) (w z : World U Unit) :
    record u false false w = record u false false z ↔ u w.1 = u z.1 := by
  simp [record]

theorem miss_eq (u : Bool × U → Bool) : record u true false = flags u Prod.fst := by
  funext w
  cases e : u w.1 <;> simp [record,flags,Local.reply,e]

theorem hit_eq (u : Bool × U → Bool) (w z : World U Unit) :
    record u false true w = record u false true z ↔
    flags (fun i => !u i) Prod.fst w = flags (fun i => !u i) Prod.fst z := by
  cases e : u w.1 <;> cases k : u z.1 <;> simp [record,flags,Local.reply,e,k]

theorem both_eq (u : Bool × U → Bool) : record u true true = Parallel.send u Prod.fst := by
  funext w
  simp [record,Parallel.send]

/-- If the first partition is one mark, the binary second reader
can either reveal its bit or stay silent after each outcome. -/
theorem branches {A B : Type} (f : Bool × U → A) (g : A → Bool × Unit → B)
    (u : Bool × U → Bool) (h : ∀ i j, f i = f j ↔ u i = u j) :
    ∃ a b, ∀ w z, Dialogue.talk f g w = Dialogue.talk f g z ↔
      record u a b w = record u a b z := by
  classical
  let fire := fun t => decide (∃ i, u i = t ∧ g (f i) (false,()) ≠ g (f i) (true,()))
  have fires (i) : fire (u i) = true ↔ g (f i) (false,()) ≠ g (f i) (true,()) := by
    unfold fire
    rw [decide_eq_true_eq]
    constructor
    · rintro ⟨k,p,e⟩
      rwa [(h _ _).mpr p] at e
    exact fun e => ⟨i,rfl,e⟩
  have rt (i) (j k : Bool × Unit) :
      g (f i) j = g (f i) k ↔ (fire (u i) && j.1) = (fire (u i) && k.1) := by
    rcases j with ⟨j,⟨⟩⟩
    rcases k with ⟨k,⟨⟩⟩
    have q := fires i
    cases e : fire (u i) <;> rw [e] at q <;> simp only [Bool.false_eq_true,
      false_iff,not_not,true_iff] at q <;> cases j <;> cases k <;> simp [q,Ne.symm]
  have z (t : Bool) : (if t then fire true else fire false) = fire t := by cases t <;> rfl
  refine ⟨fire false,fire true,fun w v => ?_⟩
  by_cases p : u w.1 = u v.1
  · have e := (h _ _).mpr p
    simp only [Dialogue.talk,record,z,Prod.mk.injEq,← p,← e,true_and]
    exact rt _ _ _
  simp [Dialogue.talk,record,h,p]

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
