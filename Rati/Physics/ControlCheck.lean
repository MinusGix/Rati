/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlComponents
import Rati.Physics.EditDynamics
public import Mathlib.Data.Fintype.Powerset

/-!
# Computing autonomous components

Backward reachability detects future opportunities to vary each local
state. Enumerating cuts then recovers the partition or reports an inadequate
description. There is no enumeration of programs, memories or sensor labels.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Plant

open ControlFactors

variable {S O A I : Type} {V : I → Type} (P : Plant S O A)

section Live

variable [Fintype S] [DecidableEq S] [Fintype A] (r : Setoid S) [DecidableRel r.r]

/-- There is a choice to be made in fewer than k preparatory commands. -/
def activeWithin : ℕ → Finset S
  | 0 => ∅
  | k + 1 =>
    let prev := activeWithin k
    Finset.univ.filter fun s =>
      (∃ a b, ¬ r (P.advance s a) (P.advance s b)) ∨ ∃ a, P.advance s a ∈ prev

theorem activeWithin_iff (k : ℕ) (s : S) :
    s ∈ P.activeWithin r k ↔
    ∃ w : List A, w.length < k ∧ ∃ a b,
      ¬ r (P.advance (w.foldl P.advance s) a) (P.advance (w.foldl P.advance s) b) := by
  induction k generalizing s with
  | zero => simp [activeWithin]
  | succ k ih =>
    simp only [activeWithin, Finset.mem_filter, Finset.mem_univ, true_and, ih]
    constructor
    · rintro (now | ⟨a, w, short, diff⟩)
      · exact ⟨[], Nat.succ_pos k, now⟩
      · exact ⟨a :: w, Nat.succ_lt_succ short, diff⟩
    · rintro ⟨_ | ⟨a, w⟩, short, diff⟩
      · exact .inl diff
      · exact .inr ⟨a, w, Nat.lt_of_succ_lt_succ short, diff⟩

theorem active_iff (s : S) : s ∈ P.activeWithin r (Fintype.card S) ↔ P.Live r s := by
  rw [activeWithin_iff]
  constructor
  · rintro ⟨w, _, diff⟩
    exact ⟨w, diff⟩
  · rintro ⟨w, a, b, diff⟩
    obtain ⟨v, short, eq⟩ := (EditFactors.stable_fold P.advance s).short_word w
    change v.foldl P.advance s = w.foldl P.advance s at eq
    exact ⟨v, short, a, b, by rwa [eq]⟩

variable [DecidableEq O]

def checkLocal : Bool :=
  let active := P.activeWithin r (Fintype.card S)
  decide (∀ s t, r s t → (∀ a, r (P.advance s a) (P.advance t a)) ∧
    (s ∈ active → P.sense s = P.sense t))

theorem checkLocal_iff : P.checkLocal r = true ↔ P.Autonomous r := by
  simp only [checkLocal, decide_eq_true_eq, active_iff, autonomous_iff]
  exact ⟨fun h => ⟨fun s t e => (h s t e).1, fun s t e => (h s t e).2⟩,
    fun ⟨step, see⟩ s t e => ⟨step s t e, see s t e⟩⟩

end Live

variable (view : (i : I) → S → V i) [Fintype S] [DecidableEq S]
  [DecidableEq O] [Fintype A] [Fintype I] [DecidableEq I] [∀ i, DecidableEq (V i)]

@[instance_reducible] def sameDec (B : Set I) [DecidablePred (· ∈ B)] :
    DecidableRel (sameOn view B).r :=
  fun s t => inferInstanceAs (Decidable (∀ i, i ∈ B → view i s = view i t))

attribute [local instance] sameDec

def statesOK (U : Finset I) : Bool :=
  decide (∀ s t, ∃ z, sameOn view ↑U s z ∧ sameOn view (↑U)ᶜ t z)

omit [DecidableEq S] in
private theorem statesOK_iff (U : Finset I) : statesOK view U = true ↔ Cut (states view) ↑U := by
  rw [statesOK, decide_eq_true_eq]
  refine ⟨?_, combine_states view⟩
  rintro h _ ⟨s, rfl⟩ _ ⟨t, rfl⟩
  obtain ⟨z, left, right⟩ := h s t
  refine ⟨z, ?_⟩
  funext i
  by_cases hi : i ∈ (↑U : Set I)
  · rw [splice_inside hi]
    exact (left i hi).symm
  · rw [splice_outside hi]
    exact (right i hi).symm

def mixOK (U : Finset I) : Bool :=
  decide (∀ a b, ∃ c, ∀ s,
    sameOn view ↑U (P.advance s c) (P.advance s a) ∧
    sameOn view (↑U)ᶜ (P.advance s c) (P.advance s b))

omit [DecidableEq S] [DecidableEq O] in
private theorem mixOK_iff (U : Finset I) :
    P.mixOK view U = true ↔ P.UniformMix view ↑U := by
  rw [mixOK, decide_eq_true_eq]
  rfl

def checkCut (U : Finset I) : Bool :=
  statesOK view U && P.mixOK view U && P.checkLocal (sameOn view ↑U) &&
    P.checkLocal (sameOn view (↑U)ᶜ)

theorem checkCut_iff (U : Finset I) : P.checkCut view U = true ↔ P.Parallel view ↑U := by
  simp only [checkCut, Bool.and_eq_true, statesOK_iff, mixOK_iff, checkLocal_iff,
    parallel_iff_uniform, and_assoc]

/-- All parallel cuts as subsets of the named coordinates. -/
def cuts : Finset (Finset I) :=
  Finset.univ.filter fun U => P.checkCut view U = true

theorem mem_cuts (U : Finset I) : U ∈ P.cuts view ↔ P.Parallel view ↑U := by
  simp [cuts, checkCut_iff]

/-- The intersection of all permitted sides containing this index. -/
def part (sides : Finset (Finset I)) (i : I) :=
  Finset.univ.filter fun j => ∀ U ∈ sides, i ∈ U → j ∈ U

theorem mem_part (whole : P.Autonomous (sameOn view Set.univ)) (i j : I) :
    j ∈ part (P.cuts view) i ↔ P.components view i j := by
  simp only [part, Finset.mem_filter, Finset.mem_univ, true_and, mem_cuts]
  constructor
  · intro h
    let B := {k | P.components view i k}
    have eq := B.toFinite.coe_toFinset
    have cut : P.Parallel view (↑B.toFinite.toFinset) := eq.symm ▸ parallel_component whole i
    have hi : i ∈ B.toFinite.toFinset := B.toFinite.mem_toFinset.mpr ((P.components view).refl i)
    exact B.toFinite.mem_toFinset.mp (h _ cut hi)
  · exact fun path U ok hi => (parallel_iff_components whole _).mp ok i hi j path

/-- The finest partition. Return none if keeping *all* the named coordinates
still fails to give an autonomous state description. -/
def partition? : Option (Finset (Finset I)) :=
  let sides := P.cuts view
  if Finset.univ ∈ sides then some (Finset.univ.image (part sides)) else none

theorem partition_none : P.partition? view = none ↔ ¬ P.Autonomous (sameOn view Set.univ) := by
  have top : Finset.univ ∈ P.cuts view ↔ P.Autonomous (sameOn view Set.univ) := by
    rw [mem_cuts, Finset.coe_univ]
    exact ⟨fun h => h.left, fun h => (parallel_iff_components h _).mpr fun _ _ _ _ => trivial⟩
  simp [partition?, top]

theorem partition_spec {parts : Finset (Finset I)} (h : P.partition? view = some parts)
    (U : Finset I) : U ∈ parts ↔ ∃ i, ∀ j, j ∈ U ↔ P.components view i j := by
  have whole : P.Autonomous (sameOn view Set.univ) := by
    by_contra bad
    rw [P.partition_none view |>.mpr bad] at h
    contradiction
  simp only [partition?] at h
  split at h
  · cases Option.some.inj h
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.ext_iff,
      P.mem_part view whole, iff_comm]
  · contradiction

end Rati.Physics.Embedded.Plant
