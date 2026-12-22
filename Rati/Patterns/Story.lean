/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Constructions
public import Mathlib.Data.Set.Finite.Basic

/-!
# Assumed from outside, or installed inside

"The predictor is always right" can mean two things. From outside, it throws away every history in
which the predictor is wrong. From inside, it describes a device that makes announcements, and the
device may fail. This file separates the two and shows where they part.
-/

@[expose] public section

namespace Rati.Patterns

/-! ## Announcements -/

variable {A V : Type*}

/-- Install an announcer. It says something, the rule hears it through `hear`, and acts.
There is always exactly one history: what was said and what was done. -/
def installed (hear : A → V) (say : (V → A) → A) (rule : V → A) : A × A :=
  (say rule, rule (hear (say rule)))

/-- Assume from outside that the announcement is right. These are the announcements that survive. -/
def assumed (hear : A → V) (rule : V → A) : Set A := {a | rule (hear a) = a}

/-- An installed announcer is right about a rule exactly when it picks a surviving announcement. -/
theorem installed_right_iff (hear : A → V) (say : (V → A) → A) (rule : V → A) :
    (installed hear say rule).2 = (installed hear say rule).1 ↔ say rule ∈ assumed hear rule :=
  Iff.rfl

/-- **Some announcer is right about every rule exactly when the rule hears nothing about what was
announced.** The announcer may know the whole rule and be as clever as it likes. -/
theorem always_right_iff [Nonempty A] (hear : A → V) :
    (∃ say : (V → A) → A, ∀ rule, rule (hear (say rule)) = say rule) ↔
      ∀ a b, hear a = hear b := by
  classical
  constructor
  · rintro ⟨say, right⟩
    by_contra leak
    push Not at leak
    obtain ⟨a, b, ne⟩ := leak
    -- on hearing `v`, do something whose announcement would not have sounded like `v`
    let rule : V → A := fun v => if hear a = v then b else a
    have := right rule
    simp only [rule] at this
    split_ifs at this with h
    · exact ne (h.trans (congrArg hear this.symm))
    · exact h (congrArg hear this)
  · intro deaf
    exact ⟨fun rule => rule (hear (Classical.arbitrary A)), fun rule =>
      congrArg rule (deaf _ _)⟩

/-- So once anything leaks, assuming the announcement right leaves no history at all for some
rule. The assumption is then a restriction on which rules we may ask about. -/
theorem assumed_empty_iff [Nonempty A] (hear : A → V) :
    (∃ rule, assumed hear rule = ∅) ↔ ∃ a b, hear a ≠ hear b := by
  rw [← not_iff_not]
  push Not
  rw [← always_right_iff hear]
  constructor
  · intro h
    choose say right using fun rule => h rule
    exact ⟨say, right⟩
  · rintro ⟨say, right⟩ rule
    exact ⟨say rule, right rule⟩

/-! ## Contradictions show up somewhere in particular -/

variable {I C J : Type*} [Finite C]

/-- A demand that only looks at finitely many places and times. -/
def Bounded (K : Set (I → C)) : Prop :=
  ∃ F : Set I, F.Finite ∧ ∀ x y, (∀ i ∈ F, x i = y i) → (x ∈ K ↔ y ∈ K)

/-- If each demand is bounded, all of them can be met together exactly when every finite set of
them can. A world that contradicts itself does so within finitely many demands. A thing whose
whole life meets only a consistent part of them never sees the contradiction. -/
theorem coherent_iff (K : J → Set (I → C)) (bounded : ∀ j, Bounded (K j)) :
    (∃ x, ∀ j, x ∈ K j) ↔ ∀ s : Finset J, ∃ x, ∀ j ∈ s, x ∈ K j := by
  classical
  refine ⟨fun ⟨x, h⟩ s => ⟨x, fun j _ => h j⟩, fun h => ?_⟩
  let _ : TopologicalSpace C := ⊥
  have : DiscreteTopology C := ⟨rfl⟩
  have closed (j) : IsClosed (K j) := by
    obtain ⟨F, fin, dep⟩ := bounded j
    rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    refine ⟨F.pi fun i => {x i}, fun y hy inK => hx ?_, isOpen_set_pi fin fun i _ =>
      isOpen_discrete _, fun i _ => rfl⟩
    exact (dep y x fun i hi => hy i hi).mp inK
  have := CompactSpace.iInter_nonempty closed fun s => by
    obtain ⟨x, hx⟩ := h s
    exact ⟨x, Set.mem_iInter₂.mpr hx⟩
  obtain ⟨x, hx⟩ := this
  exact ⟨x, Set.mem_iInter.mp hx⟩

end Rati.Patterns
