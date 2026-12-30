/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ContextLearning
public import Mathlib.Algebra.Group.Basic
public import Mathlib.Data.Finset.Empty

/-!
# What an empty support tells us

Membership answers are local. To identify the zero object we need only
the fibre of its coefficient profile. Which future queries may follow
determines whether that information is still sufficient.
-/

@[expose] public section

namespace Rati.Bridge.SupportConcept

open Rati.Condensation.ContextLearning (future)

variable {I X M : Type}

/-- The zero predicate at each coordinate may live over a different value type. -/
theorem empty_iff {s : Finset I} {P : Prop} {Z : I → Prop}
    (mem : ∀ i, i ∈ s ↔ ¬ Z i) :
    (s = ∅ ↔ P) ↔ (P ↔ ∀ i, Z i) := by
  have eq : s = ∅ ↔ ∀ i, Z i := by
    simp only [Finset.eq_empty_iff_forall_notMem, mem, not_not]
  exact ⟨fun l => l.symm.trans eq, fun r => eq.trans r.symm⟩

/-- A record answers a single equality query exactly when it separates
the reference point from every other point. -/
theorem detects_iff (store : X → M) (base : X) :
    Function.FactorsThrough (fun x => x = base) store ↔
      ∀ x, store x = store base → x = base := by
  constructor
  · intro h x eq
    exact (iff_of_eq (h eq)).mpr rfl
  · intro h x y eq
    exact propext ⟨by rintro rfl; exact h y eq.symm, by rintro rfl; exact h x eq⟩

/-- Full extensionality is unnecessary. Only the all-zero profile needs
to be unique. The usual zero object must itself have this profile. -/
theorem support_iff {s : X → Finset I} {Z : X → I → Prop} {base : X}
    (mem : ∀ x i, i ∈ s x ↔ ¬ Z x i) (hz : ∀ i, Z base i) :
    (∀ x, s x = ∅ ↔ x = base) ↔ Function.FactorsThrough (fun x => x = base) Z := by
  rw [detects_iff]
  constructor
  · intro h x eq
    exact ((empty_iff (mem x)).mp (h x)).mpr (eq.symm ▸ hz)
  · intro h x
    apply (empty_iff (mem x)).mpr
    exact ⟨by rintro rfl; exact hz,
      fun hx => h x (funext fun i => propext (iff_of_true (hx i) (hz i)))⟩

/-- For sums where both inputs to a zero sum vanish, no later additions
can make a discarded distinction relevant to a zero query. -/
theorem no_cancellation [Add X] [Zero X] (store : X → M)
    (law : ∀ x y : X, x + y = 0 ↔ x = 0 ∧ y = 0) :
    Function.FactorsThrough (future (· + ·) (fun x : X => x = 0)) store ↔
      Function.FactorsThrough (fun x : X => x = 0) store := by
  constructor
  · exact fun h _ _ eq => congrFun (h eq) []
  · intro h x y eq
    have same := h eq
    funext ctx
    clear eq
    induction ctx generalizing x y with
    | nil => exact same
    | cons a ctx ih =>
      apply ih
      exact propext ((law x a).trans ((and_congr_left' (iff_of_eq same)).trans (law y a).symm))

/-- In an additive group a single translation can distinguish every
pair. Hence answering all future zero queries requires a lossless record. -/
theorem cancellation [AddGroup X] (store : X → M) :
    Function.FactorsThrough (future (· + ·) (fun x : X => x = 0)) store ↔
      Function.Injective store := by
  constructor
  · intro h x y eq
    have translated : x + -y = 0 ↔ y + -y = 0 := iff_of_eq (congrFun (h eq) [-y])
    exact add_right_cancel ((translated.mpr (add_neg_cancel y)).trans (add_neg_cancel y).symm)
  · intro h x y eq
    rw [h eq]

end Rati.Bridge.SupportConcept
