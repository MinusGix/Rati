/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlLabelling
public import Rati.Physics.ControlFactors
import Mathlib.SetTheory.Cardinal.SchroederBernstein

/-!
# How much control can survive complete ignorance of register alignment?

Without any finiteness assumption, two uniformly attainable responses
that survive every layout can differ in at most one context. In fact
the same exceptional context suffices for the entire common menu.
Conversely the choice of layout has no effect on the menu exactly
when the original response varies with the register at at most one
context.
-/

@[expose] public section

namespace Rati.Physics.Labelling

variable {M I : Type} {V : I → Type} {run : M → (i : I) → V i}
  {i j : I} {f g : (i : I) → V i}

/-- Exchange all elements of the first set with distinct elements
of the second, fixing every point outside the two. -/
private theorem exchange (A B : Set M) (apart : ∀ m ∈ A, m ∉ B) (e : A ↪ B) :
    ∃ p : Equiv.Perm M, (∀ m ∈ A, p m ∈ B) ∧ (∀ m, m ∉ A → m ∉ B → p m = m) := by
  classical
  let move (m : M) := if h : m ∈ A then (e ⟨m, h⟩).val else
    if t : ∃ u, (e u).val = m then t.choose.val else m
  have inside (a : A) : move a.val = (e a).val := by simp [move, a.property]
  have back (a : A) : move (e a).val = a.val := by
    have no : (e a).val ∉ A := fun yes => apart _ yes (e a).property
    have some : ∃ u, (e u).val = (e a).val := ⟨a, rfl⟩
    have eq := e.injective (Subtype.ext some.choose_spec)
    simp only [move, dite_eq_right no, dite_eq_left some, eq]
  have invol : Function.Involutive move := by
    intro m
    by_cases mem : m ∈ A
    · rw [show move m = _ from inside ⟨m, mem⟩, back]
    by_cases hit : ∃ u, (e u).val = m
    · obtain ⟨a, rfl⟩ := hit
      rw [back, inside]
    · have stay : move m = m := by simp only [move, dite_eq_right mem, dite_eq_right hit]
      rw [stay, stay]
  refine ⟨invol.toPerm move, fun m h => ?_, fun m ha hb => ?_⟩
  · change move m ∈ B
    rw [show move m = _ from inside ⟨m, h⟩]
    exact (e _).property
  · have no : ¬∃ u, (e u).val = m := by
      rintro ⟨a, rfl⟩
      exact hb (e a).property
    change move m = m
    simp only [move, dite_eq_right ha, dite_eq_right no]

private def both (run : M → (i : I) → V i) (i j : I) (f : (i : I) → V i) : Set M :=
  {m | run m i = f i ∧ run m j = f j}

private theorem avoid (h : f ∈ forced run) (ne : i ≠ j)
    (l : f i ≠ g i) (r : f j ≠ g j) (e : both run i j f ↪ both run i j g) : False := by
  classical
  obtain ⟨p, into, stays⟩ :=
    exchange (both run i j f) (both run i j g) (fun _ a b => l (a.1.symm.trans b.1)) e
  let layout : Layout I M := fun k => if k = i then p else Equiv.refl _
  obtain ⟨m, hit⟩ := h layout
  have a : run (p m) i = f i := by simpa [layout] using hit i
  have b : run m j = f j := by simpa [layout, ne.symm] using hit j
  have outside : m ∉ both run i j g := fun yes => r (b.symm.trans yes.2)
  by_cases yes : m ∈ both run i j f
  · exact l (a.symm.trans (into m yes).1)
  · rw [stays m yes outside] at a
    exact yes ⟨a, b⟩

/-- Compare the sets that realize both requested coordinates. Swapping
the smaller into the larger in just one column destroys its response. -/
theorem only_one (h : f ∈ forced run) (k : g ∈ forced run)
    (l : f i ≠ g i) (r : f j ≠ g j) : i = j := by
  by_contra ne
  rcases Function.Embedding.total (both run i j f) (both run i j g) with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact avoid h ne l r e
  · exact avoid k ne l.symm r.symm e

/-- All but at most one column are constant throughout the relation. -/
def OneSite (R : Set ((i : I) → V i)) : Prop :=
  ∀ i j, (∃ f ∈ R, ∃ g ∈ R, f i ≠ g i) → (∃ f ∈ R, ∃ g ∈ R, f j ≠ g j) → i = j

theorem oneSite (run : M → (i : I) → V i) : OneSite (forced run) := by
  rintro i j ⟨x, hx, y, hy, l⟩ ⟨z, hz, w, hw, r⟩
  by_contra ne
  have fixed (u) (hu : u ∈ forced run) : x j = u j := by
    by_contra diff
    have same : x i = u i := by_contra fun a => ne (only_one hx hu a diff)
    have eq : x j = y j := by_contra fun a => ne (only_one hx hy l a)
    exact ne (only_one hy hu (by rwa [← same, ne_comm]) (by rwa [← eq]))
  exact r ((fixed z hz).symm.trans (fixed w hw))

theorem OneSite.cut {R : Set ((i : I) → V i)} (one : OneSite R) (B : Set I) :
    ControlFactors.Cut R B := by
  intro x hx y hy
  by_cases some : ∃ i ∈ B, x i ≠ y i
  · obtain ⟨i, inside, diff⟩ := some
    suffices ControlFactors.splice B x y = x by rwa [this]
    funext j
    by_cases hj : j ∈ B
    · exact ControlFactors.splice_inside hj
    · rw [ControlFactors.splice_outside hj]
      exact by_contra fun ne =>
        hj ((one i j ⟨x, hx, y, hy, diff⟩ ⟨y, hy, x, hx, ne⟩) ▸ inside)
  · push Not at some
    suffices ControlFactors.splice B x y = y by rwa [this]
    funext j
    by_cases hj : j ∈ B
    · exact (ControlFactors.splice_inside hj).trans (some j hj)
    · exact ControlFactors.splice_outside hj

variable (run)

def Varies (i : I) := ∃ a b, run a i ≠ run b i

/-- Alignment is irrelevant to arbitrary initialization precisely in
the degenerate case in which a single context sees all the variation. -/
theorem identifiable_iff :
    possible run = forced run ↔ ∀ i j, Varies run i → Varies run j → i = j := by
  constructor
  · intro eq
    have one := oneSite run
    rw [← eq] at one
    have always (m : M) : run m ∈ possible run := ⟨fun _ => Equiv.refl _, m, fun _ => rfl⟩
    rintro i j ⟨a, b, l⟩ ⟨u, v, r⟩
    exact one i j ⟨_, always a, _, always b, l⟩ ⟨_, always u, _, always v, r⟩
  · intro unique
    apply Set.ext
    intro x
    refine ⟨?_, fun h => ⟨_, h (fun _ => Equiv.refl _)⟩⟩
    rintro ⟨c, m, good⟩ d
    by_cases varies : ∃ i, Varies run i
    · obtain ⟨i, hi⟩ := varies
      refine ⟨(d i).symm (c i m), fun j => ?_⟩
      by_cases same : i = j
      · subst j; rw [Equiv.apply_symm_apply]; exact good i
      · rw [← good j]
        exact by_contra fun diff => same (unique _ _ hi ⟨_, _, diff⟩)
    · refine ⟨m, fun j => ?_⟩
      rw [← good j]
      exact by_contra fun diff => varies ⟨j, _, _, diff⟩

end Rati.Physics.Labelling
