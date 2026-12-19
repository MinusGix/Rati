/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlRegister

/-!
# Detecting a common register by word experiments

When every state of a context can be reached from every other by edits,
the alignment problem reduces to matching a single starting state. Its
complete signature consists of the pairs of edit words with equal result.
The test is bounded for finite systems.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} (E : EditAction X A) {s t : E.Context}

def play (x : E.Fiber s) (w : List A) := w.foldl E.localMove x

/-- Every starting point generates the entire context by directed edits. -/
def Mobile : Prop := ∀ (s : E.Context) (x : E.Fiber s), Function.Surjective (E.play x)

/-- Only compare equality of outcomes within a single fiber. -/
def Matches (x : E.Fiber s) (y : E.Fiber t) : Prop :=
  ∀ u v, E.play x u = E.play x v ↔ E.play y u = E.play y v

/-- The finite test can be run with the whole state bound even without
first counting the size of each fiber. -/
theorem matches_iff_bounded [Fintype X] (x : E.Fiber s) (y : E.Fiber t) :
    E.Matches x y ↔ ∀ u v : List A, u.length ≤ Fintype.card X → v.length ≤ Fintype.card X →
      (E.play x u = E.play x v ↔ E.play y u = E.play y v) := by
  have stable {r : E.Context} (z : E.Fiber r) :
      EditFactors.Stable (fun u => (E.play z u).val) := by
    intro u v eq q
    exact congrArg Subtype.val
      (EditFactors.stable_fold E.localMove z u v (Subtype.ext eq) q)
  have eq {r : E.Context} (a b : E.Fiber r) : a.val = b.val ↔ a = b := Subtype.val_inj
  simpa only [eq, Matches] using EditFactors.kernel_iff_bounded (stable x) (stable y)

variable {E}

theorem Alignment.play_map (f : E.Alignment s t) (x : E.Fiber s) (u : List A) :
    f.map (E.play x u) = E.play (f.map x) u := by
  induction u generalizing x with
  | nil => rfl
  | cons a u ih =>
    change f.map (E.play (E.localMove x a) u) = _
    rw [ih, f.commutes]
    rfl

theorem Alignment.matches (f : E.Alignment s t) (x : E.Fiber s) : E.Matches x (f.map x) := by
  intro u v
  rw [← f.play_map, ← f.play_map, f.map.injective.eq_iff]

/-- A correspondence on two generating states with identical word
equalities extends to an intertwining bijection. -/
theorem Matches.extend {x : E.Fiber s} {y : E.Fiber t} (same : E.Matches x y)
    (gx : Function.Surjective (E.play x)) (gy : Function.Surjective (E.play y)) :
    ∃! f : E.Alignment s t, f.map x = y := by
  choose word hit using fun a => gx a
  let r (a : E.Fiber s) := E.play y (word a)
  have good (w) : r (E.play x w) = E.play y w :=
    (same _ _).mp (hit _)
  have inj : Function.Injective r := by
    intro a b eq
    exact (hit a).symm.trans (((same _ _).mpr eq).trans (hit b))
  have onto : Function.Surjective r := by
    intro z
    obtain ⟨w, rfl⟩ := gy z
    exact ⟨_, good w⟩
  have step (z) (a : A) : r (E.localMove z a) = E.localMove (r z) a := by
    obtain ⟨w, rfl⟩ := gx z
    rw [good]
    simpa only [play, List.foldl_append, List.foldl_cons, List.foldl_nil] using good (w ++ [a])
  refine ⟨⟨Equiv.ofBijective r ⟨inj, onto⟩, step⟩, good [], fun f eq => Alignment.ext fun z => ?_⟩
  obtain ⟨w, rfl⟩ := gx z
  rw [f.play_map, eq]
  exact (good w).symm

theorem Mobile.uniform_iff (h : E.Mobile) :
    E.Uniform ↔ ∀ (s t : E.Context) (x : E.Fiber s), ∃ y : E.Fiber t, E.Matches x y := by
  constructor
  · intro ok s t x
    obtain ⟨f⟩ := ok s t
    exact ⟨_, f.matches x⟩
  · intro ok s t
    obtain ⟨a, ha⟩ := E.covers s
    obtain ⟨y, same⟩ := ok s t ⟨a, ha⟩
    obtain ⟨f, _⟩ := (same.extend (h _ _) (h _ _)).exists
    exact ⟨f⟩

/-- An exact test avoiding quantification over layouts or bijections. -/
theorem Mobile.canonical_iff [Nonempty X] (h : E.Mobile) :
    E.Canonical ↔ ∀ (s t : E.Context), s ≠ t →
      ∀ x : E.Fiber s, ∃! y : E.Fiber t, E.Matches x y := by
  rw [E.canonical_iff]
  constructor
  · rintro ⟨ok, rigid⟩ s t ne x
    obtain ⟨f⟩ := ok s t
    refine ⟨_, f.matches x, fun y same => ?_⟩
    obtain ⟨g, rfl⟩ := (same.extend (h _ _) (h _ _)).exists
    rw [(rigid s t ne).elim g f]
  · intro ok
    refine ⟨h.uniform_iff.mpr ?_, fun s t ne => ⟨fun f g => Alignment.ext fun x =>
      (ok s t ne x).unique (f.matches x) (g.matches x)⟩⟩
    intro s t x
    by_cases eq : s = t
    · subst t
      exact ⟨x, fun _ _ => Iff.rfl⟩
    · exact (ok s t eq x).exists

/-- On a mobile action, a word erasing any given pair of states forces
alignments to agree somewhere and hence everywhere. -/
theorem Mobile.canonical_of_merging [Nonempty X] (h : E.Mobile) (ok : E.Uniform)
    (merges : ∀ (s : E.Context) (x y : E.Fiber s), ∃ w, E.play x w = E.play y w) :
    E.Canonical := by
  refine E.canonical_iff.mpr ⟨ok, fun s t _ => ⟨fun f g => ?_⟩⟩
  obtain ⟨a, ha⟩ := E.covers s
  let x : E.Fiber s := ⟨a, ha⟩
  obtain ⟨w, eq⟩ := merges t (f.map x) (g.map x)
  rw [← f.play_map, ← g.play_map] at eq
  apply Alignment.ext
  intro z
  obtain ⟨u, rfl⟩ := h s (E.play x w) z
  rw [f.play_map, g.play_map, eq]

end Rati.Physics.EditAction
