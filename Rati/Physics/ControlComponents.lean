/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlProduct

/-!
# Reconstructing the finest autonomous product

Links come from joint constraints on states, joint constraints on the effects
of a command across the entire state space, and influence through the plant or a
remembered sensor reading. The connected components describe all parallel
cuts when there are finitely many named coordinates. No finiteness of the
state space, command alphabet or sensor is needed.
-/

@[expose] public section

namespace Rati.Physics.Embedded

open ControlFactors

variable {I S O A Y : Type} {V : I → Type} {view : (i : I) → S → V i}
variable {P : Plant S O A} {B : Set I}

/-- Change realizable state blocks one at a time while staying in the fiber
of the original state on B. No assumption that individual coordinates can
be changed independently. -/
private theorem change_blocks [Finite I] (f : S → Y) {s t : S} (eq : sameOn view B s t)
    (hidden : ∀ x y, sameOn view B s x → sameOn view Set.univ x y → f x = f y)
    (single : ∀ i ∉ B, ∀ x y, sameOn view B s x →
      sameOn view (block (states view) i)ᶜ x y → f x = f y) : f s = f t := by
  classical
  let _ := Fintype.ofFinite I
  suffices ∀ U : Finset I, ∀ x, sameOn view B s x →
      (∀ j ∉ U, view j x = view j t) → f x = f t from
    this Finset.univ s ((sameOn view B).refl s) (by simp)
  intro U
  induction U using Finset.induction_on with
  | empty =>
    exact fun x sx h => hidden x t sx (fun j _ => h j (by simp))
  | @insert i U _ ih =>
    intro x sx h
    by_cases hi : i ∈ B
    · apply ih x sx
      intro j hj
      by_cases ji : j = i
      · subst j
        exact (sx i hi).symm.trans (eq i hi)
      · exact h j (by simp [ji, hj])
    · let D := block (states view) i
      have cut : Cut (states view) D := cut_block (finiteCharacter_of_finite _) i
      obtain ⟨y, ty, xy⟩ := combine_states view cut t x
      refine (single i hi x y sx xy).trans (ih y ?_ ?_)
      · intro j hj
        by_cases mem : j ∈ D
        · exact (eq j hj).trans (ty j mem)
        · exact (sx j hj).trans (xy j mem)
      · intro j hj
        by_cases mem : j ∈ D
        · exact (ty j mem).symm
        · have ne : j ≠ i := by
            rintro rfl
            exact mem ((blocks _).refl _)
          exact (xy j mem).symm.trans (h j (by simp [ne, hj]))

namespace Plant

/-- The transformation induced by one raw command on all physical states. -/
def moves (P : Plant S O A) (view : (i : I) → S → V i) :
    Set ((i : I) → S → V i) :=
  Set.range fun a i s => view i (P.advance s a)

theorem uniformMix_iff (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) :
    P.UniformMix view B ↔ Cut (P.moves view) B := by
  constructor
  · rintro h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨c, ok⟩ := h a b
    refine ⟨c, ?_⟩
    funext i
    by_cases hi : i ∈ B
    · rw [splice_inside hi]
      exact funext fun s => (ok s).1 i hi
    · rw [splice_outside hi]
      exact funext fun s => (ok s).2 i hi
  · intro h a b
    obtain ⟨c, eq⟩ := h _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine ⟨c, fun s => ⟨fun i hi => ?_, fun i hi => ?_⟩⟩
    · exact congrFun ((congrFun eq i).trans (splice_inside hi)) s
    · exact congrFun ((congrFun eq i).trans (splice_outside hi)) s

/-- The choice of a command can eventually affect site j. -/
def LiveSite (P : Plant S O A) (view : (i : I) → S → V i) (j : I) (s : S) : Prop :=
  ∃ (w : List A) (a b : A),
    view j (P.advance (w.foldl P.advance s) a) ≠ view j (P.advance (w.foldl P.advance s) b)

theorem live_iff_site (P : Plant S O A) (view : (i : I) → S → V i) (B : Set I) (s : S) :
    P.Live (sameOn view B) s ↔ ∃ j ∈ B, P.LiveSite view j s := by
  constructor
  · rintro ⟨w, a, b, diff⟩
    by_contra! none
    exact diff fun j hj => by_contra fun ne => none j hj ⟨w, a, b, ne⟩
  · rintro ⟨j, hj, w, a, b, diff⟩
    exact ⟨w, a, b, fun eq => diff (eq j hj)⟩

/-- Vary just the whole state block containing i. This can affect j directly
or can change a reading in time for a later command to affect j. -/
def Feeds (P : Plant S O A) (view : (i : I) → S → V i) (i j : I) : Prop :=
  ∃ s t, sameOn view (block (states view) i)ᶜ s t ∧
    ((∃ a, view j (P.advance s a) ≠ view j (P.advance t a)) ∨
      (P.sense s ≠ P.sense t ∧ P.LiveSite view j s))

private theorem no_feed (cut : Cut (states view) B) (h : P.Autonomous (sameOn view B))
    {i j : I} (hi : i ∉ B) (hj : j ∈ B) : ¬ P.Feeds view i j := by
  rintro ⟨s, t, outside, diff⟩
  have eq : sameOn view B s t :=
    fun k hk => outside k (fun path => hi ((cut.together path).mpr hk))
  rcases diff with ⟨a, ne⟩ | ⟨ne, live⟩
  · exact ne ((h 1).openLoop s t eq a j hj)
  · exact ne (h.sensor s t eq ((P.live_iff_site view B s).mpr ⟨j, hj, live⟩))

/-- Once the joint description is adequate, the absence of incoming links
is sufficient for autonomy, even when the state space has constraints. -/
private theorem autonomous_of_no_feed [Finite I]
    (whole : P.Autonomous (sameOn view Set.univ))
    (sep : ∀ i ∉ B, ∀ j ∈ B, ¬ P.Feeds view i j) : P.Autonomous (sameOn view B) := by
  have step : P.OpenLoop (sameOn view B) := by
    intro s t eq a j hj
    apply change_blocks (fun x => view j (P.advance x a)) eq
    · exact fun x y _ e => (whole 1).openLoop x y e a j (Set.mem_univ j)
    · exact fun i hi x y _ e => by_contra fun ne => sep i hi j hj ⟨x, y, e, .inl ⟨a, ne⟩⟩
  refine (P.autonomous_iff _).mpr ⟨step, ?_⟩
  intro s t eq live
  apply change_blocks P.sense eq
  · intro x y sx full
    obtain ⟨j, _, active⟩ := (P.live_iff_site view B x).mp (step.live_of sx live)
    exact whole.sensor x y full ((P.live_iff_site ..).mpr ⟨j, Set.mem_univ j, active⟩)
  · intro i hi x y sx outside
    obtain ⟨j, hj, active⟩ := (P.live_iff_site view B x).mp (step.live_of sx live)
    exact by_contra fun ne => sep i hi j hj ⟨x, y, outside, .inr ⟨ne, active⟩⟩

/-- All three kinds of obstruction are computed from states, sensor,
single-step command effects and open-loop reachability. -/
def Link (P : Plant S O A) (view : (i : I) → S → V i) (i j : I) : Prop :=
  Linked (states view) i j ∨ Linked (P.moves view) i j ∨ P.Feeds view i j

/-- If the full description is inadequate, even the trivial cut fails.
Otherwise a cut works exactly when no link crosses it. -/
theorem parallel_iff_links [Finite I] (P : Plant S O A) (view : (i : I) → S → V i)
    (B : Set I) :
    P.Parallel view B ↔ P.Autonomous (sameOn view Set.univ) ∧
      ∀ i j, P.Link view i j → (i ∈ B ↔ j ∈ B) := by
  constructor
  · intro h
    constructor
    · intro n p s t eq i _
      by_cases hi : i ∈ B
      · exact h.left n p s t (fun j _ => eq j trivial) i hi
      · exact h.right n p s t (fun j _ => eq j trivial) i hi
    · rintro i j (physical | menu | feed)
      · exact h.state.together (same_block physical)
      · have cut := (P.uniformMix_iff view B).mp h.uniform
        exact cut.together (same_block menu)
      · exact ⟨fun hi => by_contra fun hj =>
          no_feed h.state.compl h.right (by simpa using hi) hj feed,
          fun hj => by_contra fun hi => no_feed h.state h.left hi hj feed⟩
  · rintro ⟨whole, closed⟩
    have state : Cut (states view) B :=
      (cut_iff_linked (finiteCharacter_of_finite _) _).mpr fun i j h => closed i j (.inl h)
    have mix : P.UniformMix view B :=
      (P.uniformMix_iff view B).mpr ((cut_iff_linked (finiteCharacter_of_finite _) _).mpr
        fun i j h => closed i j (.inr (.inl h)))
    have left : P.Autonomous (sameOn view B) :=
      autonomous_of_no_feed whole fun i hi j hj feed => hi ((closed i j (.inr (.inr feed))).mpr hj)
    have right : P.Autonomous (sameOn view Bᶜ) :=
      autonomous_of_no_feed whole fun i hi j hj feed =>
        hi fun inside => hj ((closed i j (.inr (.inr feed))).mp inside)
    exact ⟨state, left, right, mix.mix.all left right⟩

/-- The finest autonomous blocks, using the undirected closure of the links. -/
def components (P : Plant S O A) (view : (i : I) → S → V i) : Setoid I :=
  ⟨Relation.EqvGen (P.Link view), Relation.EqvGen.is_equivalence _⟩

theorem adequate_of_injective (P : Plant S O A)
    (faithful : Function.Injective (fun s i => view i s)) :
    P.Autonomous (sameOn view Set.univ) := by
  intro n p s t eq
  have h : s = t := faithful (funext fun i => eq i trivial)
  subst t
  exact (sameOn view Set.univ).refl _

variable [Finite I]

theorem parallel_iff_components (whole : P.Autonomous (sameOn view Set.univ)) (B : Set I) :
    P.Parallel view B ↔ ∀ i ∈ B, ∀ j, P.components view i j → j ∈ B := by
  rw [parallel_iff_links]
  constructor
  · rintro ⟨_, closed⟩ i hi j path
    change Relation.EqvGen (P.Link view) i j at path
    suffices i ∈ B ↔ j ∈ B from this.mp hi
    clear hi
    induction path with
    | rel _ _ edge => exact closed _ _ edge
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ l r => exact l.trans r
  · intro h
    refine ⟨whole, fun i j link => ?_⟩
    have path : P.components view i j := Relation.EqvGen.rel _ _ link
    exact ⟨fun hi => h i hi j path, fun hj => h j hj i ((P.components view).symm path)⟩

theorem parallel_component (whole : P.Autonomous (sameOn view Set.univ)) (i : I) :
    P.Parallel view {j | P.components view i j} :=
  (parallel_iff_components whole _).mpr fun _ h _ e => (P.components view).trans h e

/-- A canonical partition exists precisely when the joint description itself
predicts its own responses. The factors are unique as a partition of sites. -/
theorem canonical (P : Plant S O A) (view : (i : I) → S → V i) :
    (∃! parts : Setoid I, ∀ B, P.Parallel view B ↔ ∀ i ∈ B, ∀ j, parts i j → j ∈ B) ↔
      P.Autonomous (sameOn view Set.univ) := by
  constructor
  · rintro ⟨parts, h, _⟩
    have top := (h Set.univ).mpr fun _ _ _ _ => trivial
    exact top.left
  · intro whole
    refine ⟨P.components view, parallel_iff_components whole, fun parts h => ?_⟩
    apply Setoid.ext
    intro i j
    have other : P.Parallel view {k | parts i k} :=
      (h _).mpr fun _ e _ f => parts.trans e f
    exact ⟨(h _).mp (parallel_component whole i) i ((P.components view).refl i) j,
      (parallel_iff_components whole _).mp other i (parts.refl i) j⟩

/-- Independently choose an achievable transformation on each autonomous
block. One program can realize the entire specification at the same deadline. -/
theorem assemble [Nonempty A] (whole : P.Autonomous (sameOn view Set.univ))
    (n : ℕ) (x : (i : I) → S → V i) :
    x ∈ P.effects view n ↔ ∀ i, Fits (P.effects view n) x {j | P.components view i j} := by
  constructor
  · exact fun hx _ => ⟨x, hx, fun _ _ => rfl⟩
  · intro pieces
    obtain ⟨a⟩ := ‹Nonempty A›
    have live : (P.effects view n).Nonempty := ⟨_, Plan.fixed (fun _ => a), rfl⟩
    apply (mem_iff_blocks (finiteCharacter_of_finite _) live _).mpr
    intro i
    have cut := (parallel_component whole i).merge n
    exact (pieces i).restrict fun j path =>
      (cut.together path).mp ((P.components view).refl i)

/-- Nonconstant readings where there is still a choice force every site with
any controllable future into the same autonomous component. -/
theorem active_together (whole : P.Autonomous (sameOn view Set.univ))
    {s t : S} (hs : P.Live (sameOn view Set.univ) s) (ht : P.Live (sameOn view Set.univ) t)
    (varies : P.sense s ≠ P.sense t) {i j : I}
    (hi : ∃ u, P.LiveSite view i u) (hj : ∃ v, P.LiveSite view j v) :
    P.components view i j := by
  let B := {k | P.components view i k}
  have cut := parallel_component whole i
  by_contra separated
  obtain ⟨u, hu⟩ := hi
  obtain ⟨v, hv⟩ := hj
  obtain ⟨o, constant⟩ := cut.constant_on_live
    ⟨u, (P.live_iff_site view B u).mpr ⟨i, (P.components view).refl i, hu⟩⟩
    ⟨v, (P.live_iff_site view Bᶜ v).mpr ⟨j, separated, hv⟩⟩
  have unique (x) (hx : P.Live (sameOn view Set.univ) x) : P.sense x = o := by
    obtain ⟨k, _, h⟩ := (P.live_iff_site view Set.univ x).mp hx
    by_cases hk : k ∈ B
    · exact constant x (.inl ((P.live_iff_site view B x).mpr ⟨k, hk, h⟩))
    · exact constant x (.inr ((P.live_iff_site view Bᶜ x).mpr ⟨k, hk, h⟩))
  exact varies ((unique s hs).trans (unique t ht).symm)

end Plant
end Rati.Physics.Embedded
