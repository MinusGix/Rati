/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Rati.Physics.ControlClockGraph
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Option

/-!
# A clock visible only in an entire class of possible starts

One reading means that one of a finite number of counters is present.
The other means a reference clock is present. An edit advances just
the addressed counter, or the clock. All proper subsets of the hidden
counters can stay fixed for one tick. Their joint period is arbitrary.
-/

@[expose] public section
namespace Rati.Physics.CollectiveClock

open EditAction ControlFactors Fin.NatCast

variable {I : Type} [DecidableEq I] (p : ℕ) [NeZero p]

abbrev State (I : Type) := Option I × Fin p

def device (I : Type) [DecidableEq I] : EditAction (State p I) I where
  move z a := (z.1, z.2 + if z.1 = none ∨ z.1 = some a then 1 else 0)

def sense (z : State p I) := z.1.isSome

def starts (I : Type) : Set (State p I) := {z | z.2 = 0}

def atSite (i : Option I) : starts p I := ⟨(i, 0), rfl⟩

omit [DecidableEq I] in
theorem sites (z : starts p I) : atSite p z.val.1 = z :=
  Subtype.ext (Prod.ext rfl (Eq.symm z.property))

theorem counter (w : List I) (i : I) (b : Fin p) :
    (device p I).execute w (some i, b) = (some i, b + (w.count i : Fin p)) := by
  induction w generalizing b with
  | nil => simp [execute]
  | cons a w ih =>
    change (device p I).execute w (some i, b + if some i = none ∨ some i = some a then 1 else 0) = _
    rw [ih]
    by_cases eq : a = i
    · subst a
      simp [add_assoc, add_comm (1 : Fin p)]
    · simp [eq, Ne.symm eq]

theorem reference (w : List I) (b : Fin p) :
    (device p I).execute w (none, b) = (none, b + (w.length : Fin p)) := by
  induction w generalizing b with
  | nil => simp [execute]
  | cons a w ih =>
    change (device p I).execute w (none, b + 1) = _
    rw [ih]
    simp [add_assoc, add_comm (1 : Fin p)]

theorem sensor (x y : starts p I) :
    (device p I).indist (sense p) x.val y.val ↔ x.val.1.isSome = y.val.1.isSome := by
  have keep (z : State p I) (w : List I) : sense p ((device p I).execute w z) = z.1.isSome := by
    rcases z with ⟨_ | i, b⟩ <;> simp [sense, reference, counter]
  exact ⟨fun h => h [], fun e w => (keep x.val w).trans (e.trans (keep y.val w).symm)⟩

theorem total [Fintype I] (w : List I) : ∑ i, (w.count i : Fin p) = (w.length : Fin p) := by
  induction w with
  | nil => simp
  | cons a w ih =>
    simp only [List.count_cons, beq_iff_eq, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
      Finset.sum_add_distrib, ih, Finset.sum_ite_eq, Finset.mem_univ, ite_true, List.length_cons]

section Finite
variable [Finite I]

theorem choose_word (f : I → Fin p) : ∃ w : List I, ∀ i, (w.count i : Fin p) = f i := by
  let _ := Fintype.ofFinite I
  suffices ∀ S : Finset I, ∃ w : List I, ∀ i, (w.count i : Fin p) = if i ∈ S then f i else 0 by
    simpa using this Finset.univ
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨[], by simp⟩
  | @insert i S outside ih =>
    obtain ⟨w, good⟩ := ih
    refine ⟨List.replicate (f i).val i ++ w, fun j => ?_⟩
    rw [List.count_append, Nat.cast_add, good]
    by_cases eq : i = j
    · subst j
      simp [outside]
    · simp [List.count_replicate, eq, Ne.symm eq]

theorem restored : (device p I).Restorable (starts p I) := by
  apply Restorable.restrict _ (Set.subset_univ _)
  rw [restorable_univ_iff]
  intro a
  rintro ⟨i, x⟩ ⟨j, y⟩ eq
  obtain ⟨rfl, e⟩ := Prod.mk.inj eq
  exact Prod.ext rfl (add_right_cancel e)

end Finite

def profile (f : Option I → Fin p) (x : starts p I) : State p I := (x.val.1, f x.val.1)

/-- Feedback gains no exact transformations here. One blind word
already realizes every profile satisfying the global sum constraint. -/
theorem result_iff [Fintype I] [Nonempty I] (f : Option I → Fin p) :
    profile p f ∈ (device p I).results (sense p) (starts p I) ↔
      (∑ i, f (some i)) = f none := by
  constructor
  · intro ok
    obtain ⟨i₀⟩ := ‹Nonempty I›
    obtain ⟨u, v, len, l, r⟩ := (device p I).result_pair _ _ ok
      (atSite p (some i₀)) (atSite p none)
    have count (i : I) : (u.count i : Fin p) = f (some i) := by
      have hit := l (atSite p (some i)) ((sensor p ..).mpr rfl)
      simpa [counter, atSite, profile] using hit
    have last : (v.length : Fin p) = f none := by
      have hit := r (atSite p none) ((sensor p ..).mpr rfl)
      simpa [reference, atSite, profile] using hit
    simp_rw [← count]
    rw [total, len, last]
  · intro sum
    obtain ⟨w, good⟩ := choose_word p fun i => f (some i)
    have len := total p w
    simp_rw [good] at len
    have eq : (fun z : starts p I => (device p I).execute w z.val) = profile p f := by
      funext z
      rw [← sites p z]
      cases z.val.1 <;> simp [counter, reference, atSite, profile, good, ← len, sum]
    rw [← eq]
    exact (device p I).word_result _ _ _

variable [Finite I] [Nonempty I]

theorem free (f : Option I → Fin p) :
    profile p f ∈ (device p I).untimed (sense p) (starts p I) := by
  intro x
  obtain ⟨i₀⟩ := ‹Nonempty I›
  obtain ⟨w, good⟩ := choose_word p fun i => f (some i)
  by_cases c : x.val.1.isSome = true
  · refine ⟨w, fun z hz => ?_⟩
    have atZ := ((sensor p x z).mp hz).symm.trans c
    rw [← sites p z]
    cases e : z.val.1 with
    | none => simp [e] at atZ
    | some i => simp [atSite, profile, counter, good]
  · refine ⟨List.replicate (f none).val i₀, fun z hz => ?_⟩
    have atZ := (sensor p x z).mp hz
    rw [← sites p z]
    cases e : z.val.1 with
    | none => simp [atSite, profile, reference]
    | some i => exact (c (by simpa [e] using atZ)).elim

theorem local_singleton (x : starts p I) :
    (device p I).localBlock (sense p) (starts p I) x = {x} := by
  have same (f) (hf : f ∈ (device p I).untimed (sense p) (starts p I)) (z) :
      (f z).1 = z.val.1 := by
    obtain ⟨w, out⟩ := hf z
    rw [← out z ((sensor p ..).mpr rfl), ← sites p z]
    cases z.val.1 <;> simp [atSite, counter, reference]
  have cut : Cut ((device p I).untimed (sense p) (starts p I)) {x} := by
    intro f hf g hg
    let mixed := splice {x} f g
    have eq : mixed = profile p (fun i => (mixed (atSite p i)).2) := by
      funext z
      simp only [profile, sites]
      refine Prod.ext ?_ rfl
      by_cases hz : z ∈ ({x} : Set (starts p I))
      · rw [show mixed z = f z from splice_inside hz]
        exact same f hf z
      · rw [show mixed z = g z from splice_outside hz]
        exact same g hg z
    change mixed ∈ _
    rw [eq]
    exact free p _
  exact Set.Subset.antisymm (fun _ hy => (cut.together hy).mp rfl)
    (Set.singleton_subset_iff.mpr ((blocks _).refl _))

/-- The period of each of the two observation classes is exactly p. -/
theorem period_eq (x : starts p I) :
    (device p I).pace (sense p) (starts p I) x = p := by
  let _ := Fintype.ofFinite I
  let C := (device p I).cell (sense p) (starts p I) x.val
  have h := (restored p (I := I)).cell (sense p) x.val
  have upper : (device p I).Neutral C p := by
    obtain ⟨i⟩ := ‹Nonempty I›
    refine ⟨List.replicate p i, List.length_replicate, fun z _ => ?_⟩
    rcases z with ⟨_ | j, b⟩
    · simp [reference]
    · rw [counter, List.count_replicate]
      split <;> simp
  apply Nat.dvd_antisymm
  · exact (h.dvd_period_iff _).mp (dvd_refl _) _ upper
  · apply (h.dvd_period_iff _).mpr
    rintro _ ⟨w, rfl, neutral⟩
    apply Fin.natCast_eq_zero.mp
    by_cases e : x.val.1.isSome = true
    · have zero (i : I) : (w.count i : Fin p) = 0 := by
        have mem : (some i, 0) ∈ C :=
          ⟨rfl, (sensor p x (atSite p (some i))).mpr e⟩
        simpa [counter] using neutral _ mem
      rw [← total]
      simp [zero]
    · have mem : (none, 0) ∈ C :=
        ⟨rfl, (sensor p x (atSite p none)).mpr (Bool.eq_false_iff.mpr e)⟩
      simpa [reference] using neutral _ mem

/-- Omitting *any one* original start removes the entire clock. -/
theorem residual_eq_one (x : starts p I) :
    (device p I).residualPeriod (sense p) (starts p I) x = 1 := by
  rw [residualPeriod, local_singleton]
  have h := (restored p (I := I)).piece (sense p) {x}ᶜ x
  apply Nat.dvd_one.mp
  apply (h.dvd_period_iff _).mp (dvd_refl _)
  obtain ⟨i₀⟩ := ‹Nonempty I›
  refine ⟨[x.val.1.getD i₀], rfl, ?_⟩
  rintro _ ⟨z, ⟨same, out⟩, rfl⟩
  have e := (sensor p x z).mp same
  have ne : x.val.1 ≠ z.val.1 := by
    intro eq
    exact out ((sites p z).symm.trans ((congrArg (atSite p) eq.symm).trans (sites p x)))
  rw [← sites p z]
  cases hx : x.val.1 <;> cases hz : z.val.1 <;> simp [hx, hz] at e ne
  simp [atSite, counter, ne]

/-- Every start belongs to the same component despite complete freedom
before synchronization. This works for any finite number of counters. -/
theorem coupled (hp : p ≠ 1) (x y : starts p I) :
    y ∈ block ((device p I).results (sense p) (starts p I)) x := by
  let clock : starts p I := atSite p none
  have linked (z : starts p I) : clock ∈ block ((device p I).results (sense p) (starts p I)) z := by
    rw [(restored p).block_iff_links]
    by_cases eq : z.val.1 = none
    · rw [show z = clock from (sites p z).symm.trans (congrArg (atSite p) eq)]
      exact .refl _
    · refine .rel _ _ (.inr ?_)
      rw [timeLink, period_eq, period_eq, residual_eq_one, residual_eq_one, sensor]
      cases e : z.val.1 with
      | none => exact (eq e).elim
      | some i => simp [clock, atSite, hp]
  exact (blocks _).trans (linked x) ((blocks _).symm (linked y))

end Rati.Physics.CollectiveClock
