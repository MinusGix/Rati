/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlClock
public import Rati.Physics.ControlFeedbackMenu

/-!
# Two observation classes suffice

Keep exact final states. The effect on each whole class determines
the phase there. Consequently joint feasibility on each pair of
classes suffices for one program to realize all the demands. The same
projections suffice to reconstruct every independent cut.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded ControlFactors

variable {X A O : Type} (E : EditAction X A) (sense : X → O) (D : Set X)

/-- Keep the entire resulting physical state for each admissible start. -/
def results : Set (D → X) :=
  (E.feedback sense).anytime (fun i : D => i.val) (fun _ => id)

def cohort (x : D) : Set D := {y | E.indist sense x.val y.val}

noncomputable def pace (x : D) : ℕ := E.cellPeriod sense D x.val

/-- A common blind script on this particular observation class. -/
def CellMatch (f : D → X) (x : D) (w : List A) : Prop :=
  ∀ y ∈ E.cohort sense D x, E.execute w y.val = f y

def PairFits (f : D → X) (x y : D) : Prop :=
  ∃ u v : List A, u.length = v.length ∧ E.CellMatch sense D f x u ∧ E.CellMatch sense D f y v

theorem mem_results (f : D → X) : f ∈ E.results sense D ↔
    ∃ n, (E.feedback sense).Can (fun x y => ∀ hx : x ∈ D, y = f ⟨x, hx⟩) n id D := by
  rw [results, Plant.anytime_iff]
  simp only [Plant.can_iff_plan, Plant.menu, Set.mem_range, funext_iff, id_eq, Subtype.forall]
  exact ⟨fun ⟨n, p, ok⟩ => ⟨n, p, fun x _ hx => ok x hx⟩,
    fun ⟨n, p, ok⟩ => ⟨n, p, fun x hx => ok x hx hx⟩⟩

theorem mem_results_plan (f : D → X) : f ∈ E.results sense D ↔
    ∃ n, ∃ p : Plan O A n, ∀ x : D, p.run (E.feedback sense) x.val = f x := by
  rw [results, Plant.anytime_iff]
  simp only [Plant.menu, Set.mem_range, funext_iff, id_eq]

theorem word_result (w : List A) : (fun x : D => E.execute w x.val) ∈ E.results sense D :=
  ⟨Plant.Effect.ofPlan _ (blind w), funext fun x => congrFun (E.blind_run sense w) x.val⟩

theorem result_pair {f : D → X} (hf : f ∈ E.results sense D) (x y : D) :
    E.PairFits sense D f x y := by
  obtain ⟨n, p, eq⟩ := (E.mem_results_plan sense D f).mp hf
  obtain ⟨u, left, l⟩ := E.trace_cell sense p x.val
  obtain ⟨v, right, r⟩ := E.trace_cell sense p y.val
  exact ⟨u, v, left.trans right.symm, fun j hj => (l _ hj).symm.trans (eq j),
    fun j hj => (r _ hj).symm.trans (eq j)⟩

variable {E sense D} {f : D → X} {x y : D} {u v : List A}

theorem CellMatch.trans (h : E.CellMatch sense D f x u)
    (same : E.indist sense x.val y.val) : E.CellMatch sense D f y u :=
  fun z hz => h z ((E.indist sense).trans same hz)

variable [Nonempty A] (h : E.Restorable D)
include h

theorem Restorable.phase_unique (one : E.CellMatch sense D f x u)
    (two : E.CellMatch sense D f x v) : u.length ≡ v.length [MOD E.pace sense D x] :=
  (h.cell sense x.val).congruent fun z hz =>
    (one ⟨z, hz.1⟩ hz.2).trans (two ⟨z, hz.1⟩ hz.2).symm

theorem Restorable.compatible_times (ok : E.PairFits sense D f x y)
    (l : E.CellMatch sense D f x u) (r : E.CellMatch sense D f y v) :
    u.length ≡ v.length [MOD Nat.gcd (E.pace sense D x) (E.pace sense D y)] := by
  obtain ⟨p, q, len, one, two⟩ := ok
  have left := (h.phase_unique l one).of_dvd (Nat.gcd_dvd_left _ (E.pace sense D y))
  rw [len] at left
  exact left.trans ((h.phase_unique two r).of_dvd (Nat.gcd_dvd_right ..))

variable [Finite X]

theorem Restorable.results_iff (sense : X → O) (f : D → X) :
    f ∈ E.results sense D ↔ ∃ k, ∀ x : D, ∃ w : List A, w.length ≡ k [MOD E.pace sense D x] ∧
      E.CellMatch sense D f x w := by
  rw [mem_results, h.timed_iff]
  constructor
  · rintro ⟨k, good⟩
    refine ⟨k, fun z => ?_⟩
    obtain ⟨w, eq, ok⟩ := good _ z.property
    exact ⟨w, eq, fun y hy => ok _ ⟨y.property, hy⟩ _⟩
  · rintro ⟨k, works⟩
    refine ⟨k, fun z hz => ?_⟩
    obtain ⟨w, eq, ok⟩ := works ⟨z, hz⟩
    exact ⟨w, eq, fun y hy hmem => ok ⟨y, hmem⟩ hy.2⟩

/-- Pairwise testing is complete for exact final-state transformations.
The two inputs to the test stand for *entire* observation classes. -/
theorem Restorable.results_iff_pairs (sense : X → O) (f : D → X) :
    f ∈ E.results sense D ↔ ∀ x y, E.PairFits sense D f x y := by
  refine ⟨fun hf => E.result_pair sense D hf, fun pairs => ?_⟩
  have each (x : D) : ∃ w, E.CellMatch sense D f x w := by
    obtain ⟨u, _, _, one, _⟩ := pairs x x
    exact ⟨u, one⟩
  choose w ok using each
  obtain ⟨n, same⟩ := common_clock (E.pace sense D) (fun x => (w x).length)
    (fun x => (h.cell sense x.val).period_spec.1)
    (fun x y => h.compatible_times (pairs x y) (ok x) (ok y))
  exact (h.results_iff sense f).mpr ⟨n, fun x => ⟨w x, (same x).symm, ok x⟩⟩

/-- Even an arbitrary cut through the cells can be tested locally on
each pair. For each pair use any two classwise equal-duration scripts
for the first response and any two for the second. -/
theorem Restorable.cut_pairs_iff (sense : X → O) (B : Set D) :
    Cut (E.results sense D) B ↔ ∀ x y f g,
      E.PairFits sense D f x y → E.PairFits sense D g x y →
        E.PairFits sense D (splice B f g) x y := by
  have extend {f : D → X} {x y : D} (good : E.PairFits sense D f x y) :
      Fits (E.results sense D) f (E.cohort sense D x ∪ E.cohort sense D y) := by
    classical
    obtain ⟨u, v, len, l, r⟩ := good
    let g (z : D) := if z ∈ E.cohort sense D x then E.execute u z.val else E.execute v z.val
    refine ⟨g, (h.results_iff sense g).mpr ⟨u.length, fun i => ?_⟩, ?_⟩
    · by_cases hi : i ∈ E.cohort sense D x
      · refine ⟨u, .rfl, fun j hj => ?_⟩
        have mem : j ∈ E.cohort sense D x := (E.indist sense).trans hi hj
        simp [g, mem]
      · refine ⟨v, len ▸ Nat.ModEq.rfl, fun j hj => ?_⟩
        have out : j ∉ E.cohort sense D x :=
          fun mem => hi ((E.indist sense).trans mem ((E.indist sense).symm hj))
        simp [g, out]
    · intro j hj
      unfold g
      split
      · exact l j ‹_›
      · exact r j (hj.resolve_left ‹_›)
  constructor
  · intro cut x y f g first second
    obtain ⟨a, ha, al⟩ := extend first
    obtain ⟨b, hb, bl⟩ := extend second
    have agree (z) (hz : z ∈ E.cohort sense D x ∪ E.cohort sense D y) :
        splice B a b z = splice B f g z := by
      by_cases mem : z ∈ B <;> simp [mem, al z hz, bl z hz]
    obtain ⟨l, r, len, one, two⟩ := E.result_pair sense D (cut a ha b hb) x y
    exact ⟨l, r, len, fun z hz => (one z hz).trans (agree z (.inl hz)),
      fun z hz => (two z hz).trans (agree z (.inr hz))⟩
  · exact fun test f hf g hg => (h.results_iff_pairs sense _).mpr fun x y =>
      test x y f g (E.result_pair sense D hf x y) (E.result_pair sense D hg x y)

end Rati.Physics.EditAction
