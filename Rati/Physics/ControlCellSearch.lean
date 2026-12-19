/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlCellRows
public import Rati.Physics.ControlCompute
public import Rati.Physics.ControlFeedbackCheck
public import Mathlib.Data.List.ProdSigma
public import Mathlib.Data.Fintype.Pi

/-!
# Computing projected response tables

Find the stable observation classes by backwards reachability. For each
pair, run a shortest-representative search on two synchronized words,
keeping just the resulting state at each start in those two classes.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X O A : Type} [Fintype X] [DecidableEq X] (E : EditAction X A)
  (alphabet : List A) (all : ∀ a, a ∈ alphabet)

def canRestore (D : Finset X) :=
  let imgs := E.strongest alphabet
  decide (∃ b : imgs, D ⊆ b.val)

include all in
theorem canRestore_iff (D : Finset X) :
    E.canRestore alphabet D = true ↔ E.Restorable ↑D := by
  rw [restorable_iff, canRestore, decide_eq_true_eq]
  constructor
  · rintro ⟨b, sub⟩
    exact ⟨⟨_, (E.mem_strongest alphabet all b.val).mp b.property⟩, Finset.coe_subset.mpr sub⟩
  · rintro ⟨⟨B, best⟩, sub⟩
    change ↑D ⊆ B at sub
    exact ⟨⟨B.toFinite.toFinset, (E.mem_strongest alphabet all _).mpr (by simpa)⟩,
      Finset.coe_subset.mp (by simpa using sub)⟩

def separateStep (s : Finset (X × X)) :=
  s ∪ Finset.univ.filter fun p => ∃ a ∈ alphabet, (E.move p.1 a, E.move p.2 a) ∈ s

variable [DecidableEq O] (sense : X → O)

/-- Mark a pair as soon as a common experiment distinguishes it. -/
def distinguish :=
  Saturate.closure (E.separateStep alphabet) (Finset.univ.filter fun z => sense z.1 ≠ sense z.2)

include all in
theorem indist_iff (x y : X) :
    (x, y) ∉ E.distinguish alphabet sense ↔ E.indist sense x y := by
  let s := Finset.univ.filter fun z : X × X => sense z.1 ≠ sense z.2
  have grow (t) : t ⊆ E.separateStep alphabet t := fun _ h => Finset.mem_union_left _ h
  constructor
  · intro outside w
    induction w generalizing x y with
    | nil =>
      by_contra ne
      exact outside (Saturate.starts _ grow s (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩))
    | cons a w ih =>
      apply ih (E.move x a) (E.move y a)
      intro mem
      apply outside
      rw [distinguish, ← Saturate.saturated _ grow]
      exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, all a, mem⟩)
  · intro same mem
    apply Saturate.invariant (E.separateStep alphabet) s
      (fun z => ¬ E.indist sense z.1 z.2) _ _ _ mem same
    · exact fun _ hit eq => (Finset.mem_filter.mp hit).2 (eq [])
    · intro t ok z hit eq
      rcases Finset.mem_union.mp hit with old | new
      · exact ok _ old eq
      obtain ⟨_, a, _, ha⟩ := Finset.mem_filter.mp new
      exact ok _ ha (fun w => eq (a :: w))

variable (D : Finset X) (sep : Finset (X × X)) (x y : D)

/-- On coincident classes use the first word. Otherwise the two
synchronized streams can be selected independently. -/
def pairKey (w : List (A × A)) (z : D) : X :=
  if (x.val, z.val) ∉ sep then E.execute (w.map Prod.fst) z.val
  else if (y.val, z.val) ∉ sep then E.execute (w.map Prod.snd) z.val
  else z.val

omit [Fintype X] in
private theorem stable_pairKey : EditFactors.Stable (E.pairKey D sep x y) := by
  intro u v eq w
  funext z
  have hz := congrFun eq z
  by_cases l : (x.val, z.val) ∈ sep
  · by_cases r : (y.val, z.val) ∈ sep
    · simp [pairKey, l, r]
    · simp only [pairKey, l, r, not_true_eq_false, not_false_eq_true, ite_true, ite_false,
        List.map_append, execute_append] at hz ⊢
      rw [hz]
  · simp only [pairKey, l, not_false_eq_true, ite_true, List.map_append, execute_append] at hz ⊢
    rw [hz]

def pairTable : Finset (D → X) :=
  let key := E.pairKey D sep x y
  let pool := EditFactors.Search.explore key (alphabet.product alphabet)
    (Fintype.card X ^ D.card - 1) [[]]
  -- Each row is read many times during the rigidity test.
  (pool.map fun w => (Embedded.Plant.Compute.tabulate (key w)).read).toFinset

include all

theorem pairTable_range (f : D → X) :
    f ∈ E.pairTable alphabet D sep x y ↔ ∃ w, E.pairKey D sep x y w = f := by
  simp only [pairTable, List.mem_toFinset, List.mem_map, Embedded.Plant.Compute.tabulate_eq]
  constructor
  · rintro ⟨w, _, rfl⟩
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    have full : ∀ z, z ∈ alphabet.product alphabet := by
      rintro ⟨a, b⟩
      exact List.mem_product.mpr ⟨all a, all b⟩
    obtain ⟨u, hu, _, eq⟩ := EditFactors.Search.representative _ _ full
      (E.stable_pairKey D sep x y) (Fintype.card X ^ D.card - 1)
      (by rw [Fintype.card_fun, Fintype.card_coe]; omega) w
    exact ⟨u, hu, eq⟩

theorem pairTable_eq :
    (E.pairTable alphabet D (E.distinguish alphabet sense) x y : Set (D → X)) =
      E.pairRows sense ↑D x y := by
  ext f
  rw [Finset.mem_coe, E.pairTable_range alphabet all]
  let sep := E.distinguish alphabet sense
  have link (i j : D) : (i.val, j.val) ∉ sep ↔ j ∈ E.cohort sense ↑D i :=
    E.indist_iff alphabet all sense _ _
  constructor
  · rintro ⟨w, rfl⟩
    have out (z : D) (hz : z ∉ E.cohort sense ↑D x ∪ E.cohort sense ↑D y) :
        E.pairKey D sep x y w z = z.val := by
      rw [pairKey, ite_eq_right (mt (link x z).mp (fun h => hz (.inl h))),
        ite_eq_right (mt (link y z).mp (fun h => hz (.inr h)))]
    have l : E.CellMatch sense ↑D (E.pairKey D sep x y w) x (w.map Prod.fst) :=
      fun z hz => by rw [pairKey, ite_eq_left ((link x z).mpr hz)]
    refine ⟨?_, out⟩
    by_cases same : E.indist sense x.val y.val
    · exact ⟨_, _, rfl, l, l.trans same⟩
    refine ⟨_, w.map Prod.snd, by simp, l, fun z hz => ?_⟩
    have diff : ¬ (x.val, z.val) ∉ sep :=
      fun hx => same ((E.indist sense).trans ((link x z).mp hx) ((E.indist sense).symm hz))
    rw [pairKey, ite_eq_right diff, ite_eq_left ((link y z).mpr hz)]
  · rintro ⟨⟨u, v, len, l, r⟩, out⟩
    refine ⟨u.zip v, funext fun z => ?_⟩
    rw [pairKey, List.map_fst_zip len.le, List.map_snd_zip len.ge]
    split
    · exact l z ((link x z).mp ‹_›)
    split
    · exact r z ((link y z).mp ‹_›)
    · exact (out z (fun h => h.elim (mt (link x z).mpr ‹_›) (mt (link y z).mpr ‹_›))).symm

end Rati.Physics.EditAction
