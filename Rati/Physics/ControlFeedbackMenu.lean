/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlOffsets
public import Rati.Physics.ControlLocalize
public import Rati.Physics.ControlLimits

/-!
# A finite union of independent response menus

Use arbitrary reported coordinates, including different readouts of
the same starting point. At each clock offset one may independently
choose a blind response on each cell distinguished by the diagnostic.
This gives exact conflict and decomposition formulas.
-/

@[expose] public section

namespace Rati.Physics.EditAction

open Embedded ControlFactors

variable {X A O I : Type} {V : I → Type}
  (E : EditAction X A) (sense : X → O) (start : I → X) (read : (i : I) → X → V i)

/-- The label inferred by diagnosing the actual input. -/
def information (i : I) : Quotient (E.indist sense) := Quotient.mk _ (start i)

theorem information_eq (i j : I) :
    E.information sense start i = E.information sense start j ↔
      E.indist sense (start i) (start j) :=
  ⟨Quotient.exact, fun h => by apply Quotient.sound; exact h⟩

/-- Blind interventions on the given cases at the specified clock offset. -/
def wordMenu (k : ℕ) : Set ((i : I) → V i) :=
  {f | ∃ w : List A, E.Offset (Set.range start) k w.length ∧
    ∀ i, read i (E.execute w (start i)) = f i}

/-- All interventions realized by one program at the given offset. -/
def offsetMenu (k : ℕ) : Set ((i : I) → V i) :=
  {f | ∃ n, E.Offset (Set.range start) k n ∧ f ∈ (E.feedback sense).menu n start read}

theorem offsetMenu_iff (f : (i : I) → V i) (k : ℕ) :
    f ∈ E.offsetMenu sense start read k ↔
      ∃ n, E.Offset (Set.range start) k n ∧ (E.feedback sense).Can
        (fun x y => ∀ i, start i = x → read i y = f i) n id (Set.range start) := by
  simp only [Plant.can_iff_plan]
  constructor
  · rintro ⟨n, ok, p, rfl⟩
    exact ⟨n, ok, p, fun _ _ _ eq => by rw [← eq]; rfl⟩
  · rintro ⟨n, ok, p, good⟩
    exact ⟨n, ok, p, funext fun i => good _ ⟨i, rfl⟩ i rfl⟩

/-- For every positive return time this finite union is exact. The
individual terms need not be distinct. -/
theorem anytime_offsets {m} (pos : 0 < m) (free : E.Neutral (Set.range start) m)
    (f : (i : I) → V i) :
    f ∈ (E.feedback sense).anytime start read ↔
      ∃ k < m, f ∈ E.offsetMenu sense start read k := by
  rw [Plant.anytime_iff]
  exact ⟨fun ⟨n, h⟩ => ⟨_, Nat.mod_lt _ pos, n, free.offset n, h⟩,
    fun ⟨_, _, n, _, h⟩ => ⟨n, h⟩⟩

variable [Nonempty A]

theorem wordMenu_nonempty (k : ℕ) : (E.wordMenu start read k).Nonempty := by
  obtain ⟨a⟩ := ‹Nonempty A›
  let w := List.replicate k a
  exact ⟨fun i => read i (E.execute w (start i)), w,
    by simp [w, Offset, Neutral.zero], fun _ => rfl⟩

variable [Finite X] (ok : E.Restorable (Set.range start))
include ok

/-- A product formula for all interventions, allowing any pattern of
duplicated experiments and any readout at each site. -/
theorem offsetMenu_eq (k : ℕ) :
    E.offsetMenu sense start read k =
      localize (E.wordMenu start read k) (E.information sense start) := by
  ext f
  rw [offsetMenu_iff, ok.offset_iff]
  constructor
  · intro cells q
    by_cases hit : ∃ i, E.information sense start i = q
    · obtain ⟨i, rfl⟩ := hit
      obtain ⟨w, length, good⟩ := cells (start i) ⟨i, rfl⟩
      refine ⟨fun j => read j (E.execute w (start j)), ⟨w, length, fun _ => rfl⟩, ?_⟩
      exact fun j hj => good _ ⟨j, rfl⟩
        ((E.information_eq sense start i j).mp (Eq.symm hj)) j rfl
    · obtain ⟨g, hg⟩ := E.wordMenu_nonempty start read k
      exact ⟨g, hg, fun i hi => (hit ⟨i, hi⟩).elim⟩
  · rintro loc _ ⟨i, rfl⟩
    obtain ⟨g, ⟨w, length, eq⟩, works⟩ := loc (E.information sense start i)
    refine ⟨w, length, fun y _ same j e => ?_⟩
    subst y
    exact (eq j).trans (works j ((E.information_eq sense start i j).mpr same).symm)

/-- The surviving minimal impossibilities classify *all* independent cuts
in each term of the finite union. -/
theorem offset_conflict (k : ℕ) (f : (i : I) → V i) (U : Finset I) :
    Conflict (E.offsetMenu sense start read k) f U ↔
      Conflict (E.wordMenu start read k) f U ∧
        ∃ q, ∀ i ∈ U, E.information sense start i = q := by
  rw [E.offsetMenu_eq sense start read ok, conflict_localize]

theorem offset_unchanged [Finite I] (k : ℕ) :
    E.offsetMenu sense start read k = E.wordMenu start read k ↔
      ∀ i j, j ∈ block (E.wordMenu start read k) i → E.indist sense (start i) (start j) := by
  rw [E.offsetMenu_eq sense start read ok, localize_eq_iff _ _ (finiteCharacter_of_finite _)
    (E.wordMenu_nonempty start read k)]
  simp only [information_eq]

end Rati.Physics.EditAction
