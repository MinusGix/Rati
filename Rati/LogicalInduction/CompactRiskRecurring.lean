/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskFull

/-!
# A finite repertoire of price menus

A menu seen at arbitrarily late settled cells must approach one.
A menu seen at arbitrarily late open cells must be dense on an
interval just below one. With finitely many different menus these
two conditions and nonemptiness suffice, regardless of dependencies
or simultaneous exposure.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {U : Finset (Set ℚ)} {f : ℕ × Φ → Prop} {R : Set ℚ → ℚ → Prop}

def Recurs (D : ℕ → Φ → Set ℚ) (f : ℕ × Φ → Prop) (A : Set ℚ) :=
  ∀ m, ∃ n ≥ m, ∃ j, f (n, j) ∧ D n j = A

def RepeatedTest (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Φ → Set ℚ) :=
  (∀ n j, (D n j).Nonempty) ∧
  (∀ A, Recurs D (Known W eval) A → Band.close A) ∧
  (∀ A, Recurs D (Open W eval) A → Band.NearOne A)

theorem Viable.repeated (h : Model W eval) (ok : Viable W eval D) :
    RepeatedTest W eval D := by
  obtain ⟨filled, ⟨m, fine⟩, c, pos, le, small⟩ := ok
  refine ⟨filled, fun A repeats => ?_, fun A repeats => ⟨c, pos, le, covers_iff.mpr ?_⟩⟩
  · obtain ⟨n, hn, j, known, rfl⟩ := repeats m
    exact fine n hn j known
  intro l hole
  obtain ⟨k, bound⟩ := small _ (half_pos hole.choose_spec.1)
  obtain ⟨n, hn, j, active, eq⟩ := repeats k
  exact (half_lt_self hole.choose_spec.1).not_ge
    (bound.single h hn active (by rwa [eq]))

/-- Over finitely many menu types, pointwise late conditions with
their own widths imply a single late condition at a common width. -/
private theorem uniform (U : Finset (Set ℚ))
    (mono : ∀ A c d, d ≤ c → R A c → R A d)
    (test : ∀ A, Recurs D f A → ∃ c, 0 < c ∧ R A c) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∃ m, ∀ n ≥ m, ∀ j, f (n, j) → D n j ∈ U → R (D n j) c := by
  classical
  induction U using Finset.induction_on with
  | empty => exact ⟨1, one_pos, le_rfl, 0, by simp⟩
  | @insert A U _ ih =>
    obtain ⟨c, pos, le, m, good⟩ := ih
    by_cases again : Recurs D f A
    · obtain ⟨d, dp, pass⟩ := test A again
      refine ⟨min c d, lt_min pos dp, (min_le_left ..).trans le, m, fun n hn j hit isin => ?_⟩
      rcases mem_insert.mp isin with eq | mem
      · rw [eq]
        exact mono _ _ _ (min_le_right ..) pass
      exact mono _ _ _ (min_le_left ..) (good n hn j hit mem)
    unfold Recurs at again
    push Not at again
    obtain ⟨k, absent⟩ := again
    refine ⟨c, pos, le, max m k, fun n hn j hit isin =>
      good n ((max_le_iff.mp hn).1) j hit ?_⟩
    exact (mem_insert.mp isin).resolve_left (absent n (max_le_iff.mp hn).2 j hit)

theorem RepeatedTest.viable (ok : RepeatedTest W eval D)
    (finite : ∀ n j, D n j ∈ U) : Viable W eval D := by
  obtain ⟨filled, old, active⟩ := ok
  obtain ⟨_, _, _, k, close⟩ := uniform (R := fun A _ => Band.close A) (f := Known W eval)
    (D := D) U (fun _ _ _ _ => id) (fun A again => ⟨1, one_pos, old A again⟩)
  obtain ⟨c, pos, le, m, room⟩ := uniform (R := Band.Covers) (f := Open W eval) (D := D) U
    (fun _ _ _ le dense l r lo lt hi => dense l r lo lt (hi.trans_le le))
    (fun A again => by
      obtain ⟨b, bp, _, fit⟩ := active A again
      exact ⟨b, bp, fit⟩)
  refine ⟨filled, ⟨k, fun n hn j done => close n hn j done (finite n j)⟩, c, pos, le,
    fun ε ep => ⟨m, fun S x d good => ?_⟩⟩
  have empty : S = ∅ := by
    apply eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨late, fresh, hole⟩ := good.2 i hi
    exact covers_iff.mp (room _ late _ fresh (finite _ _)) _ hole
  simpa [empty] using ep.le

theorem repeated_iff (h : Model W eval) (full : Full W eval) (finite : ∀ n j, D n j ∈ U) :
    Joint W eval D ↔ RepeatedTest W eval D := by
  rw [joint_iff h.ceiling, Admissible, ← cheap_iff_affordable h full]
  exact ⟨Viable.repeated h, fun ok => ok.viable finite⟩
end Risk

end Rati.LogicalInduction.Compact
