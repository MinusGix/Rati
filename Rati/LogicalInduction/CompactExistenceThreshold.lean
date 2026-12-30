/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceFixed
import Rati.LogicalInduction.CompactExistenceIndex

/-!
# Exact thresholds for non-Borel existence

Each equivalence uses arbitrary cell-specific menus with at least
one admissible market. The hard instances may all be taken to have
the same existence region, the set of tree codes with a branch.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

theorem funded_threshold (live : Live D) :
    (Wide D).Infinite ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧ Funded T ∧
      ¬ Borel (region T D) := by
  constructor
  · intro big
    obtain ⟨T, h, time, paid, eq⟩ := (funded_wide live big).mp trees_analytic
    exact ⟨T, h, time, paid, by rw [eq]; exact trees_not_borel⟩
  rintro ⟨T, h, _, paid, no⟩ few
  exact no (profile_borel (covered h few fun u i P _ => ⟨1, paid u i P⟩))

theorem countable_threshold (live : Live D) :
    (Many D).Infinite ↔ ∃ T : Family ℕ, Local T ∧ Timely T ∧ Funded T ∧
      ¬ Borel (region T D) := by
  constructor
  · intro many
    obtain ⟨T, h, time, paid, eq⟩ := (countable_many live many).mp trees_analytic
    exact ⟨T, h, time, paid, by rw [eq]; exact trees_not_borel⟩
  rintro ⟨T, h, _, _, no⟩ few
  exact no (many_upper h live few).borel

theorem risk_threshold (live : Live D) :
    (Many D).Infinite ↔ ∃ T : Family Unit, Local T ∧ Timely T ∧
      ¬ Borel (region T D) := by
  constructor
  · intro many
    obtain ⟨T, h, time, eq⟩ := (risk_many live many).mp trees_analytic
    exact ⟨T, h, time, by rw [eq]; exact trees_not_borel⟩
  rintro ⟨T, h, _, no⟩ few
  exact no (one_upper h live few).borel

/-- Even arbitrary future reads cannot certify failure of this
existence problem by another market-existence problem. -/
theorem no_dual [Countable I] (h : Local T) (D : Prices) : region T D ≠ treesᶜ := by
  intro eq
  exact trees_strict (eq ▸ upper h D)

theorem step_three :
    SigmaThree Profile.diagonalᶜ ∧ ¬ Profile.Single Profile.diagonalᶜ := by
  refine ⟨?_, fun h => Profile.diagonal_strict h.both.1⟩
  unfold SigmaThree
  rw [compl_compl]
  exact Profile.diagonal_class

theorem step_four :
    SigmaFour Profile.diagonalᶜ ∧ ¬ Profile.PiThree Profile.diagonalᶜ := by
  refine ⟨?_, Profile.diagonal_strict⟩
  obtain ⟨A, each, eq⟩ := Profile.diagonal_class
  refine ⟨fun i => (A i)ᶜ, fun i => (each i).compl, fun u => ?_⟩
  exact (eq u).not.trans not_forall

theorem four_not_three :
    SigmaFour Profile.diagonal ∧ ¬ SigmaThree Profile.diagonal :=
  ⟨⟨fun _ => _, fun _ => Profile.diagonal_class,
    fun _ => ⟨fun yes => ⟨0, yes⟩, fun ⟨_, yes⟩ => yes⟩⟩, Profile.diagonal_strict⟩

end Existence

end Rati.LogicalInduction.Compact
