/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceGridLift

/-!
# Exact search bounds on arbitrary finite grids

No mesh or growth assumption is needed. The finite-menu result
depends only on how many cells let the market make a choice.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

namespace Language

theorem grid_funded (thin : FiniteMenus D) (live : Live D) :
    Profile.FSigma S ↔ ∃ C : Programs Unit, Described C ∧ Funded (traders C) ∧
      region (traders C) D = S := by
  constructor
  · intro h
    obtain ⟨P, legal⟩ := live
    obtain ⟨f, past, law⟩ := h.schedule
    let F (u : Bits) (_ : Unit) (_ : Path) := f u
    have read : Read F := fun _ j => (past.read j).comp (u := parameter) param_reads
    have early : OnTime F := fun _ _ _ _ _ _ => rfl
    obtain ⟨C, described, floor, same⟩ := funded_copy read early thin
    refine ⟨C, described, floor, (faithful_orders same).eq.trans ?_⟩
    ext u
    rw [law]
    constructor
    · rintro ⟨Q, _, ok⟩
      exact bet_iff.mp ok ()
    exact fun ok => ⟨P, legal, bet_iff.mpr fun _ => ok⟩
  rintro ⟨C, h, paid, rfl⟩
  exact finite_upper h.locality thin fun u i P _ => ⟨1, paid u i P⟩

theorem grid_countable (thin : FiniteMenus D) (live : Live D) (many : (Many D).Infinite) :
    Analytic S ↔ ∃ C : Programs ℕ, Described C ∧ Funded (traders C) ∧
      region (traders C) D = S := by
  constructor
  · intro h
    obtain ⟨C, _, seen, _, paid, eq, _⟩ := joint thin live many h
    exact ⟨C, seen, paid, eq⟩
  rintro ⟨C, h, _, rfl⟩
  exact upper h.locality D

theorem grid_single (thin : FiniteMenus D) (live : Live D) (many : (Many D).Infinite) :
    Analytic S ↔ ∃ C : Programs Unit, Described C ∧ region (traders C) D = S := by
  constructor
  · intro h
    obtain ⟨_, E, _, seen, _, eq, same⟩ := joint thin live many h
    exact ⟨E, seen, same.eq.symm.trans eq⟩
  rintro ⟨C, h, rfl⟩
  exact upper h.locality D

theorem grid_threshold (thin : FiniteMenus D) (live : Live D) :
    (Many D).Infinite ↔ ∃ (C : Programs ℕ) (E : Programs Unit) (z : ℕ × ℕ),
      Described C ∧ Described E ∧ Funded (traders C) ∧
      HardAt (traders C) D z ∧ HardAt (traders E) D z ∧
      Faithful (traders C) (traders E) D := by
  refine ⟨grid_hard thin live, ?_⟩
  rintro ⟨C, E, z, a, _, _, hard, _⟩ few
  exact hard.2 ((solver_few a.locality few).quoteRule z)

end Language

end Existence

end Rati.LogicalInduction.Compact
