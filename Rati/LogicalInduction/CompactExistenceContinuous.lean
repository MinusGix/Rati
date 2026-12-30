/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceFaithful

/-!
# Rational clearing and binary choice for the same program

The continuous expression language retains all three sharp binary
bounds. There are families protected on every input by some binary
market but with no uniformly selectable first quote. On the full
unit interval the same families admit finite-read selections.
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

theorem funded_binary :
    Profile.FSigma S ↔ ∃ C : Programs Unit, Described C ∧ Funded (traders C) ∧
      region (traders C) binary = S := by
  constructor
  · intro h
    obtain ⟨f, past, law⟩ := h.schedule
    let F (u : Bits) (_ : Unit) (_ : Path) := f u
    have read : Read F := fun _ j => (past.read j).comp (u := parameter) param_reads
    have early : Early F := fun _ _ _ _ _ _ => rfl
    refine ⟨_, secure_read read.locality, secure_floor _, (bet_faithful early).eq.trans ?_⟩
    ext u
    rw [law]
    constructor
    · rintro ⟨Q, _, ok⟩
      exact bet_iff.mp ok ()
    exact fun ok => ⟨_, binary_quote u, bet_iff.mpr fun _ => ok⟩
  rintro ⟨C, h, paid, rfl⟩
  exact finite_upper h.locality binary_finite fun u i P _ => ⟨1, paid u i P⟩

theorem countable_binary :
    Analytic S ↔ ∃ C : Programs ℕ, Described C ∧ Funded (traders C) ∧
      region (traders C) binary = S := by
  constructor
  · intro h
    obtain ⟨L, level, eq⟩ := h.tree
    exact ⟨_, secure_read (watch_read level.read).locality, secure_floor _,
      (bet_faithful (watch_early _)).eq.trans ((binary_law L).trans (Set.ext eq).symm)⟩
  rintro ⟨C, h, _, rfl⟩
  exact upper h.locality binary

theorem single_binary :
    Analytic S ↔ ∃ C : Programs Unit, Described C ∧ region (traders C) binary = S := by
  constructor
  · intro h
    obtain ⟨L, level, eq⟩ := h.tree
    exact ⟨_, emit_read (watch_read level.read).successes.risk,
      (parallel L).eq.trans ((binary_law L).trans (Set.ext eq).symm)⟩
  rintro ⟨C, h, rfl⟩
  exact upper h.locality binary

/-- Both constructions have exactly the same safe binary markets
at every input. Each still has a finite-read rational solution. -/
theorem first_quote :
    ∃ (C : Programs ℕ) (E : Programs Unit),
      Described C ∧ Described E ∧ Funded (traders C) ∧
      HardAt (traders C) binary (0,0) ∧ HardAt (traders E) binary (0,0) ∧
      Faithful (traders C) (traders E) binary := by
  obtain ⟨L, level, all, blocked⟩ := Comparison.obstruction
  have hard := binary_choice all blocked
  have a := bet_faithful (watch_early L)
  have b := parallel L
  exact ⟨_, _, secure_read (watch_read level.read).locality,
    emit_read (watch_read level.read).successes.risk, secure_floor _,
    a.transfer hard, b.transfer hard, fun u P ok => (a u P ok).trans (b u P ok).symm⟩

end Language

end Existence

end Rati.LogicalInduction.Compact
