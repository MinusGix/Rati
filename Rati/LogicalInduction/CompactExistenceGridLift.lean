/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceShield
import Rati.LogicalInduction.CompactExistenceHard

/-!
# Preserving search problems on finite price grids

The simulation can use arbitrary cells to read a witness. Orders
are still placed on the fresh claim of the current date. Both
kinds of order can therefore be compiled on the entire grid.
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

open Profile.Syntax
open Diagonal (orders)
variable {C : Programs I}
variable {H : Bits → I → ℕ → Feature}
variable {F : Bits → I → Path → Bits} {G : Bits → Unit → Path → Bits}

theorem funded_copy (read : Read F) (time : OnTime F) (thin : FiniteMenus D) :
    ∃ C, Described C ∧ Funded (traders C) ∧
      ∀ u i P, Admits D P → traders C u i P = bet F u i P := by
  obtain ⟨H, visible, valid, same⟩ := compile read.locality time.causal (bet_current _) thin
  let C (u i) := code (Shield.legal (valid u i))
  refine ⟨C, fun i n => (Shield.list visible i n).map fun f => DayStrategy.mk [(n, f)],
    fun u i => Shield.floor (valid u i), fun u i P ok => ?_⟩
  exact Shield.unchanged (u := F u i P) (valid u i) (same u i P ok)

theorem risk_copy (read : Read G) (time : OnTime G) (thin : FiniteMenus D) :
    ∃ C : Programs Unit, Described C ∧ Faithful (traders C) (risk G) D := by
  obtain ⟨C, seen, ok⟩ := raw_preserves read.risk time.risk (risk_current _) thin
  exact ⟨C, seen, faithful_orders ok⟩

theorem simulation (thin : FiniteMenus D) (c : Channel D Bool) (read : LocalRule L) :
    ∃ (C : Programs ℕ) (E : Programs Unit),
      Described C ∧ Described E ∧ Funded (traders C) ∧
      Faithful (traders C) (bet (c.simulate Channel.zeroOne (watch L))) D ∧
      Faithful (traders E) (bet (c.simulate Channel.zeroOne (watch L))) D := by
  obtain ⟨C, seen, floor, same⟩ := funded_copy
    (c.simulate_read Channel.zeroOne (watch_read read)) (c.simulate_time _ (watch_early _)) thin
  obtain ⟨E, described, ok⟩ := risk_copy
    (c.simulate_read Channel.zeroOne (watch_read read).successes)
    (c.simulate_time _ (watch_early _).successes) thin
  refine ⟨C, E, seen, described, floor, faithful_orders same, ok.trans ?_⟩
  intro u P _
  rw [Channel.risk_sim, Channel.bet_sim, risk_iff]
  exact progress_iff L u (c.view Channel.zeroOne P)

theorem joint (thin : FiniteMenus D) (live : Live D) (many : (Many D).Infinite)
    (h : Analytic S) :
    ∃ (C : Programs ℕ) (E : Programs Unit),
      Described C ∧ Described E ∧ Funded (traders C) ∧
      region (traders C) D = S ∧ Faithful (traders C) (traders E) D := by
  obtain ⟨L, level, law⟩ := h.tree
  obtain ⟨c⟩ := bits_channel live many
  obtain ⟨C, E, a, b, low, f, g⟩ := simulation thin c level.read
  exact ⟨C, E, a, b, low, f.eq.trans ((c.bit_law L).trans (Set.ext law).symm),
    fun u P ok => (f u P ok).trans (g u P ok).symm⟩

theorem grid_hard (thin : FiniteMenus D) (live : Live D) (many : (Many D).Infinite) :
    ∃ (C : Programs ℕ) (E : Programs Unit) (z : ℕ × ℕ),
      Described C ∧ Described E ∧ Funded (traders C) ∧
      HardAt (traders C) D z ∧ HardAt (traders E) D z ∧
      Faithful (traders C) (traders E) D := by
  obtain ⟨c⟩ := bits_channel live many
  obtain ⟨L, level, yes, no⟩ := Comparison.obstruction
  obtain ⟨C, E, a, b, low, f, g⟩ := simulation thin c level.read
  have hard := c.bits_hard (T := bet (c.simulate Channel.zeroOne (watch L))) yes no
    (c.bet_sim _ _)
  exact ⟨C, E, _, a, b, low, f.transfer hard, g.transfer hard,
    fun u P ok => (f u P ok).trans (g u P ok).symm⟩

end Language

end Existence

end Rati.LogicalInduction.Compact
