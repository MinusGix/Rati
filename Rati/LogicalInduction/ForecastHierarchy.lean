/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ForecastSeparation
import Rati.LogicalInduction.BitSimulation

/-!
# Separating every fixed polynomial tape clock

Allow arbitrary finite binary machines, a separate constant time factor
for each machine, and one common polynomial-time output decoder. Even if
that decoder may inspect the entire final tape, the resulting traders
miss an opportunity captured by a polynomial-time desk in the metered
language. The simulation is proved in this direction only.
-/

namespace Rati.LogicalInduction.Forecast

open BitCost

/-- The state at the time limit is decoded. A machine that halts early
remains in the same state until that limit. -/
def TapeDesk (p : Clock) (decode : Tape.Config → Orders) (F : Desk) : Prop :=
  ∃ (l : Tape.Table) (a : ℕ), ∀ w,
    decode ((Tape.step l)^[a * p.atSize w.length] (Tape.start w)) = F w

def tapeFamily (p : Clock) (decode : Tape.Config → Orders) : Family :=
  fun e w => decode (Tape.universal p e w)

theorem uniform_tape (p : Clock) {decode : Tape.Config → Orders} (hd : Fast decode) :
    Uniform (tapeFamily p decode) := hd.comp (Tape.fast_universal p)

theorem TapeDesk.represented {p : Clock} {decode : Tape.Config → Orders} {F : Desk}
    (h : TapeDesk p decode F) : ∃ e, tapeFamily p decode e = F := by
  obtain ⟨l, a, r⟩ := h
  exact ⟨Tape.index l a, funext fun w => by rw [tapeFamily, Tape.universal_index, r]⟩

theorem TapeDesk.fast {p : Clock} {decode : Tape.Config → Orders} {F : Desk}
    (h : TapeDesk p decode F) (hd : Fast decode) : Fast F := by
  obtain ⟨e, rfl⟩ := h.represented
  exact (uniform_tape p hd).atInputs (Fast.const e) Fast.id

/-- An operational hierarchy theorem. The separation holds for the
sets of exploitable histories. -/
theorem tape_separation (p : Clock) {decode : Tape.Config → Orders} (hd : Fast decode) :
    ∃ x : Path,
      (∀ F, TapeDesk p decode F → ¬ ExploitsStream (live x) payoff (fair x) (run F x)) ∧
      (∃ g : Word → Bool, Fast g ∧ ∀ n, g (past x n) = x n) ∧ ¬ Safe x := by
  obtain ⟨x, safe, win⟩ := separation (uniform_tape p hd)
  refine ⟨x, ?_, win⟩
  intro F hF
  obtain ⟨e, rfl⟩ := hF.represented
  exact safe e

end Rati.LogicalInduction.Forecast
