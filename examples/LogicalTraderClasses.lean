/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfilePairs
import Rati.LogicalInduction.CompactProfileCode
import Rati.LogicalInduction.CompactProfileDetector

/-!
# Each subject is eventually quiet

One tape has a single true bit per row. Another has infinitely
many true bits in row zero. The first tape produces arbitrarily
late trades but satisfies the countable condition. Every finite
team disagrees with it as a test on some tape.
-/

namespace LogicalTraderClassesExamples

open Rati.LogicalInduction
open Compact Compact.Profile OpenFrontier

def scattered (k : ℕ) := decide (k.unpair.2 = 0)

def repeated (k : ℕ) := decide (k.unpair.1 = 0)

#guard (List.range 7).map scattered == [true, false, true, false, false, false, true]
#guard (List.range 7).map repeated == [true, true, false, false, true, false, false]
#guard tick 2 scattered 7
#guard !(tick 1 scattered 7)

theorem scattered_ok : scattered ∈ Rows := by
  intro i
  exact ⟨1, fun j le => by simp [scattered, Nat.ne_of_gt le]⟩

theorem scattered_forever (n : ℕ) : ∃ k ≥ n, ∃ i, tick i scattered k = true := by
  refine ⟨Nat.pair n 0 + 1, (Nat.left_le_pair ..).trans (Nat.le_succ _), n, ?_⟩
  simp [tick_pair, scattered]

theorem repeated_bad : repeated ∉ Rows := by
  intro quiet
  obtain ⟨n, stop⟩ := quiet 0
  have eq := stop n le_rfl
  simp [repeated] at eq

theorem separates :
    Protects bits bitPayoff rows (quote scattered) ∧
    ¬ Protects bits bitPayoff rows (quote repeated) := by
  rw [joint_rows _, joint_rows _, tape_quote, tape_quote]
  exact ⟨scattered_ok, repeated_bad⟩

theorem expressed :
    ∃ T : ℕ → Syntax.Code, (∀ i, Funded (T i).toTrader) ∧ Syntax.RepresentsAll T Rows :=
  Syntax.countable_iff.mp rows_class

theorem no_finite_code (n : ℕ) (T : Fin n → Syntax.Code) :
    ¬ Syntax.RepresentsAll T Rows := by
  intro ok
  obtain ⟨u, bad⟩ := no_finite (fun i => (T i).toTrader) (fun _ => Syntax.local_orders _)
  exact bad ((ok u).trans (by simpa only [tape_quote] using (joint_rows (quote u)).symm))

theorem no_smaller_code (n : ℕ) (T : Fin n → Syntax.Code) :
    ¬ Syntax.RepresentsAll T (PairRows (n+1)) :=
  fun represents => pairs_strict n (Syntax.team_iff.mpr ⟨T, represents⟩)

end LogicalTraderClassesExamples
