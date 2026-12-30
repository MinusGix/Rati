/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGamePick
import Rati.LogicalInduction.CompactGameLaunch

/-!
# The exact price game for causal traders

The full-information game does not require any topological
hypothesis on the permitted rows. A single funded causal trader
suffices whenever some countable family cannot be protected.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

open Universal (blockRisk blockRisk_pos)

theorem target_of_pick (access : ∀ j ≥ n, CanPick mode (D j))
    (win : Wins W eval D n (blockRisk i / ((i : ℚ) + 1), 0)) (le : i ≤ n) :
    ∃ z, Legal mode z ∧ Delayed i z ∧ Reaches W eval D i z := by
  let d : ℚ := (i : ℚ) + 1
  have pos : 0 < d := by unfold d; positivity
  have bpos : 0 < blockRisk (R := ℚ) i := blockRisk_pos _
  have sol : Solvent W eval n (blockRisk i / d, 0) :=
    fun _ _ => by rw [value_cash]; exact (div_pos bpos pos).le
  obtain ⟨z, legal, idle, low, high⟩ := win.observe access sol
  let y : Strategy Φ := fun P t => d • z P t
  have eq (P t w) : d * capital eval (blockRisk i / d, 0) z P t w =
      blockRisk i + worldProfit P eval (y P) w t := by
    dsimp only [capital, y]
    rw [worldProfit_smul, value_cash, mul_add, mul_div_cancel₀ _ pos.ne']
  refine ⟨y, legal.mul d, fun P j early => ?_, fun P t w hw => ?_, fun P fit => ?_⟩
  · simp [y, idle P j (early.trans_le le)]
  · rw [← eq]
    apply mul_nonneg pos.le
    rcases lt_or_ge t n with early | late
    · rw [capital, Universal.quiet (idle P) early, add_zero, value_cash]
      exact (div_pos bpos pos).le
    exact low P trivial t late w hw
  obtain ⟨t, late, w, hw, hit⟩ := high P fit trivial
  refine ⟨t, le.trans late, w, hw, ?_⟩
  rw [← eq]
  exact lt_mul_of_one_lt_right pos hit

theorem attack_of_pick (access : ∀ᶠ i in Filter.atTop, CanPick mode (D i))
    (bad : ¬ Viable W eval D) :
    ∃ z, Legal mode z ∧ Funded W eval z ∧ Defeats W eval D z := by
  by_cases filled : ∀ i, (D i).Nonempty
  case neg =>
    exact ⟨_, Legal.zero, fun _ _ _ _ => by simp [worldProfit, dayProfit],
      fun P fit => (filled fun i => ⟨P i, fit i⟩).elim⟩
  by_cases cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ
  case neg =>
    obtain ⟨s, low, high⟩ := Panel.unbounded (D := D) cap
    refine ⟨_, expression s, low, fun P fit B => ?_⟩
    obtain ⟨_, goal⟩ := high B
    obtain ⟨i, _, hit⟩ := goal P fit
    exact ⟨i, hit⟩
  obtain ⟨m, ready⟩ := Filter.eventually_atTop.mp access
  have each (i : ℕ) : ∃ z, Legal mode z ∧ Delayed i z ∧ Reaches W eval D i z := by
    apply target_of_pick (n := max m i) (fun j le => ready j ((le_max_left ..).trans le))
      _ (le_max_right ..)
    exact of_not_not fun no => bad ⟨filled, cap, _, _, div_pos (blockRisk_pos _) (by positivity),
      no⟩
  choose f legal late reach using each
  exact ⟨_, launch_legal legal, launch_all late reach⟩

theorem full_attack (bad : ¬ Viable W eval D) :
    ∃ z, IsCausal z ∧ Funded W eval z ∧ Defeats W eval D z := by
  obtain ⟨z, run, wins⟩ := attack_of_pick (Filter.Eventually.of_forall fun _ => can_pick _) bad
  exact ⟨z, run.causal, wins⟩

theorem answers_iff : Answers .full W eval D ↔ Viable W eval D := by
  refine ⟨fun ok => ?_, fun ok => ok.causal.answers⟩
  by_contra bad
  obtain ⟨z, act, fund, high⟩ := full_attack bad
  exact ok.reject ⟨act, False.elim, fun _ _ _ _ lim => lim.1.elim⟩ fund high

theorem causal_exact : Causal W eval D ↔ Viable W eval D :=
  ⟨fun ok => answers_iff.mp ok.answers, Viable.causal⟩

theorem selects_exact [Nonempty (C → V)] :
    Selects C V W eval D ↔ Viable W eval D :=
  ⟨fun ok => causal_exact.mp ok.causal, fun ok _ => ok.choose⟩

theorem defeat_iff : (∃ z, IsCausal z ∧ Funded W eval z ∧ Defeats W eval D z) ↔
    ¬ Viable W eval D :=
  ⟨fun ⟨_, act, fund, high⟩ ok =>
    (answers_iff.mpr ok).reject ⟨act, False.elim, fun _ _ _ _ lim => lim.1.elim⟩ fund high,
    full_attack⟩

end Game

end Rati.LogicalInduction.Compact
