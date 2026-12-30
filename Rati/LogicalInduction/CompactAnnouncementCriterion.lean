/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementSelect
import Rati.LogicalInduction.CompactAnnouncementPlay

/-!
# The adaptive price game on arbitrary rational menus

A positive tail stake must admit a defense against announced
expression orders. This is equivalent to protection for every
countable adaptive family. If it fails, one funded transcript
policy defeats all permitted histories. No closure, countability,
boundedness, settlement rate or surviving world is required.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

open Universal (blockRisk blockRisk_pos)
open Game (Reaches capital)

theorem target (h : Wins W eval D i (blockRisk i / ((i : ℚ) + 1), 0)) :
    ∃ z, Script z ∧ Delayed i z ∧ Reaches W eval D i z := by
  let d : ℚ := (i : ℚ) + 1
  have pos : 0 < d := by unfold d; positivity
  have bpos : 0 < blockRisk (R := ℚ) i := blockRisk_pos _
  obtain ⟨z, script, idle, low, high⟩ := h.playable
  let y : Strategy Φ := fun P t => d • z P t
  have eq (P t w) : d * capital eval (blockRisk i / d, 0) z P t w =
      blockRisk i + worldProfit P eval (y P) w t := by
    dsimp only [capital, y]
    rw [worldProfit_smul, value_cash, mul_add, mul_div_cancel₀ _ pos.ne']
  refine ⟨y, script.scale d, fun P j early => ?_, fun P t w hw => ?_, fun P fit => ?_⟩
  · simp [y, idle P j early]
  · rw [← eq]
    apply mul_nonneg pos.le
    rcases lt_or_ge t i with early | late
    · rw [capital, Universal.quiet (idle P) early, add_zero, value_cash]
      exact (div_pos bpos pos).le
    exact low P t late w hw
  obtain ⟨t, late, w, hw, hit⟩ := high P fit
  refine ⟨t, late, w, hw, ?_⟩
  rw [← eq]
  exact lt_mul_of_one_lt_right pos hit

theorem attack (bad : ¬ Viable W eval D) :
    ∃ z, Script z ∧ Funded W eval z ∧ Defeats W eval D z := by
  by_cases filled : ∀ i, (D i).Nonempty
  case neg =>
    exact ⟨_, Script.zero, fun _ _ _ _ => by simp [worldProfit, dayProfit],
      fun P fit => (filled fun i => ⟨P i, fit i⟩).elim⟩
  by_cases cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ
  case neg =>
    obtain ⟨s, low, high⟩ := Panel.unbounded (D := D) cap
    refine ⟨_, Script.expr s, low, fun P fit B => ?_⟩
    obtain ⟨_, goal⟩ := high B
    obtain ⟨i, _, hit⟩ := goal P fit
    exact ⟨i, hit⟩
  have each (i : ℕ) : ∃ z, Script z ∧ Delayed i z ∧ Reaches W eval D i z :=
    target (of_not_not fun no => bad
      ⟨filled, cap, _, _, div_pos (blockRisk_pos _) (by positivity), no⟩)
  choose f script late reach using each
  exact ⟨_, Script.launch script, Game.launch_all late reach⟩

def Answers (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∀ t : Tree Φ, Funded W eval (Policy.ofTranscript t).toTrader →
    ∃ P, Panel.Fits D P ∧ ¬ ExploitsStream W eval P ((Policy.ofTranscript t).toTrader P)

theorem transcript_attack (bad : ¬ Viable W eval D) :
    ∃ t : Tree Φ, Funded W eval (Policy.ofTranscript t).toTrader ∧
      Defeats W eval D (Policy.ofTranscript t).toTrader := by
  obtain ⟨z, run, low, high⟩ := attack bad
  obtain ⟨t, rfl⟩ := script_iff.mp run
  exact ⟨t, low, high⟩

theorem answers (ok : Panel.Joint W eval D) : Answers W eval D := by
  intro t _
  obtain ⟨P, fit, safe⟩ := ok fun _ => Policy.ofTranscript t
  exact ⟨P, fit, protects_iff.mp safe 0⟩

theorem answers_iff : Answers W eval D ↔ Viable W eval D := by
  refine ⟨fun h => ?_, fun h => answers h.joint⟩
  by_contra bad
  obtain ⟨t, low, high⟩ := transcript_attack bad
  obtain ⟨P, fit, safe⟩ := h t low
  exact safe ⟨⟨1, low P⟩, high P fit⟩

theorem joint_iff : Panel.Joint W eval D ↔ Viable W eval D :=
  ⟨fun h => answers_iff.mp (answers h), Viable.joint⟩

theorem selects_iff [Nonempty (C → V)] :
    Panel.Selects C V W eval D ↔ Viable W eval D :=
  ⟨fun h => joint_iff.mp h.joint, Viable.select⟩

theorem defeat_iff :
    (∃ t : Tree Φ, Funded W eval (Policy.ofTranscript t).toTrader ∧
      Defeats W eval D (Policy.ofTranscript t).toTrader) ↔ ¬ Viable W eval D := by
  refine ⟨?_, transcript_attack⟩
  rintro ⟨t, low, high⟩ ok
  obtain ⟨P, fit, safe⟩ := answers_iff.mpr ok t low
  exact safe ⟨⟨1, low P⟩, high P fit⟩

theorem criterion [Nonempty (C → V)] :
    (Answers W eval D ↔ Viable W eval D) ∧
    (Panel.Joint W eval D ↔ Viable W eval D) ∧
    (Panel.Selects C V W eval D ↔ Viable W eval D) ∧
    ((∃ t : Tree Φ, Funded W eval (Policy.ofTranscript t).toTrader ∧
      Defeats W eval D (Policy.ofTranscript t).toTrader) ↔ ¬ Viable W eval D) :=
  ⟨answers_iff, joint_iff, selects_iff, defeat_iff⟩

end Announcement

end Rati.LogicalInduction.Compact
