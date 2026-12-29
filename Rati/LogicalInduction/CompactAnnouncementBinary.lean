/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementUniform
import Rati.LogicalInduction.CompactAnnouncementCriterion

/-!
# A smaller test class with a stronger conclusion

A single funded strategy with finite binary decisions each day
suffices to refute joint protection. It can force every gain by
a deadline. A one-date portfolio with no upper bound is handled
separately because the set of witness worlds can be unbounded.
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

open Game.Replay (Request request)

variable {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ}

variable {T : Finset World} {B : Finset (Gamble Φ ℚ)} {k l : ℕ}
  {X Y : ℕ → Gamble Φ ℚ → Prop}

open Game (capital launch_pay launch_total)
open Universal (blockRisk blockRisk_pos)

variable {f : Family Φ}

theorem uncontrolled (bad : ¬ FiniteUpside (W.atDay i) eval Set.univ) :
    ∃ z, Program z ∧ Funded W eval z ∧ Forces W eval D z := by
  unfold FiniteUpside at bad
  push Not at bad
  obtain ⟨q, _, b, floor, high⟩ := bad
  let den p := max 1 (Universal.value p q - b)
  let L : Request Φ := fun p => (1 / den p) • q
  have bid : Bid Φ L := (Bid.fixed q).scale ((Scalar.cost q).sub (.const b)).safeInv
  let plan : (Φ → ℚ) → Strategy Φ := fun _ _ _ => 0
  obtain ⟨run, off⟩ := program_play (n := i) (plan := plan) bid (fun _ _ _ _ => rfl)
    (fun _ _ => .zero _)
  have pos (p) : 0 < den p := zero_lt_one.trans_le (le_max_left ..)
  have pay (P) t (le : i ≤ t) (w : World) :
      worldProfit P eval (play i L plan P) w t =
        (Universal.value (eval w) q - Universal.value (P i) q) / den (P i) := by
    have eq := play_value (eval := eval) (L := L) (plan := plan) (0, 0) P le w
    simpa [capital, mark_next, Universal.value_smul, L, plan, worldProfit, dayProfit,
      one_div, inv_mul_eq_div, sub_div] using eq
  refine ⟨_, run, fun P t w hw => ?_, fun A => ⟨i+1, fun P _ => ?_⟩⟩
  · rcases lt_or_ge t i with lt | le
    · rw [Universal.quiet (off P) lt]
      norm_num
    rw [pay P t le, le_div_iff₀ (pos _)]
    unfold den
    linarith only [floor w (W.anti le hw), le_max_right (1 : ℚ) (Universal.value (P i) q - b)]
  obtain ⟨w, hw, hi⟩ := high (A * den (P i) + Universal.value (P i) q)
  refine ⟨i, Nat.lt_succ_self _, w, hw, ?_⟩
  rw [pay P i le_rfl, lt_div_iff₀ (pos _)]
  linarith only [hi]

theorem program_attack (bad : ¬ Viable W eval D) :
    ∃ z, Program z ∧ Funded W eval z ∧ Forces W eval D z := by
  by_cases cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ
  · obtain ⟨z, run, low, hit⟩ := listed_attack cap bad
    exact ⟨z, run, low, hit.forces⟩
  obtain ⟨i, fail⟩ := not_forall.mp cap
  exact uncontrolled fail

def Separate (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∀ z, Program z → Funded W eval z → ∃ P, Panel.Fits D P ∧ ¬ ExploitsStream W eval P (z P)

theorem separate_iff : Separate W eval D ↔ Viable W eval D := by
  constructor
  · intro ans
    by_contra bad
    obtain ⟨z, run, low, hit⟩ := program_attack bad
    obtain ⟨P, fit, safe⟩ := ans z run low
    exact safe ⟨⟨1, low P⟩, hit.defeats P fit⟩
  intro ok z run low
  obtain ⟨t, rfl⟩ := script_iff.mp run.script
  exact answers_iff.mpr ok t low

theorem binary_iff : Panel.Joint W eval D ↔ Separate W eval D :=
  joint_iff.trans separate_iff.symm

theorem deadline_iff :
    (∃ z, Program z ∧ Funded W eval z ∧ Forces W eval D z) ↔ ¬ Panel.Joint W eval D := by
  rw [joint_iff]
  refine ⟨?_, program_attack⟩
  rintro ⟨z, run, low, hit⟩ ok
  obtain ⟨P, fit, safe⟩ := separate_iff.mpr ok z run low
  exact safe ⟨⟨1, low P⟩, hit.defeats P fit⟩

theorem lists_iff (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ) :
    (∃ z, Program z ∧ Funded W eval z ∧ Lists W eval D z) ↔ ¬ Panel.Joint W eval D :=
  ⟨fun ⟨z, run, low, hit⟩ => deadline_iff.mp ⟨z, run, low, hit.forces⟩,
    fun bad => listed_attack cap (mt joint_iff.mpr bad)⟩

end Announcement

end Rati.LogicalInduction.Compact
