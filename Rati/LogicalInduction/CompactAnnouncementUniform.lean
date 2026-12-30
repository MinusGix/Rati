/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementDeadline
import Rati.LogicalInduction.CompactAnnouncementCompress

/-!
# Forcing arbitrary gains by common deadlines

A positive stake that survives all finite certificates supplies a
defense. In the other direction, scale one finite account for each
gain and pool them. Even the witnesses for a given gain come from
one finite list fixed before any prices are known.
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

def Forces (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (z : Strategy Φ) :=
  ∀ A : ℚ, ∃ N : ℕ, ∀ P, Panel.Fits D P →
    ∃ t < N, ∃ w ∈ W.atDay t, A < worldProfit P eval (z P) w t

def Lists (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (z : Strategy Φ) :=
  ∀ A : ℚ, ∃ (N : ℕ) (U : Finset World), ∀ P, Panel.Fits D P →
    ∃ t < N, ∃ w ∈ U, w ∈ W.atDay t ∧ A < worldProfit P eval (z P) w t

theorem Lists.forces (h : Lists W eval D z) : Forces W eval D z := by
  intro A
  obtain ⟨N, _, works⟩ := h A
  refine ⟨N, fun P fit => ?_⟩
  obtain ⟨t, lt, w, _, hw, high⟩ := works P fit
  exact ⟨t, lt, w, hw, high⟩

theorem Forces.defeats (h : Forces W eval D z) : Defeats W eval D z := by
  intro P fit A
  obtain ⟨_, works⟩ := h A
  obtain ⟨t, _, goal⟩ := works P fit
  exact ⟨t, goal⟩

def Account (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (i : ℕ) (z : Strategy Φ) :=
  (∀ P t, ∀ w ∈ W.atDay t, 0 ≤ blockRisk i + worldProfit P eval (z P) w t) ∧
    ∃ (N : ℕ) (U : Finset World), ∀ P, Panel.Fits D P →
      ∃ t ≥ i, t < N ∧ ∃ w ∈ U, w ∈ W.atDay t ∧
        (i : ℚ) + 1 < blockRisk i + worldProfit P eval (z P) w t

theorem account (h : ByTime W eval D k i (blockRisk i / ((i : ℚ) + 1), 0)) :
    ∃ z, Program z ∧ Delayed i z ∧ Account W eval D i z := by
  let d : ℚ := (i : ℚ) + 1
  have pos : 0 < d := by unfold d; positivity
  obtain ⟨z, U, run, idle, _, low, high⟩ := h
  let y : Strategy Φ := fun P t => d • z P t
  have eq (P t w) : d * capital eval (blockRisk i / d, 0) z P t w =
      blockRisk i + worldProfit P eval (y P) w t := by
    dsimp only [capital, y]
    rw [worldProfit_smul, value_cash, mul_add, mul_div_cancel₀ _ pos.ne']
  refine ⟨y, run.scale d, fun P j early => ?_, fun P t w hw => ?_,
    i + k, U, fun P fit => ?_⟩
  · simp [y, idle P j early]
  · rw [← eq]
    apply mul_nonneg pos.le
    rcases lt_or_ge t i with early | late
    · rw [capital, Universal.quiet (idle P) early, add_zero, value_cash]
      exact (div_pos (blockRisk_pos _) pos).le
    exact low P t late w hw
  obtain ⟨t, late, lt, w, mem, hw, hit⟩ := high P fit
  refine ⟨t, late, lt, w, mem, hw, ?_⟩
  rw [← eq]
  exact lt_mul_of_one_lt_right pos hit

theorem pool_lists (late : ∀ i, Delayed i (f i)) (reach : ∀ i, Account W eval D i (f i)) :
    Funded W eval (Game.launch f) ∧ Lists W eval D (Game.launch f) := by
  constructor
  · exact fun P n w hw => neg_le_iff_add_nonneg'.mpr
      ((sum_nonneg fun i _ => (reach i).1 P n w hw).trans (launch_total late eval P n w))
  intro A
  obtain ⟨i, big⟩ := exists_nat_gt A
  obtain ⟨N, U, works⟩ := (reach i).2
  refine ⟨N, U, fun P fit => ?_⟩
  obtain ⟨n, le, lt, w, mem, hw, hi⟩ := works P fit
  have result := hi.trans_le ((single_le_sum
    (fun k _ => (reach k).1 P n w hw) (mem_range.mpr (Nat.lt_succ_of_le le))).trans
      (launch_total late eval P n w))
  exact ⟨n, lt, w, mem, hw, by linarith only [big, result]⟩

theorem listed_attack (cap : ∀ i, FiniteUpside (W.atDay i) eval Set.univ)
    (bad : ¬ Viable W eval D) :
    ∃ z, Program z ∧ Funded W eval z ∧ Lists W eval D z := by
  by_cases full : ∀ i, (D i).Nonempty
  case neg =>
    exact ⟨_, Program.zero, fun _ _ _ _ => by simp [worldProfit, dayProfit],
      fun _ => ⟨0, ∅, fun P fit => (full fun i => ⟨P i, fit i⟩).elim⟩⟩
  have each (i : ℕ) : ∃ z, Program z ∧ Delayed i z ∧ Account W eval D i z := by
    by_contra none
    refine bad (viable_iff_certificate.mpr ⟨full, cap, i, blockRisk i / ((i:ℚ) + 1),
      div_pos (blockRisk_pos _) (by positivity), fun k hit => ?_⟩)
    exact none (account hit.program)
  choose f run idle good using each
  exact ⟨_, Program.launch run, pool_lists idle good⟩

end Announcement

end Rati.LogicalInduction.Compact
