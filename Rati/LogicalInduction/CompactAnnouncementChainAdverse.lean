/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainMoving

/-!
# Charging a fixed schedule nearly its worst cost

At each date pick an allowed row at least as expensive as a reference
row. Either the cost is within a summable error of every alternative
or it forces a large loss in one live world. Exploitation of the selected
market therefore implies the first alternative on a tail. The menus
can be nonconvex, unbounded and different on every date.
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

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

variable {T : Trader Φ ℚ}

theorem expensive {X : Type*} {A : Set X} {x : X} (hp : x ∈ A) (f : X → ℚ)
    (pos : 0 < ε) (M : ℚ) :
    ∃ y ∈ A, f x ≤ f y ∧ ((∀ z ∈ A, f z ≤ f y + ε) ∨ M ≤ f y) := by
  have steps (i : ℕ) :
      ∃ y ∈ A, f x ≤ f y ∧ ((∀ z ∈ A, f z ≤ f y + ε) ∨ f x + (i : ℚ) * ε ≤ f y) := by
    induction i with
    | zero => exact ⟨x, hp, le_rfl, .inr (by simp)⟩
    | succ i ih =>
      obtain ⟨y, hy, le, h⟩ := ih
      by_cases top : ∀ z ∈ A, f z ≤ f y + ε
      · exact ⟨y, hy, le, .inl top⟩
      have big := h.resolve_left top
      push Not at top
      obtain ⟨z, hz, more⟩ := top
      exact ⟨z, hz, by linarith only [le, pos, more], .inr (by
        push_cast
        linarith only [big, more])⟩
  obtain ⟨i, high⟩ := exists_nat_gt ((M - f x) / ε)
  obtain ⟨y, hy, le, h⟩ := steps i
  exact ⟨y, hy, le, h.imp_right (fun he => by linarith only [(div_lt_iff₀ pos).mp high, he])⟩

def Worst (D : ℕ → Set (Φ → ℚ)) (P : Market Φ ℚ) (T : Trader Φ ℚ) (i : ℕ) :=
  ∀ p ∈ D i, Universal.value p (T i) ≤ Universal.value (P i) (T i) + blockRisk i

theorem adverse (full : ∀ i, (D i).Nonempty) (W : WorldStream World) (eval : World → Φ → ℚ)
    (T : Trader Φ ℚ) :
    ∃ P, Panel.Fits D P ∧ (BoundedBelowStream W eval P T →
      ∃ n, ∀ i ≥ n, (W.atDay i).Nonempty → Worst D P T i) := by
  choose Q fit using full
  let f i p := Universal.value p (T i)
  have pick i : ∃ p ∈ D i, f i (Q i) ≤ f i p ∧ ((W.atDay i).Nonempty →
      (∀ r ∈ D i, f i r ≤ f i p + blockRisk i) ∨
      ∃ w ∈ W.atDay i, worldProfit Q eval T w i + f i (Q i) + (i : ℚ) ≤ f i p) := by
    by_cases live : (W.atDay i).Nonempty
    case neg => exact ⟨_, fit i, le_rfl, fun h => (live h).elim⟩
    obtain ⟨w, hw⟩ := live
    obtain ⟨p, hp, le, h⟩ := expensive (fit i) (f i) (blockRisk_pos i)
      (worldProfit Q eval T w i + f i (Q i) + (i : ℚ))
    exact ⟨p, hp, le, fun _ => h.imp_right (fun high => ⟨w, hw, high⟩)⟩
  choose P allowed more step using pick
  refine ⟨P, allowed, ?_⟩
  rintro ⟨B, low⟩
  obtain ⟨n, large⟩ := exists_nat_gt B
  refine ⟨n, fun i le hw => (step i hw).resolve_right ?_⟩
  rintro ⟨w, live, high⟩
  have earlier : (∑ j ∈ range i, dayProfit P eval T w j) ≤
      ∑ j ∈ range i, dayProfit Q eval T w j := by
    refine sum_le_sum fun j _ => ?_
    rw [dayProfit, dayProfit, Universal.profit_value, Universal.profit_value]
    exact sub_le_sub_left (more j) _
  have lo := low i w live
  have gt := large.trans_le (show (n : ℚ) ≤ i by exact_mod_cast le)
  unfold f at high
  rw [worldProfit, sum_range_succ, dayProfit, Universal.profit_value] at high lo
  linarith only [lo, earlier, high, gt]

end Chain

end Announcement

end Rati.LogicalInduction.Compact
