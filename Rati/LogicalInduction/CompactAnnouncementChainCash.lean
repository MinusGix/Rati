/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainPool

/-!
# Exact role of the reserve

A finite chain ends at a particular portfolio and world above
the target. Scaling the whole chain down slightly preserves that
strict gain. The saving finances a globally solvent expression
implementation even at the original cash stake.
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

theorem Move.offer (move : Move (W.atDay n) eval A B a b)
    (start : Solvent W eval n a) (sol : Solvent W eval n b) (ep : 0 < ε) :
    ∃ L, Bid Φ L ∧ (∀ p, Solvent W eval n (next (a + (ε, 0)) p (L p))) ∧
      ∀ p ∈ A, ∀ w ∈ W.atDay n, value (b + (ε, 0)) (eval w) ≤
        value (next (a + (ε, 0)) p (L p)) (eval w) := by
  obtain ⟨L, x, bid, expr, _, free, enough⟩ := move
  obtain ⟨y, run, full, bound⟩ := taper expr ep
  have mark p q w : value (next (a + (ε, 0)) p q) (eval w) =
      value (next a p q) (eval w) + ε := by
    rw [mark_next, mark_next, value_add, value_cash, add_right_comm]
  refine ⟨_, bid.scale run, fun p w hw => ?_, fun p hp w hw => ?_⟩
  · rw [mark, mark_scale]
    obtain ⟨nn, one, cost⟩ := bound p
    have before := mul_nonneg (sub_nonneg.mpr one) (start w hw)
    have after := mul_nonneg nn ((sol w hw).trans (enough p w hw))
    linarith only [before, after, cost]
  simp only [mark, full p (free p hp), one_smul, value_add, value_cash]
  linarith only [enough p w hw, free p hp]

theorem Path.within (path : Path W eval E n a) (works : Implements W eval D E n)
    (start : Solvent W eval n a) (pos : 0 < ε) :
    ∃ k, Within W eval D k n (a + (ε, 0)) := by
  induction path with
  | @last i a b sol cheap hit =>
    obtain ⟨w, hw, high⟩ := hit
    obtain ⟨L, bid, low, good⟩ := (works i le_rfl a b cheap).offer start sol pos
    refine ⟨1, ?_⟩
    rw [Within]
    refine ⟨L, bid, low, fun p hp => .inl ⟨w, hw, ?_⟩⟩
    apply lt_of_lt_of_le _ (good p hp w hw)
    rw [value_add, value_cash]
    exact high.trans (lt_add_of_pos_right _ pos)
  | @next i a b sol cheap _ ih =>
    have late : Implements W eval D E (i + 1) := fun j le => works j ((Nat.le_succ _).trans le)
    obtain ⟨k, hit⟩ := ih late (sol.later (Nat.le_succ _))
    obtain ⟨L, bid, low, good⟩ := (works i le_rfl a b cheap).offer start sol pos
    refine ⟨k+1, ?_⟩
    rw [Within]
    exact ⟨L, bid, low, fun p hp =>
      .inr (hit.more fun w hw => good p hp w (W.anti (Nat.le_succ _) hw))⟩

theorem Path.shrink (path : Path W eval D n a) :
    ∃ t : ℚ, 0 < t ∧ t < 1 ∧ Path W eval D n (t • a) := by
  induction path with
  | @last i a b sol cheap hit =>
    obtain ⟨w, hw, gt⟩ := hit
    let y := value b (eval w)
    let t := (y⁻¹ + 1)/2
    have yp := zero_lt_one.trans gt
    have lt : y⁻¹ < 1 := inv_lt_one_of_one_lt₀ gt
    have tp : 0 < t := half_pos (add_pos (inv_pos.mpr yp) one_pos)
    have high : 1 < t * y := by
      rw [← div_lt_iff₀ yp, one_div]
      unfold t
      linarith only [lt]
    refine ⟨t, tp, by unfold t; linarith only [lt], .last (b := t • b) ?_ ?_ ⟨w, hw, ?_⟩⟩
    · intro v hv
      rw [value_scale]
      exact mul_nonneg tp.le (sol v hv)
    · intro p hp
      rw [value_scale, value_scale]
      exact mul_le_mul_of_nonneg_left (cheap p hp) tp.le
    rw [value_scale]
    exact high
  | @next i a b sol cheap _ ih =>
    obtain ⟨t, tp, lt, later⟩ := ih
    refine ⟨t, tp, lt, .next ?_ ?_ later⟩
    · intro w hw
      rw [value_scale]
      exact mul_nonneg tp.le (sol w hw)
    intro p hp
    rw [value_scale, value_scale]
    exact mul_le_mul_of_nonneg_left (cheap p hp) tp.le

theorem Path.cheaper (pos : 0 < c) (path : Path W eval D n (c, 0)) :
    ∃ d : ℚ, 0 < d ∧ d < c ∧ Path W eval D n (d, 0) := by
  obtain ⟨t, tp, lt, hit⟩ := path.shrink
  exact ⟨t*c, mul_pos tp pos, mul_lt_of_lt_one_left pos lt,
    by simpa only [Prod.smul_mk, smul_eq_mul, smul_zero] using hit⟩

theorem Path.realize (path : Path W eval E n (c, 0)) (works : Implements W eval D E n)
    (pos : 0 < c) : ∃ k, Within W eval D k n (c, 0) := by
  obtain ⟨d, dp, lt, cheap⟩ := path.cheaper pos
  obtain ⟨k, hit⟩ := cheap.within works (fun _ _ => by simpa using dp.le) (sub_pos.mpr lt)
  exact ⟨k, by simpa only [Prod.mk_add_mk, add_zero, show d+(c-d) = c by ring] using hit⟩

end Chain

end Announcement

end Rati.LogicalInduction.Compact
