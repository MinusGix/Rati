/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainOrders

/-!
# One reserve protects all future purchases

At an expensive out-of-menu quote execute the trade only in part.
Scale every dependent later trade by the same factor. This keeps
the unused fraction of the initial solvent position intact.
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

def Fund (W : WorldStream World) (eval : World → Φ → ℚ) (n : ℕ)
    (a : Gamble Φ ℚ) (ε : ℚ) (z : Strategy Φ) :=
  ∀ P, ∀ t ≥ n, ∀ w ∈ W.atDay t, -ε ≤ capital eval a z P t w

def Reach (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) (z : Strategy Φ) :=
  ∃ t ≥ n, ∃ w ∈ W.atDay t, ∀ P, Panel.Fits D P → 1 < capital eval a z P t w

def Run (W : WorldStream World) (eval : World → Φ → ℚ) (D E : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) (ε : ℚ) :=
  ∃ z, Scheduled D E z ∧ Delayed n z ∧ Fund W eval n a ε z ∧ Reach W eval D n a z

theorem mark_prepend (eval : World → Φ → ℚ) (a : Gamble Φ ℚ) (P : Market Φ ℚ)
    (y : (Φ → ℚ) → ℚ) (L : Request Φ) (z : Strategy Φ) (le : n ≤ i) (w : World) :
    capital eval a (prepend n y L z) P i w =
      (1 - y (P n)) * value a (eval w) +
      y (P n) * (value (next a (P n) (L (P n))) (eval w) + worldProfit P eval (z P) w i) := by
  rw [prepend, play_value _ _ le, capital, mark_scale, worldProfit_smul]
  ring

theorem extend (ep : 0 < ε) (sol : Solvent W eval n b) (idle : Delayed (n + 1) z)
    (low : Fund W eval (n + 1) b ε z) : Fund W eval n b ε z := by
  intro P t le w hw
  rcases le.eq_or_lt with rfl | lt
  · rw [capital, Universal.quiet (idle P) (Nat.lt_succ_self _), add_zero]
    exact (neg_nonpos.mpr ep.le).trans (sol w hw)
  exact low P t lt w hw

theorem Move.supply (move : Move (W.atDay n) eval A B a b)
    (start : Solvent W eval n a) (pos : 0 < ε) (low : Fund W eval n b (ε / 2) z) :
    ∃ y L, Scalar Φ y ∧ Bid Φ L ∧ Fixed B L ∧ (∀ p ∈ A, y p = 1) ∧
      Fund W eval n a ε (prepend n y L z) ∧
      ∀ P, P n ∈ A → ∀ t ≥ n, ∀ w ∈ W.atDay t,
        capital eval b z P t w ≤ capital eval a (prepend n y L z) P t w := by
  obtain ⟨L, x, bid, expr, fix, free, enough⟩ := move
  obtain ⟨y, run, full, bound⟩ := taper expr (half_pos pos)
  have on p hp := full p (free p hp)
  refine ⟨y, L, run, bid, fix, on, fun P t le w hw => ?_, fun P fit t le w hw => ?_⟩
  · obtain ⟨nn, one, cost⟩ := bound (P n)
    have live := W.anti le hw
    have before := mul_nonneg (sub_nonneg.mpr one) (start w live)
    have future := low P t le w hw
    rw [capital] at future
    rw [mark_prepend eval a P y L z le w]
    have gain := add_le_add (enough (P n) w live) (le_refl (worldProfit P eval (z P) w t))
    have combined := mul_le_mul_of_nonneg_left (future.trans gain) nn
    linarith only [before, cost, combined, mul_le_of_le_one_left (half_pos pos).le one]
  rw [mark_prepend eval a P y L z le w, on _ fit, sub_self, zero_mul, zero_add, one_mul, capital]
  linarith only [enough (P n) w (W.anti le hw), free (P n) fit]

theorem Move.run (move : Move (W.atDay n) eval (D n) (E n) a b)
    (start : Solvent W eval n a) (pos : 0 < ε) (ok : Scheduled D E z)
    (idle : Delayed (n + 1) z) (low : Fund W eval n b (ε / 2) z)
    (hit : Reach W eval D n b z) : Run W eval D E n a ε := by
  obtain ⟨_, _, run, bid, fix, on, bound, high⟩ := move.supply start pos low
  obtain ⟨t, le, w, hw, hit⟩ := hit
  exact ⟨_, ok.prepend idle run on bid fix, quiet idle, bound, t, le, w, hw, fun P fit =>
    (hit P fit).trans_le (high P (fit n) t le w hw)⟩

theorem Path.run (path : Path W eval E n a) (works : Implements W eval D E n)
    (start : Solvent W eval n a) (pos : 0 < ε) : Run W eval D E n a ε := by
  induction path generalizing ε with
  | @last i a b sol cheap hit =>
    obtain ⟨w, hw, high⟩ := hit
    apply (works i le_rfl a b cheap).run start pos Scheduled.zero (fun _ _ _ => rfl)
    · intro P t le v hv
      rw [capital]
      simpa only [worldProfit, dayProfit, portfolioProfit_zero, sum_const_zero, add_zero]
        using (neg_nonpos.mpr (half_pos pos).le).trans (sol v (W.anti le hv))
    exact ⟨i, le_rfl, w, hw, fun P _ => by simpa [capital, worldProfit, dayProfit] using high⟩
  | @next i a b sol cheap _ ih =>
    have late : Implements W eval D E (i + 1) := fun j le => works j ((Nat.le_succ _).trans le)
    obtain ⟨z, ready, idle, low, t, le, w, hw, hit⟩ :=
      ih late (sol.later (Nat.le_succ _)) (half_pos pos)
    exact (works i le_rfl a b cheap).run start pos ready idle (extend (half_pos pos) sol idle low)
      ⟨t, (Nat.le_succ _).trans le, w, hw, hit⟩

end Chain

end Announcement

end Rati.LogicalInduction.Compact
