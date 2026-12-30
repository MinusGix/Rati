/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementCoverageCut
import Rati.LogicalInduction.CompactAnnouncementUnitCriterion

/-!
# Exact laws in a language of unbounded observations

A law is a portfolio with constant payoff across the live worlds.
The quoted error on each finite list of laws must be made small
even after multiplication by an arbitrary expression in the prices.
Otherwise a trader earns a positive amount uniformly, with no risk.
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

namespace Laws

open Game.Replay (Request)
open UnitStake (Floor limited has_floor)
open Mixtures (gain ClearsRisk AlmostOne)

variable {A : Set (Φ → ℚ)} {F : Finset Φ} {T : Finset (Portfolio Φ ℚ)}
  {q : Portfolio Φ ℚ} {L : Request Φ} {x : (Φ → ℚ) → ℚ}

def Known (s : Set World) (eval : World → Φ → ℚ) (q : Portfolio Φ ℚ) :=
  ∀ v ∈ s, ∀ w ∈ s, Universal.value (eval v) q = Universal.value (eval w) q

def Prices (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ T : Finset (Portfolio Φ ℚ), (∀ q ∈ T, Known s eval q) →
    ∀ x, Scalar Φ x → ∀ ε : ℚ, 0 < ε → ∃ p ∈ A, ∀ q ∈ T, ∀ w ∈ s,
      |x p * (Universal.value (eval w) q - Universal.value p q)| ≤ ε

theorem Prices.full (ok : Prices s eval A) : A.Nonempty := by
  obtain ⟨p, hp, _⟩ := ok ∅ (by simp) _ (.const 1) 1 one_pos
  exact ⟨p, hp⟩

theorem penalty {w : World} (hw : w ∈ s) (laws : ∀ q ∈ T, Known s eval q) (expr : Scalar Φ x) :
    ∃ L, Bid Φ L ∧ ∀ p, ∀ u ∈ s, gain L p (eval u) =
      ∑ q ∈ T, (x p * (Universal.value (eval w) q - Universal.value p q)) ^ 2 := by
  let h (q : Portfolio Φ ℚ) p := x p * x p * (Universal.value (eval w) q - Universal.value p q)
  have run q : Scalar Φ (h q) := (expr.mul expr).mul ((Scalar.const _).sub (.cost q))
  refine ⟨_, Bid.sum (u := fun q p => h q p • q) T
    (fun q _ => (Bid.fixed q).scale (run q)), fun p u hu => ?_⟩
  simp only [gain, Universal.value_finset_sum, Universal.value_smul, ← sum_sub_distrib]
  refine sum_congr rfl fun q hq => ?_
  rw [laws q hq u hu w hw]
  unfold h
  ring

theorem prices_of_safe (nn : 0 ≤ c) (safe : ¬ Within W eval D 1 n (c, 0)) :
    Prices (W.atDay n) eval (D n) := by
  intro T laws x expr ε ep
  by_cases live : (W.atDay n).Nonempty
  case neg =>
    by_contra! bad
    apply safe
    rw [Within]
    refine ⟨_, .fixed 0, fun _ w hw => (live ⟨w, hw⟩).elim, fun p fit => ?_⟩
    obtain ⟨_, _, w, hw, _⟩ := bad p fit
    exact (live ⟨w, hw⟩).elim
  obtain ⟨w, hw⟩ := live
  obtain ⟨L, bid, gainL⟩ := penalty hw laws expr
  have sqp := sq_pos_of_pos ep
  by_contra! gap
  apply safe
  rw [Within]
  refine ⟨_, bid.scale (.const ((ε^2)⁻¹)), fun p u hu => ?_, fun p fit => .inl ⟨w, hw, ?_⟩⟩
  · rw [Mixtures.scaled, gainL p u hu]
    exact add_nonneg nn (mul_nonneg (inv_pos.mpr sqp).le (sum_nonneg fun _ _ => sq_nonneg _))
  obtain ⟨q, hq, v, hv, high⟩ := gap p fit
  rw [laws q hq v hv w hw] at high
  rw [Mixtures.scaled, gainL p w hw]
  apply lt_of_lt_of_le _ (le_add_of_nonneg_left nn)
  rw [lt_inv_mul_iff₀ sqp, mul_one]
  have sq := pow_lt_pow_left₀ high ep.le (show 2 ≠ 0 by decide)
  rw [sq_abs] at sq
  exact sq.trans_le (single_le_sum
    (fun r _ => sq_nonneg (x p * (Universal.value (eval w) r - Universal.value p r))) hq)

end Laws

end Announcement

end Rati.LogicalInduction.Compact
