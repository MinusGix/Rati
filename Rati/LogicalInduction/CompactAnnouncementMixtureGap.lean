/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureDense

/-!
# The cost of omitting a mixture

Trade the residual between the target quote and the posted
prices on a finite set. Its expected profit at the target is
squared error. Completing the square bounds losses at every
rational price, including arbitrarily large ones off the menu.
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

namespace Mixtures

open Game.Replay (Request)
open Rati.Math.Sperner (InSimplex)

variable {A : Set (Φ → ℚ)} {L : Request Φ} {F : Finset Φ}
  {k : ℕ} {α β : Fin (k + 1) → ℚ} {u : Fin (k + 1) → Φ → ℚ}

noncomputable def residual (F : Finset Φ) (r : Φ → ℚ) : Request Φ :=
  fun p => ∑ j ∈ F, (r j - p j) • Finsupp.single j (1:ℚ)

def error (F : Finset Φ) (r p : Φ → ℚ) := ∑ j ∈ F, (r j - p j)^2

theorem residual_bid (F : Finset Φ) (r : Φ → ℚ) : Bid Φ (residual F r) :=
  Bid.sum (u := fun j p => (r j - p j) • Finsupp.single j (1:ℚ)) F fun j _ =>
    (Bid.fixed _).scale ((Scalar.const _).sub (.price j))

theorem payout (F : Finset Φ) (r p t : Φ → ℚ) :
    gain (residual F r) p t = ∑ j ∈ F, (r j - p j) * (t j - p j) := by
  simp only [gain, residual, Universal.value_finset_sum, Universal.value_smul,
    Universal.value_single, one_mul, ← sum_sub_distrib, mul_sub]

theorem reward (F : Finset Φ) (r p : Φ → ℚ) :
    gain (residual F r) p r = error F r p := by
  simp only [payout, error, sq]

theorem risk (F : Finset Φ) (r p t : Φ → ℚ) :
    -error F r t ≤ 4 * gain (residual F r) p t := by
  rw [error, payout, ← sum_neg_distrib, mul_sum]
  exact sum_le_sum fun j _ => by linarith only [sq_nonneg (r j + t j - 2*p j)]

theorem finite_risk (bounded : Panel.Bounded s eval) (F : Finset Φ) (r : Φ → ℚ) :
    ∃ H : ℚ, 0 < H ∧ ∀ w ∈ s, error F r (eval w) ≤ 4*H := by
  choose C nn cap using fun j => (Limited.const s (r j)).sub (bound bounded j)
  let B := ∑ j ∈ F, (C j)^2
  have zero : 0 ≤ B := sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨B+1, by positivity, fun w hw => ?_⟩
  have le : error F r (eval w) ≤ B := sum_le_sum fun j _ => by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (cap j w hw) 2
  linarith only [le, zero]

theorem witness {r : Φ → ℚ} (mix : r ∈ hull s eval) (p : Φ → ℚ) (L : Request Φ) :
    ∃ w ∈ s, gain L p r ≤ gain L p (eval w) := by
  classical
  obtain ⟨k, f, α, live, dist, rfl⟩ := mix
  obtain ⟨i, _, high⟩ := exists_max_image univ (fun i => gain L p (eval (f i))) univ_nonempty
  refine ⟨f i, live i, ?_⟩
  rw [average_gain _ _ _ dist]
  exact bounded_average dist fun j => high j (mem_univ _)

theorem gap {r : Φ → ℚ} (miss : r ∉ Game.numeric A) :
    ∃ (F : Finset Φ) (d : ℚ), 0 < d ∧ ∀ p ∈ A, d < error F r p := by
  unfold Game.numeric at miss
  simp only [Set.mem_ofPred_eq] at miss
  push Not at miss
  obtain ⟨F, ε, pos, bad⟩ := miss
  refine ⟨F, ε^2, by positivity, fun p hp => ?_⟩
  obtain ⟨j, hj, high⟩ := bad p hp
  have lt : ε^2 < (r j - p j)^2 := by
    simpa only [sq_abs] using pow_lt_pow_left₀ high pos.le (by decide : 2 ≠ 0)
  exact lt.trans_le (single_le_sum (f := fun i => (r i - p i)^2)
    (fun _ _ => sq_nonneg _) hj)

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
