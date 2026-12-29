/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformTransfer
import Rati.LogicalInduction.EffectiveLoadExistence

/-!
# Protecting policies with a common schedule of worlds

At each date, mix the underlying market with a finite set of worlds
through their expiry dates. Only the cost of starting each mixture
has to be paid. The same schedule works at every input, and a common
causal rule rescales the translated policies.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}
open AdaptiveGraded GradedClaims
open Universal Universal.Effective

variable {P Q : Market Φ ℚ} {i k n m : ℕ}
open Load
variable {p : Market Φ ℚ} {b : ℕ → ℚ} {z : Schedule W}

def pull (D : ℕ → Φ → Set ℚ) (p : Market Φ ℚ) (b : ℕ → ℚ) (n : ℕ) (j : Φ) :=
  {x | (1 - b n) * p n j + b n * x ∈ D n j}

theorem Supplies.mix
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (bound : ∀ n j, 0 ≤ p n j ∧ p n j ≤ 1) (weight : ∀ n, 0 ≤ b n ∧ b n ≤ 1)
    (same : ∀ P, z.Mixes eval P (shift p b P))
    (supply : Supplies C V W eval (pull D p b)) : Supplies C V W eval D := by
  intro e h
  have bounded (j) : ∃ B : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ B :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have causal : Moving.Causal (shift p b) := by
    intro X Y n agree
    funext j
    simp only [shift, agree n le_rfl]
  obtain ⟨F, prev, transfer⟩ := Schedule.uniform_transfer (V := id) bounded causal same
  have seen := reduce_read eval (shift p b) prev (adapt_read p b h)
  obtain ⟨X, rows, prices, fit, safe⟩ := supply _ seen
  refine ⟨fun u => shift p b (X u), fun n =>
    (rows n).map (fun q j => (1 - b n) * p n j + b n * q j),
    fun u n j => ?_, fit, fun u => protects_iff.mpr fun k win => ?_⟩
  · obtain ⟨lo, hi⟩ := weight n
    have nn := sub_nonneg.mpr hi
    obtain ⟨l, r⟩ := bound n j
    obtain ⟨zero, one⟩ := prices u n j
    unfold shift
    exact ⟨add_nonneg (mul_nonneg nn l) (mul_nonneg lo zero),
      by linarith only [mul_le_mul_of_nonneg_left r nn, mul_le_mul_of_nonneg_left one lo]⟩
  apply protects_iff.mp (safe u) k
  apply transfer _ (X u)
  rw [adapt_orders]
  exact win

theorem mixture
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (small : ∀ n, (z.book n).mass n ≤ 1)
    (supply : Supplies C V W eval (pull D (z.average eval) (fun n => 1 - z.fraction n))) :
    Supplies C V W eval D := by
  apply Supplies.mix (z := z) unit _ _ _ supply
  · intro n
    exact (z.book n).average_unit unit n
  · intro n
    obtain ⟨lo, hi⟩ := (z.book n).fraction_bounds n
    exact ⟨sub_nonneg.mpr (hi.trans (small n)), sub_le_self _ lo⟩
  intro P n j
  rw [shift, sub_sub_cancel, mul_add, ← mul_assoc, Schedule.fraction, Mixture.fraction_eq,
    Schedule.average, Mixture.average_eq _ unit, ← mul_assoc, mul_sub, mul_one, Mixture.fraction_eq]
  ring

end Uniform

end Rati.LogicalInduction.Compact
