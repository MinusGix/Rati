/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureBounds

/-!
# One finite test set for all relevant mixture prices

Approximate the payoff on every traded claim and bound the total
absolute position on mixtures. Apply the finite equilibrium result
to representatives. The resulting mixture uses live worlds only.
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

theorem gain_close (small : ∀ p, (L p).support ⊆ F) (nn : 0 ≤ d)
    (cap : ∑ j ∈ (L p).support, |L p j| ≤ c)
    {r t : Φ → ℚ} (near : ∀ j ∈ F, |r j - t j| ≤ d) :
    gain L p r - gain L p t ≤ c*d := by
  rw [gain, gain, sub_sub_sub_cancel_right, ← Universal.value_sub_left]
  calc
    _ ≤ ∑ j ∈ (L p).support, |L p j| * d := by
      unfold Universal.value Finsupp.sum
      refine sum_le_sum fun j hj => (le_abs_self _).trans ?_
      rw [abs_mul, Pi.sub_apply]
      exact mul_le_mul_of_nonneg_left (near j (small _ hj)) (abs_nonneg _)
    _ ≤ c*d := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right cap nn

theorem enumerate {T : Finset World} (live : T.Nonempty) :
    ∃ (k : ℕ) (f : Fin (k + 1) → World), (∀ i, f i ∈ T) ∧ ∀ w ∈ T, ∃ i, f i = w := by
  obtain ⟨k, size⟩ := Nat.exists_eq_succ_of_ne_zero (card_ne_zero.mpr live)
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe T).trans size)).symm
  refine ⟨k, fun i => (e i).val, fun i => (e i).property, fun w hw => ?_⟩
  exact ⟨e.symm ⟨w, hw⟩, by simp⟩

theorem hull_clears (bounded : Panel.Bounded s eval) (live : s.Nonempty) :
    Clears s eval (hull s eval) := by
  intro L run ε pos
  obtain ⟨F, small⟩ := run.finite
  obtain ⟨B, nn, limit⟩ := lots run bounded
  let δ := (ε/2) / (B + 1)
  have dp : 0 < δ := by unfold δ; positivity
  have cost : B*δ ≤ ε/2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dp.le).trans_eq
      (mul_div_cancel₀ _ (by positivity : B + 1 ≠ 0))
  obtain ⟨T, good, cover⟩ := representatives s (fun j w => eval w j) F
    (fun j _ => bound bounded j) dp
  obtain ⟨w, hw⟩ := live
  obtain ⟨r, hr, _⟩ := cover w hw
  obtain ⟨k, f, ok, onto⟩ := enumerate (show T.Nonempty from ⟨r, hr⟩)
  obtain ⟨α, dist, clear⟩ := clears_finite run (eval ∘ f) (half_pos pos)
  let p := mean (eval ∘ f) α
  have fit : p ∈ hull s eval := ⟨k, f, α, fun i => good _ (ok i), dist, rfl⟩
  refine ⟨p, fit, fun v hv => ?_⟩
  obtain ⟨y, hy, near⟩ := cover v hv
  obtain ⟨i, rfl⟩ := onto y hy
  have change := gain_close (r := eval v) (t := eval (f i)) small dp.le (limit p fit) near
  have le : gain L p (eval (f i)) ≤ ε/2 := clear i
  change gain L p (eval v) ≤ ε
  linarith only [change, cost, le]

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
