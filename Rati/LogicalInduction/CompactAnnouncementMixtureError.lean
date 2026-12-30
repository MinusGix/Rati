/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureGap

/-!
# A quantitative one-day test for every stake

A market defending c must be able to approximate any live
mixture on every finite panel. The error budget is the loss
bound times (1-c)/c. A missing mixture yields an explicit stake
below one and a one-day win.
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

variable {r : Φ → ℚ} {H₀ : ℚ}

theorem one_turn (mix : r ∈ hull (W.atDay n) eval) (hp : 0 < H₀) (cp : 0 < c)
    (cap : ∀ w ∈ W.atDay n, error F r (eval w) ≤ 4 * H₀)
    (bad : ∀ p ∈ D n, (1 - c) * H₀ < c * error F r p) :
    Within W eval D 1 n (c, 0) := by
  let L := residual F r
  let a : Gamble Φ ℚ := (c, 0)
  let t := c / H₀
  have tp : 0 < t := div_pos cp hp
  have pay p w : value (next a p (t • L p)) (eval w) = c + t * gain L p (eval w) := by
    rw [mark_next, show a = (c, 0) from rfl, value_cash, Universal.value_smul,
      Universal.value_smul, ← mul_sub, gain]
  rw [Within]
  refine ⟨_, (residual_bid F r).scale (.const t), fun p w hw => ?_, fun p fit => .inl ?_⟩
  · rw [pay]
    have low : -H₀ ≤ gain L p (eval w) := by
      unfold L
      linarith only [cap w hw, risk F r p (eval w)]
    have eq : t * H₀ = c := div_mul_cancel₀ _ hp.ne'
    linarith only [mul_le_mul_of_nonneg_left low tp.le, eq]
  obtain ⟨w, hw, high⟩ := witness mix p L
  have good : 1-c < t * gain L p r := by
    rw [show L = residual F r from rfl, reward]
    unfold t
    rw [div_mul_eq_mul_div, lt_div_iff₀ hp]
    exact bad p fit
  refine ⟨w, hw, ?_⟩
  rw [pay]
  linarith only [good.trans_le (mul_le_mul_of_nonneg_left high tp.le)]

theorem error_bound (safe : ¬ Within W eval D 1 n (c, 0)) (cp : 0 < c)
    (mix : r ∈ hull (W.atDay n) eval) (hp : 0 < H₀)
    (cap : ∀ w ∈ W.atDay n, error F r (eval w) ≤ 4 * H₀) :
    ∃ p ∈ D n, c * error F r p ≤ (1 - c) * H₀ := by
  by_contra! bad
  exact safe (one_turn mix hp cp cap bad)

theorem missing (bounded : Panel.Bounded (W.atDay n) eval)
    (mix : r ∈ hull (W.atDay n) eval) (miss : r ∉ Game.numeric (D n)) :
    ∃ c : ℚ, 0 < c ∧ c < 1 ∧ Within W eval D 1 n (c, 0) := by
  obtain ⟨F, d, dp, high⟩ := gap miss
  obtain ⟨H, hp, cap⟩ := finite_risk bounded F r
  let c := H / (H+d)
  have cp : 0 < c := by unfold c; positivity
  refine ⟨c, cp, (div_lt_one (by positivity)).mpr (lt_add_of_pos_right _ dp),
    one_turn mix hp cp cap fun p fit => ?_⟩
  have eq : c * (H+d) = H := div_mul_cancel₀ _ (by positivity)
  linarith only [eq, mul_lt_mul_of_pos_left (high p fit) cp]

end Mixtures

end Announcement

end Rati.LogicalInduction.Compact
