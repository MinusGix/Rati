/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelGrid
import Rati.LogicalInduction.CompactRiskDensity

/-!
# Price gaps for portfolios

It suffices for the market to omit a subinterval of every open
interval of prices for the tested portfolio. Coordinatewise finite
menus imply this for all portfolios, with no common size bound.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}


def Gaps (A : Set (Φ → ℚ)) :=
  ∀ (q : Portfolio Φ ℚ) (a b : ℚ), a < b →
    ∃ l r, a < l ∧ l < r ∧ r < b ∧ ∀ p ∈ A, l < value p q → r ≤ value p q

theorem finite_prices (prices : ∀ j, ((fun p : Φ → ℚ => p j) '' A).Finite)
    (q : Portfolio Φ ℚ) : ((fun p => value p q) '' A).Finite := by
  have legs (l : Language.Legs Φ) : ((fun p => Language.amount p l) '' A).Finite := by
    induction l with
    | nil =>
      exact (Set.finite_singleton 0).subset (by rintro _ ⟨_, _, rfl⟩; rfl)
    | cons z l ih =>
      refine (Set.Finite.image2 (fun x y => z.2 * x + y) (prices z.1) ih).subset ?_
      rintro _ ⟨p, fit, rfl⟩
      exact ⟨_, ⟨p, fit, rfl⟩, _, ⟨p, fit, rfl⟩, rfl⟩
  simpa only [Language.amount_positions] using legs (Language.positions q)

theorem gaps_of_finite (prices : ∀ j, ((fun p : Φ → ℚ => p j) '' A).Finite) :
    Gaps A := by
  intro q a b lt
  have h := Risk.Thin.of_finite ((finite_prices prices q).image (fun x => 1 - x)) a b lt
  unfold Band.Window at h
  push Not at h
  obtain ⟨l, r, lo, mid, hi, miss⟩ := h
  refine ⟨l, r, lo, mid, hi, fun p inside high => ?_⟩
  have gap := miss _ ⟨_, ⟨p, inside, rfl⟩, rfl⟩
  simpa only [sub_sub_cancel] using gap (by simpa only [sub_sub_cancel] using high)

/-- A quote gate is binary on permitted rows and continuous everywhere.
The comparison is against a premium above the reference price. -/
theorem Gaps.gate (gaps : Gaps A) (n : ℕ) (r : Φ → ℚ) (q : Portfolio Φ ℚ)
    (pos : 0 < ε) :
    ∃ g : ExpressibleFeature Φ ℚ, g.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      0 ≤ g.eval P ∧ g.eval P ≤ 1 ∧
      (0 < g.eval P → ε < value (P n) q - value r q) ∧
      (g.eval P < 1 → value (P n) q - value r q < 2 * ε) ∧
      (P n ∈ A → g.eval P = 0 ∨ g.eval P = 1) := by
  obtain ⟨l, u, lo, mid, high, gap⟩ := gaps q (value r q + ε) (value r q + 2 * ε)
    (by linarith only [pos])
  let g : ExpressibleFeature Φ ℚ := .ctsIndGtFeature (u-l)
    (Language.quote n (Language.positions q)) (.const l)
  refine ⟨g, by simp [g, ExpressibleFeature.rank_ctsIndGtFeature,
    ExpressibleFeature.rank, Language.quote_rank], fun P => ?_⟩
  have width := sub_pos.mpr mid
  simp only [g, ExpressibleFeature.eval_ctsIndGtFeature, Language.quote_value,
    Language.amount_positions, ExpressibleFeature.eval]
  have one : u ≤ value (P n) q → ctsIndGt (u-l) (value (P n) q) l = 1 :=
    fun le => ctsIndGt_eq_one_of_ge width (by linarith only [le])
  refine ⟨ctsIndGt_nonneg .., ctsIndGt_le_one .., fun hit => ?_, fun small => ?_, fun fit => ?_⟩
  · linarith only [lo, lt_of_ctsIndGt_pos width hit]
  · have lt : value (P n) q < u := lt_of_not_ge fun h => small.ne (one h)
    linarith only [lt, high]
  rcases le_or_gt (value (P n) q) l with left | right
  · exact .inl (ctsIndGt_eq_zero_of_le width left)
  exact .inr (one (gap _ fit right))
end Panel

end Rati.LogicalInduction.Compact
