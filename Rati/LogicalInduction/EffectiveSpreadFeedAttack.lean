/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSpreadFeed
import Rati.LogicalInduction.EffectiveSpreadQueryGrid

/-!
# When both signals leave gaps in every cell

Use a mesh fine enough for the last possible stage at each date.
Every pair of answers then admits a continuous expression attaining
only the two extreme orders on prices giving those answers.
-/

namespace Rati.LogicalInduction.Universal.Effective.Spread

open Adaptive

variable {σ Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {pin : ℕ → Bool}

open Reader

namespace Feed

variable {τ : Type*} {h : ℕ → ℚ → ℚ → σ} {v : World} {t : ℕ → ℕ}
  {f : ℕ → ℚ → σ} {g : ℕ → ℚ → τ}

def Breaks (s : ℚ → σ) (N : ℕ) : Prop :=
  ∀ b, MeshGaps (s ⁻¹' {b}) (1 / N) N

/-- Only one resolution per day, independent of that day's actual stage. -/
theorem grid_attack (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    {N : ℕ → ℕ} (pos : ∀ n, 0 < N n)
    (fine : ∀ n, 1 / (N n : ℚ) ≤ Signal.limit n / 16)
    (left : ∀ n, Breaks (f n) (N n)) (right : ∀ n, Breaks (g n) (N n)) :
    Wins W eval (both f g) claim := by
  have exists_order (n k : ℕ) (z : σ × τ) :
      Nonempty (Threshold.Decision claim (f n) (g n) {z.1} {z.2} n (min n k)
        (Signal.limit (min n k) / 2) (Signal.limit (min n k))) := by
    apply Threshold.decision_of_gaps claim (pos n) (left n _) (right n _) n (min n k)
      (half_lt_self (Moving.Gate.limit_unit _).1)
    linarith only [fine n, Moving.Gate.limit_anti (min_le_left n k)]
  let d (n k : ℕ) (z : σ × τ) := Classical.choice (exists_order n k z)
  let orders : Orders (σ × τ) Φ :=
    ⟨fun n k z => (d n k z).feature, fun n k z => (d n k z).rank⟩
  have exactOn (P : Market (Option Φ) ℚ) (prices : UnitPrices P) (n k : ℕ) (le : k ≤ n) :
      let v := (orders.size n k (label (both f g) claim P n)).eval P
      Match k (priceGap claim P n) v v := by
    have ok := Query.matched (d n k (label (both f g) claim P n)) prices rfl rfl
    rw (occs := .pos [1]) [min_eq_right le] at ok
    exact ok
  obtain ⟨hit, listed, high⟩ := rounds cap unit zero orders exactOn
  exact ⟨orders.policy claim hit, listed, high⟩

/-- The opportunities need not have any positive density in time. -/
theorem sparse_attack (cap : BoundedLoss W eval claim)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (zero : ∀ n, ∃ w ∈ W.atDay n, eval w (claim n) = 0)
    (gaps : ∀ N : ℕ → ℕ, (∀ n, 0 < N n) → ∃ t : ℕ → ℕ, StrictMono t ∧
      ∀ n, Breaks (f (t n)) (N n) ∧ Breaks (g (t n)) (N n)) :
    Wins W eval (both f g) claim := by
  choose N pos fine using fun n =>
    resolution (div_pos (Moving.Gate.limit_unit n).1 (by norm_num : (0 : ℚ) < 16))
  obtain ⟨t, inc, hit⟩ := gaps N pos
  exact Wins.delay inc (grid_attack (f := f ∘ t) (g := g ∘ t) (cap.subseq unit inc)
    (fun w hw => unit w (W.anti (Nat.zero_le (t 0)) hw)) (fun n => zero (t n)) pos fine
    (fun n => (hit n).1) (fun n => (hit n).2))

end Feed

end Rati.LogicalInduction.Universal.Effective.Spread
