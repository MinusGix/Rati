/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Market

/-!
# Where could a choice have come out differently?

An agent asks what would have happened had it acted otherwise. Its *hand* could have slipped, or
its *code* could have been different. This file proves two things about that choice of site.

* `bridge_price_free`: let two readings of "if I had done it" agree on every other claim. A constant
  price for the counterfactual resists every trader exactly when it lies strictly between the
  two answers. In Newcomb's problem such prices recommend either choice (`newcomb_undecided`).
* `sites_agree_iff`: the two sites agree everywhere exactly when the world sees the code only
  through the act.

See `docs/threads/PROBABILITY_ZERO.md`.
-/

namespace Rati.LogicalInduction.ChoiceSite

open Rati.LogicalInduction

/-! ### No trader decides between two readings of a counterfactual -/

section Bridge

variable {Φ : Type*}

/-- Two worlds that agree on every claim `some φ`. They differ on the counterfactual `none`,
which is false on the hand reading (`false`) and true on the code reading (`true`). -/
def bridgeEval (truth : Φ → ℚ) : Bool → Option Φ → ℚ
  | _, some φ => truth φ
  | false, none => 0
  | true, none => 1

/-- Price every shared claim at its truth, and the counterfactual at `q`. -/
def bridgeMarket (truth : Φ → ℚ) (q : ℚ) : Market (Option Φ) ℚ := fun _ c =>
  match c with
  | some φ => truth φ
  | none => q

theorem worldProfit_bridge (truth : Φ → ℚ) (q : ℚ) (T : Trader (Option Φ) ℚ) (w : Bool) (N : ℕ) :
    worldProfit (bridgeMarket truth q) (bridgeEval truth) T w N =
      (∑ n ∈ Finset.range (N + 1), T n none) * (bridgeEval truth w none - q) := by
  unfold worldProfit
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold dayProfit portfolioProfit Finsupp.sum
  rw [Finset.sum_eq_single none]
  · rfl
  · rintro (_ | φ) _ h
    · exact absurd rfl h
    · simp [bridgeEval, bridgeMarket]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

/-- **The price of the bridge is free.** The shared claims are arbitrary, so they may include a
complete record of everything that happens, wobbles too. -/
theorem bridge_price_free (truth : Φ → ℚ) (q : ℚ) :
    IsLogicalInductorStream (WorldStream.const (Set.univ : Set Bool)) (bridgeEval truth)
      Set.univ (bridgeMarket truth q) ↔ 0 < q ∧ q < 1 := by
  constructor
  · intro h
    by_contra hq
    rw [not_and_or, not_lt, not_lt] at hq
    rcases hq with hq | hq
    · refine h (fun _ => Finsupp.single none 1) trivial ⟨⟨0, fun N w _ => ?_⟩, fun K => ?_⟩
      · rw [worldProfit_bridge]
        cases w <;> simp [bridgeEval] <;> nlinarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
      · obtain ⟨N, hN⟩ := exists_nat_gt K
        refine ⟨N, true, trivial, ?_⟩
        rw [worldProfit_bridge]
        simp [bridgeEval]
        nlinarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
    · refine h (fun _ => Finsupp.single none (-1)) trivial ⟨⟨0, fun N w _ => ?_⟩, fun K => ?_⟩
      · rw [worldProfit_bridge]
        cases w <;> simp [bridgeEval] <;> nlinarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
      · obtain ⟨N, hN⟩ := exists_nat_gt K
        refine ⟨N, false, trivial, ?_⟩
        rw [worldProfit_bridge]
        simp [bridgeEval]
        nlinarith [(Nat.cast_nonneg N : (0 : ℚ) ≤ N)]
  · rintro ⟨h0, h1⟩ T _ ⟨⟨B, hB⟩, hK⟩
    have h1' : 0 < 1 - q := by linarith
    obtain ⟨N, w, _, hgt⟩ := hK (max (B / (1 - q)) (B / q))
    have hf := hB N false trivial
    have ht := hB N true trivial
    rw [worldProfit_bridge] at hf ht hgt
    set S := ∑ n ∈ Finset.range (N + 1), T n none
    simp only [bridgeEval] at hf ht hgt
    have hSq : S * q ≤ B := by linarith
    have hSl : -S * (1 - q) ≤ B := by linarith
    have a := (le_div_iff₀ h0).mpr hSq
    have b := (le_div_iff₀ h1').mpr hSl
    have m1 := le_max_left (B / (1 - q)) (B / q)
    have m2 := le_max_right (B / (1 - q)) (B / q)
    cases w
    · simp only at hgt
      by_cases hS : 0 ≤ S
      · nlinarith
      · nlinarith
    · simp only at hgt
      by_cases hS : 0 ≤ S
      · nlinarith
      · nlinarith

/-- **Newcomb is left undecided.** An agent takes both boxes and gets 1000. Its counterfactual is
"had I taken one box, it would have been full", worth 1000000. Whatever else is known, one market
that resists every trader recommends one box, and another recommends both. -/
theorem newcomb_undecided (truth : Φ → ℚ) :
    ∃ q₁ q₂ : ℚ, (1000 < 1000000 * q₁ ∧ 1000000 * q₂ < 1000) ∧ ∀ q ∈ ({q₁, q₂} : Set ℚ),
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Bool)) (bridgeEval truth)
        Set.univ (bridgeMarket truth q) := by
  refine ⟨1 / 2, 1 / 2000, by norm_num, ?_⟩
  rintro q (rfl | rfl) <;> exact (bridge_price_free truth _).mpr (by norm_num)

end Bridge

/-! ### When the hand and the code agree -/

section Sites

variable {Code Act Out : Type*}

/-- `world c a` is the outcome when the world contains code `c` and act `a` is performed. The hand
site keeps the code and changes the act. The code site changes both. They agree in every case
exactly when, for acts some code would choose, the outcome is a function of the act alone. -/
theorem sites_agree_iff [Nonempty Code] (choose : Code → Act) (world : Code → Act → Out) :
    (∀ c c', world c (choose c') = world c' (choose c')) ↔
      ∃ f : Act → Out, ∀ c c', world c (choose c') = f (choose c') := by
  constructor
  · intro h
    obtain ⟨c₀⟩ := ‹Nonempty Code›
    exact ⟨world c₀, fun c c' => (h c c').trans (h c₀ c').symm⟩
  · rintro ⟨f, hf⟩ c c'
    rw [hf c c', hf c' c']

end Sites

end Rati.LogicalInduction.ChoiceSite
