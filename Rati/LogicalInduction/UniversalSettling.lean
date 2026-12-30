/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalChanges
import Rati.LogicalInduction.UniversalFixedTests

/-!
# Resolving evidence one claim at a time

The spread of each individual payoff may vanish at its own rate.
Finite support is what extends this to every fixed portfolio. The
converse only needs each payoff to be bounded at some date.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

/-- No uniform rate across claims and no prior bound on their payoffs is needed. -/
theorem Resolves.of_claims
    (claims : ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ w ∈ W.atDay m, ∀ v ∈ W.atDay m,
      |eval w x - eval v x| ≤ ε) :
    Resolves W eval := by
  intro m q _ ε pos
  by_contra! gap
  have pairs (i : ℕ) : ∃ w ∈ W.atDay (max m i), ∃ v ∈ W.atDay (max m i),
      ε < value (eval w) q - value (eval v) q := by
    have bad := gap _ (le_max_left m i)
    unfold Spread at bad
    push Not at bad
    exact bad
  choose w hw v hv large using pairs
  have shrink (x : Φ) (a : R) (ha : 0 < a) :
      ∃ n, ∀ i ≥ n, |eval (w i) x - eval (v i) x| ≤ a := by
    obtain ⟨n, small⟩ := claims x a ha
    exact ⟨n, fun i hi => small _ (W.anti (hi.trans (le_max_right ..)) (hw i))
      _ (W.anti (hi.trans (le_max_right ..)) (hv i))⟩
  obtain ⟨n, hn⟩ := portfolio_of_claims (P := fun i => eval (w i))
    (Q := fun i => eval (v i)) shrink q ε pos
  exact (large n).not_ge (abs_le.mp (hn n le_rfl)).2

theorem Resolves.range (settle : Resolves W eval) (width : Spread (W.atDay m) eval q d)
    (nn : 0 ≤ d) (pos : 0 < ε) : ∃ n ≥ m, Spread (W.atDay n) eval q ε := by
  rcases nn.eq_or_lt with h | hp
  · exact ⟨m, le_rfl, fun w hw v hv => (width w hw v hv).trans (h.ge.trans pos.le)⟩
  obtain ⟨n, hn, h⟩ := settle _ _ (width.normalize hp) _ (div_pos pos hp)
  refine ⟨n, hn, fun w hw v hv => ?_⟩
  have small := h w hw v hv
  rwa [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, div_le_div_iff_of_pos_right hp] at small

theorem resolves_iff_claims
    (bounded : ∀ x, ∃ n, ∃ b : R, ∀ w ∈ W.atDay n, |eval w x| ≤ b) :
    Resolves W eval ↔
      ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ w ∈ W.atDay m, ∀ v ∈ W.atDay m,
        |eval w x - eval v x| ≤ ε := by
  refine ⟨fun h x ε pos => ?_, Resolves.of_claims⟩
  obtain ⟨n, b, cap⟩ := bounded x
  have width : Spread (W.atDay n) eval (Finsupp.single x 1) (2 * |b|) := by
    intro w hw v hv
    simp only [value_single, one_mul]
    linarith [(abs_le.mp (cap w hw)).2, (abs_le.mp (cap v hv)).1, le_abs_self b]
  obtain ⟨m, _, small⟩ := h.range width (by positivity) pos
  simp only [Spread, value_single, one_mul] at small
  exact ⟨m, fun w hw v hv => abs_sub_le_iff.mpr ⟨small w hw v hv, small v hv w hw⟩⟩

end Rati.LogicalInduction.Universal
