/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelGaps
import Rati.LogicalInduction.CompactPanelLots

/-!
# Extracting bets from arbitrarily asymmetric payoff sets

If no fixed odds bound works on a tail, look near the upper end
of a bet's range and rescale. The resulting direction costs almost
nothing to hold at the reference prices yet has a possible gain of
at least half a unit. A gap in the permitted prices lets an expression
distinguish a cheap bet from a sale at a substantial premium.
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


/-- A unit-spread bet with tiny downside and substantial possible upside. -/
structure Bet (s : Set World) (eval : World → Φ → ℚ) (r : Φ → ℚ) (ε : ℚ)
    (q : Portfolio Φ ℚ) : Prop where
  width : Spread s eval q 1
  low : ∀ w ∈ s, -ε ≤ value (eval w) q - value r q
  high : ∃ w ∈ s, 1/2 < value (eval w) q - value r q

theorem bet (finite : FiniteUpside s eval Set.univ) (pos : 0 < ε)
    (fail : ¬ Centered s eval r (4 + ε⁻¹)) :
    ∃ q, Bet s eval r ε q := by
  unfold Centered at fail
  push Not at fail
  obtain ⟨q, low, w, hw, big⟩ := fail
  simp only [profit_value] at low big
  obtain ⟨B, cap⟩ := finite q trivial (value r q - 1) (fun v hv => by linarith only [low v hv])
  obtain ⟨y, ⟨u, hu, rfl⟩, top⟩ := near_max (S := (fun v => value (eval v) q) '' s)
    ⟨_, w, hw, rfl⟩ ⟨B, by rintro _ ⟨v, hv, rfl⟩; exact cap v hv⟩ (ε := 1) one_pos
  let d := value (eval u) q - value r q + 2
  have ge : 5 + ε⁻¹ < d := by unfold d; linarith only [top _ ⟨w, hw, rfl⟩, big]
  have dp : 0 < d := lt_trans (by positivity) ge
  have wide : Spread s eval q d := by
    intro a ha b hb
    unfold d
    linarith only [top _ ⟨a, ha, rfl⟩, low b hb]
  refine ⟨d⁻¹ • q, wide.normalize dp, fun v hv => ?_, u, hu, ?_⟩
  · have price := mul_lt_mul_of_pos_left ge pos
    rw [mul_add, mul_inv_cancel₀ pos.ne'] at price
    rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, le_div_iff₀ dp]
    linarith only [price, pos, low v hv]
  rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, lt_div_iff₀ dp]
  unfold d at *
  linarith only [ge, inv_pos.mpr pos]

variable {S : Finset ℕ} {T : Trader Φ ℚ} {g : ℕ → ExpressibleFeature Φ ℚ}

/-- The gate is one on a sale and zero on a purchase. Outside the
chosen dates the order is empty and the purchase budget is preserved. -/
structure Plan (W : WorldStream World) (eval : World → Φ → ℚ)
    (Q : Market Φ ℚ) (D : ℕ → Set (Φ → ℚ)) (ε : ℚ) (S : Finset ℕ)
    (T : Trader Φ ℚ) (g : ℕ → ExpressibleFeature Φ ℚ) : Prop where
  legal : ∀ i, (g i).rank ≤ i
  unit : UnitOrders W eval T
  idle : ∀ i ∉ S, T i = 0 ∧ g i = .const 1
  nn : ∀ (P : Market Φ ℚ) i, 0 ≤ (g i).eval P
  le : ∀ (P : Market Φ ℚ) i, (g i).eval P ≤ 1
  sale : ∀ (P : Market Φ ℚ) i, i ∈ S → 0 < (g i).eval P →
    ε < value (P i) (T i) - value (Q i) (T i)
  buy : ∀ (P : Market Φ ℚ) i, (g i).eval P < 1 →
    (∀ w ∈ W.atDay i, -(3 * ε) ≤ value (eval w) (T i) - value (P i) (T i)) ∧
    (∃ w ∈ W.atDay i, 1 / 2 - 2 * ε < value (eval w) (T i) - value (P i) (T i))
  binary : ∀ P, Fits D P → ∀ i, (g i).eval P = 0 ∨ (g i).eval P = 1

theorem plans (finite : ∀ n, FiniteUpside (W.atDay n) eval Set.univ)
    (gaps : ∀ᶠ n in Filter.atTop, Gaps (D n))
    (bad : ¬ Depth W eval Q) (pos : 0 < ε) (m k : ℕ) :
    ∃ S T g, S.card = k ∧ (∀ i ∈ S, m ≤ i) ∧ Plan W eval Q D ε S T g := by
  obtain ⟨t, sparse⟩ := Filter.eventually_atTop.1 gaps
  let A := {i | max t m ≤ i ∧ ¬ Centered (W.atDay i) eval (Q i) (4 + ε⁻¹)}
  have many : A.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro a
    have fail : ¬ ∀ i ≥ max (max t m) (a+1), Centered (W.atDay i) eval (Q i) (4 + ε⁻¹) :=
      fun h => bad ⟨_, _, by linarith only [inv_pos.mpr pos], h⟩
    push Not at fail
    obtain ⟨i, hi, miss⟩ := fail
    exact ⟨i, ⟨(le_max_left ..).trans hi, miss⟩, (le_max_right ..).trans hi⟩
  obtain ⟨S, sub, size⟩ := many.exists_subset_card_eq k
  have per (i) : ∃ (q : Portfolio Φ ℚ) (g : ExpressibleFeature Φ ℚ), g.rank ≤ i ∧
      Spread (W.atDay i) eval q 1 ∧ (i ∉ S → q = 0 ∧ g = .const 1) ∧
      ∀ P : Market Φ ℚ, 0 ≤ g.eval P ∧ g.eval P ≤ 1 ∧
      (i ∈ S → 0 < g.eval P → ε < value (P i) q - value (Q i) q) ∧
      (g.eval P < 1 →
        (∀ w ∈ W.atDay i, -(3 * ε) ≤ value (eval w) q - value (P i) q) ∧
        (∃ w ∈ W.atDay i, 1 / 2 - 2 * ε < value (eval w) q - value (P i) q)) ∧
      (Fits D P → g.eval P = 0 ∨ g.eval P = 1) := by
    by_cases hit : i ∈ S
    case neg => exact ⟨0, .const 1, Nat.zero_le _, by simp [Spread, ExpressibleFeature.eval, hit]⟩
    obtain ⟨late, fail⟩ := sub hit
    obtain ⟨q, wide, low, w, hw, high⟩ := bet (finite i) pos fail
    obtain ⟨g, legal, gate⟩ := (sparse i (le_trans (le_max_left ..) late)).gate i (Q i) q pos
    refine ⟨q, g, legal, wide, fun ne => (ne hit).elim, fun P => ?_⟩
    obtain ⟨nn, le, sell, cheap, binary⟩ := gate P
    exact ⟨nn, le, fun _ => sell, fun small =>
      ⟨fun v hv => by linarith only [cheap small, low v hv],
        w, hw, by linarith only [cheap small, high]⟩, fun fit => binary (fit i)⟩
  choose T g legal width idle ok using per
  exact ⟨S, T, g, size, fun i hi => le_trans (le_max_right ..) (sub hi).1, legal, width, idle,
    fun P i => (ok i P).1, fun P i => (ok i P).2.1, fun P i => (ok i P).2.2.1,
    fun P i => (ok i P).2.2.2.1, fun P fit i => (ok i P).2.2.2.2 fit⟩
end Panel

end Rati.LogicalInduction.Compact
