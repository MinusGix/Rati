/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveMovingWidthMap

/-!
# Normalizing a moving observation of known width

An auxiliary claim rescales today's feasible payoff interval to the unit
interval. Clipping makes its payoff legal even before the observation date.
On that date clipping is inactive, so a position in the observed claim
can be traded exactly using the auxiliary claim.

For the reverse transfer the trader reads rescaled quotes that may be
negative. A diagonal attack needs only an upper price bound, and its payoff
comparison uses only worlds still plausible on the trade date.
-/

namespace Rati.LogicalInduction.Universal.Effective.Moving

open Adaptive Reader OpenFrontier

variable {σ Φ World : Type*} {s : ℕ → ℚ → σ} {claim : ℕ → Φ} {u : ℕ → ℚ}
  {W : WorldStream World} {eval : World → Φ → ℚ}

def normalized (eval : World → Φ → ℚ) (claim : ℕ → Φ) (u : ℕ → ℚ) (w : World) (n : ℕ) : ℚ :=
  1 - (1 - eval w (claim n)) / u n

/-- Retain every original payoff and adjoin one clipped payoff per observation. -/
def extendedEval (eval : World → Φ → ℚ) (claim : ℕ → Φ) (u : ℕ → ℚ)
    (w : World) : Φ ⊕ ℕ → ℚ :=
  Sum.elim (eval w) fun n => max 0 (min 1 (normalized eval claim u w n))

theorem extendedEval_unit (claim : ℕ → Φ) (u : ℕ → ℚ)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1) :
    ∀ w ∈ W.atDay 0, ∀ j,
      0 ≤ extendedEval eval claim u w j ∧ extendedEval eval claim u w j ≤ 1 := by
  rintro w hw (j | n)
  · exact unit w hw j
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem extendedEval_top (u : ℕ → ℚ) {v : World} (top : ∀ n, eval v (claim n) = 1) :
    ∀ n, extendedEval eval claim u v (.inr n) = 1 := by
  intro n
  simp [extendedEval, normalized, top]

namespace Width

theorem normalized_unit (h : Width W eval claim u) (n : ℕ) (w : World) (hw : w ∈ W.atDay n) :
    0 ≤ normalized eval claim u w n ∧ normalized eval claim u w n ≤ 1 := by
  obtain ⟨lo, hi⟩ := h.bound n w hw
  exact ⟨sub_nonneg.mpr ((div_le_one (h.pos n)).mpr (by linarith only [lo])),
    sub_le_self _ (div_nonneg (sub_nonneg.mpr hi) (h.pos n).le)⟩

theorem extendedEval_eq (h : Width W eval claim u) {n : ℕ} {w : World} (hw : w ∈ W.atDay n) :
    extendedEval eval claim u w (.inr n) = normalized eval claim u w n := by
  obtain ⟨lo, hi⟩ := h.normalized_unit n w hw
  exact (congrArg (max 0) (min_eq_right hi)).trans (max_eq_right lo)

theorem extendedEval_zero (h : Width W eval claim u) (n : ℕ) :
    ∃ w ∈ W.atDay n, extendedEval eval claim u w (.inr n) = 0 := by
  obtain ⟨w, hw, bottom⟩ := h.bottom n
  refine ⟨w, hw, ?_⟩
  rw [h.extendedEval_eq hw, normalized, bottom, sub_sub_cancel, div_self (h.pos n).ne', sub_self]

/-- Replace just today's observed quote by the price of its rescaled position. -/
noncomputable def publish (claim : ℕ → Φ) (u : ℕ → ℚ) : QuoteMap Φ (Φ ⊕ ℕ) := by
  classical
  exact ⟨fun n j => if j = claim n then .inr n else .inl j,
    fun n j => if j = claim n then u n else 1⟩

theorem publish_observed (claim : ℕ → Φ) (u : ℕ → ℚ) (n : ℕ) (p : Φ ⊕ ℕ → ℚ) :
    (publish claim u).quote n p (claim n) = 1 - u n * (1 - p (.inr n)) := by
  simp [publish, QuoteMap.quote]

theorem publish_other (claim : ℕ → Φ) (u : ℕ → ℚ) (n : ℕ) (p : Φ ⊕ ℕ → ℚ) {j : Φ}
    (other : j ≠ claim n) : (publish claim u).quote n p j = p (.inl j) := by
  simp [publish, QuoteMap.quote, other]

theorem publish_realizes (h : Width W eval claim u) (n : ℕ) (w : World)
    (hw : w ∈ W.atDay n) (j : Φ) :
    eval w j = (publish claim u).quote n (extendedEval eval claim u w) j := by
  by_cases eq : j = claim n
  · subst j
    rw [publish_observed, h.extendedEval_eq hw, normalized, sub_sub_cancel,
      mul_div_cancel₀ _ (h.pos n).ne', sub_sub_cancel]
  rw [publish_other claim u n _ eq]
  rfl

theorem publish_unit (h : Width W eval claim u) (P : Market (Φ ⊕ ℕ) ℚ) (unit : UnitPrices P) :
    UnitPrices ((publish claim u).market P) := by
  intro n j
  unfold QuoteMap.market
  by_cases eq : j = claim n
  · subst j
    rw [publish_observed]
    obtain ⟨lo, hi⟩ := unit n (.inr n)
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_right (h.pos n).le
      (sub_le_self 1 lo)).trans (h.le n)),
      sub_le_self 1 (mul_nonneg (h.pos n).le (sub_nonneg.mpr hi))⟩
  rw [publish_other claim u n _ eq]
  exact unit n (.inl j)

/-- Protection for scaled signals on the enlarged language implies protection
for the original signals. The observed claims need not be distinct or settle. -/
theorem protects (h : Width W eval claim u)
    (safe : Protects W (extendedEval eval claim u) (scale s u) Sum.inr) :
    Protects W eval s claim := by
  apply (publish claim u).protects h.publish_realizes _ h.publish_unit safe
  intro P i
  rw [QuoteMap.market, publish_observed, sub_sub_cancel, scale]

/-- Translate a trader on the normalized observations back to the original
language. A unit of the auxiliary claim costs a position of size `1 / u j`. -/
def rescale (claim : ℕ → Φ) (u : ℕ → ℚ) : QuoteMap ℕ Φ :=
  ⟨fun _ => claim, fun _ j => (u j)⁻¹⟩

theorem rescale_quote (claim : ℕ → Φ) (u : ℕ → ℚ) (i : ℕ) (p : Φ → ℚ) (j : ℕ) :
    (rescale claim u).quote i p j = 1 - (1 - p (claim j)) / u j := by
  simp only [rescale, QuoteMap.quote, div_eq_mul_inv, mul_comm]

theorem normalized_fresh (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1) :
    Fresh W (normalized eval claim u) id where
  zero n := by
    obtain ⟨w, hw, bottom⟩ := h.extendedEval_zero n
    exact ⟨w, hw, (h.extendedEval_eq hw).symm.trans bottom⟩
  one n w hw := by simp [normalized, settled n w hw]

/-- The normalized price may be outside the unit interval. The two
current payoff endpoints suffice for an exact transfer. -/
theorem exploits_at (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (r : σ → Policy ℕ)
    (diagonal : ∀ P n, ∃ a : ℚ, execute (scale s u) id r P n = Finsupp.single n a)
    (P : Market Φ ℚ)
    (attack : ExploitsStream bits bitPayoff ((rescale claim u).market P)
      (execute (scale s u) id r ((rescale claim u).market P))) :
    ExploitsStream W eval P (execute s claim ((rescale claim u).compile r) P) := by
  let Q := (rescale claim u).market P
  have read : ∀ n, scale s u n (1 - Q n (id n)) = s n (1 - P n (claim n)) := by
    intro n
    rw [scale, show Q n (id n) = _ from rescale_quote claim u n (P n) n,
      sub_sub_cancel, mul_div_cancel₀ _ (h.pos n).ne']
  have realize (i : ℕ) (w : World) (_ : w ∈ W.atDay i) (j : ℕ) :
      normalized eval claim u w j = (rescale claim u).quote i (eval w) j :=
    (rescale_quote claim u i (eval w) j).symm
  apply (rescale claim u).exploits realize read r
  choose a ha using diagonal Q
  have eq : execute (scale s u) id r Q = Diagonal.orders a := funext ha
  change ExploitsStream bits bitPayoff Q (execute (scale s u) id r Q) at attack
  rw [eq] at attack ⊢
  exact ((h.normalized_fresh settled).diagonal_iff h.normalized_unit Q a).mpr attack

/-- The attack needs no lower price bound. In particular, a published
price below the actual payoff floor gives a negative simulated quote. -/
theorem exploits (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (r : σ → Policy ℕ)
    (diagonal : ∀ P n, ∃ a : ℚ, execute (scale s u) id r P n = Finsupp.single n a)
    (bad : ∀ P : Market ℕ ℚ, (∀ n, P n n ≤ 1) →
      ExploitsStream bits bitPayoff P (execute (scale s u) id r P))
    (P : Market Φ ℚ) (le : ∀ n, P n (claim n) ≤ 1) :
    ExploitsStream W eval P (execute s claim ((rescale claim u).compile r) P) := by
  apply h.exploits_at settled r diagonal P
  apply bad
  let Q := (rescale claim u).market P
  have cap : ∀ n, Q n n ≤ 1 := by
    intro n
    rw [show Q n n = _ from rescale_quote claim u n (P n) n]
    exact sub_le_self _ (div_nonneg (sub_nonneg.mpr (le n)) (h.pos n).le)
  exact cap

/-- A single diagonal attack on the scaled bit problem rules out protection
whenever each observed claim settles at one on the next day. -/
theorem not_protects (h : Width W eval claim u)
    (settled : ∀ n, ∀ w ∈ W.atDay (n + 1), eval w (claim n) = 1)
    (attack : ∃ r : σ → Policy ℕ,
      (∀ P n, ∃ a : ℚ, execute (scale s u) id r P n = Finsupp.single n a) ∧
      ∀ P : Market ℕ ℚ, (∀ n, P n n ≤ 1) →
        ExploitsStream bits bitPayoff P (execute (scale s u) id r P)) :
    ¬ Protects W eval s claim := by
  intro safe
  obtain ⟨r, diagonal, bad⟩ := attack
  obtain ⟨P, unit, no⟩ := safe _ (Set.countable_singleton ((rescale claim u).compile r))
  exact no _ ⟨_, Set.mem_singleton _, rfl⟩
    (h.exploits settled r diagonal bad P fun n => (unit n (claim n)).2)

end Width

end Rati.LogicalInduction.Universal.Effective.Moving
