/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPersistent
import Rati.LogicalInduction.UniversalTilt
import Rati.LogicalInduction.UniversalCoordinates
import Rati.LogicalInduction.UniversalPulse

/-!
# The evidence needed for consensus and for finite total disagreement

Forcing all safe markets to approach one another requires no uniform
rate of information gain. Each bounded portfolio must eventually have
arbitrarily small payoff range. The converse uses a countable language
or order completeness. A uniform finite-step contraction is required
exactly when the entire sum of relative disagreements must be bounded.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}

variable [Archimedean R]

/-- A single persistent payoff distinction permits a corresponding
price distinction on every sufficiently late day. -/
theorem disagrees (access : Countable Φ ∨ HasSuprema R)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (unit : Spread (W.atDay m) eval q 1) (pos : 0 < ε)
    (gap : ∀ j ≥ m, ¬ Spread (W.atDay j) eval q ε) :
    ∃ Q, IsLogicalInductorStream W eval Set.univ Q ∧
      ∃ δ : R, 0 < δ ∧ ∀ i ≥ m, value (P i) q + δ ≤ value (Q i) q := by
  obtain ⟨H, var, h, high⟩ := Pairs.witness access unit pos gap
  have dir : Direction W eval H := by
    refine ⟨⟨0, 3, by norm_num, fun i _ r d hd test => ?_⟩, var⟩
    rw [value_zero_left, zero_sub, abs_neg]
    exact h i r d hd test
  obtain ⟨c, hc, tilted⟩ := dir.tilt safe
  refine ⟨_, tilted, c * (ε/2), by positivity, fun i hi => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, value_add_left, value_smul_left]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (high i hi) hc.le)

/-- Sharp condition for eventual agreement in units of today's
disagreement. No rate uniform over portfolios is required. -/
theorem resolves_iff (access : Countable Φ ∨ HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty) (safe : IsLogicalInductorStream W eval Set.univ P) :
    Resolves W eval ↔ ∀ Q, IsLogicalInductorStream W eval Set.univ Q → Approaches W eval P Q := by
  refine ⟨fun h _ => h.approaches live safe, fun h => ?_⟩
  by_contra bad
  unfold Resolves at bad
  push Not at bad
  obtain ⟨m, q, width, ε, pos, gap⟩ := bad
  obtain ⟨Q, safeQ, δ, hd, apart⟩ := disagrees access safe width pos gap
  have test := (approaches_iff live safe safeQ).mp (h Q safeQ)
  obtain ⟨n, hn, small⟩ := test m q width (δ/2) (by positivity)
  linarith [apart n hn, (abs_le.mp small).1]

/-- The statement about admissible directions also works before any
safe price has been supplied, and even when the evidence can run out. -/
theorem resolves_iff_vanishes (access : Countable Φ ∨ HasSuprema R) :
    Resolves W eval ↔ ∀ H, Direction W eval H → Approaches W eval 0 H := by
  refine ⟨fun resolve _ => resolve.vanishes, fun h => ?_⟩
  by_contra bad
  unfold Resolves at bad
  push Not at bad
  obtain ⟨m, q, unit, ε, pos, gap⟩ := bad
  obtain ⟨H, var, bound, high⟩ := Pairs.witness access unit pos gap
  have dir : Direction W eval H := by
    refine ⟨⟨0, 3, by norm_num, fun i _ r d hd test => ?_⟩, var⟩
    rw [value_zero_left, zero_sub, abs_neg]
    exact bound i r d hd test
  obtain ⟨n, near⟩ := h H dir (ε/4) (by positivity)
  have le := near _ (le_max_left n m) q 1 zero_le_one (unit.mono (W.anti (le_max_right ..)))
  simp only [Pi.zero_apply, value_zero_left, zero_sub, abs_neg] at le
  linarith [high _ (le_max_right n m), (abs_le.mp le).2]

/-- The stronger condition makes the total bounded. -/
theorem Contracts.resolves (c : Contracts W eval) : Resolves W eval := by
  obtain ⟨L, t, shrink⟩ := c
  intro m q unit ε pos
  let a := max m t
  have small (n : ℕ) : Spread (W.atDay (a + n * L)) eval q ((1/2:R)^n) := by
    induction n with
    | zero =>
      rw [Nat.zero_mul, Nat.add_zero, pow_zero]
      exact unit.mono (W.anti (le_max_left ..))
    | succ n ih =>
      have hp : 0 < (1/2:R)^n := by positivity
      have le : t ≤ a + n * L := le_trans (le_max_right ..) (Nat.le_add_right ..)
      rw [Nat.succ_mul, ← Nat.add_assoc, pow_succ]
      intro w hw v hv
      have step := shrink _ le _ (ih.normalize hp) w hw v hv
      rw [value_smul, value_smul, ← mul_sub, inv_mul_eq_div, div_le_iff₀ hp] at step
      rwa [mul_comm]
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one pos (by norm_num : (1/2 : R) < 1)
  exact ⟨_, le_trans (le_max_left ..) (Nat.le_add_right ..),
    fun w hw v hv => (small n w hw v hv).trans hn.le⟩

end Rati.LogicalInduction.Universal
