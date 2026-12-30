/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalAgreement

/-!
# Testing relative agreement one claim at a time

On a live stream, two unrestricted safe markets on individually bounded
claims approach one another exactly when their quoted prices converge
to each other on each claim. The date and payoff bound may depend on the
claim. The conclusion controls every bounded portfolio in units of its
current spread, even for portfolios that change with the date.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q T : Market Φ R}

theorem Approaches.refl (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R) :
    Approaches W eval P P :=
  fun _ pos => ⟨0, fun _ _ => Within.refl _ _ _ pos.le⟩

omit [IsStrictOrderedRing R] in
theorem Approaches.symm (close : Approaches W eval P Q) : Approaches W eval Q P := by
  intro ε pos
  obtain ⟨m, near⟩ := close ε pos
  exact ⟨m, near.symm⟩

theorem Approaches.trans (left : Approaches W eval P Q) (right : Approaches W eval Q T) :
    Approaches W eval P T := by
  intro ε pos
  obtain ⟨m, a⟩ := left _ (half_pos pos)
  obtain ⟨n, b⟩ := right _ (half_pos pos)
  refine ⟨max m n, fun i hi => ?_⟩
  simpa only [add_halves] using
    (a i ((le_max_left ..).trans hi)).trans (b i ((le_max_right ..).trans hi))

/-- Relative agreement gives ordinary absolute agreement on a claim
as soon as its payoff is bounded on any one day. -/
theorem Approaches.claim (close : Approaches W eval P Q) (x : Φ) {n : ℕ} {b : R}
    (bound : ∀ w ∈ W.atDay n, |eval w x| ≤ b) (ε : R) (pos : 0 < ε) :
    ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ ε := by
  let d := 2 * |b| + 1
  have hd : 0 < d := by unfold d; positivity
  have width : Spread (W.atDay n) eval (Finsupp.single x 1) d := by
    intro w hw v hv
    simp only [value_single, one_mul]
    unfold d
    linarith [(abs_le.mp (bound w hw)).2, (abs_le.mp (bound v hv)).1, le_abs_self b]
  obtain ⟨a, near⟩ := close _ (div_pos pos hd)
  refine ⟨max n a, fun i hi => ?_⟩
  have test := near i ((le_max_right ..).trans hi) _ d hd.le
    (width.mono (W.anti ((le_max_left ..).trans hi)))
  simpa only [value_single, one_mul, div_mul_cancel₀ _ hd.ne'] using test

/-- Coordinate convergence gives ordinary convergence on every fixed
finite portfolio, independently of worlds or safety assumptions. -/
theorem portfolio_of_claims
    (claims : ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ ε)
    (q : Portfolio Φ R) (ε : R) (pos : 0 < ε) :
    ∃ m, ∀ i ≥ m, |value (P i) q - value (Q i) q| ≤ ε := by
  let c := ∑ x ∈ q.support, |q x|
  have nn : 0 ≤ c := sum_nonneg fun _ _ => abs_nonneg _
  have hp : 0 < c + 1 := by positivity
  let η := ε / (c + 1)
  have small : 0 < η := div_pos pos hp
  choose cutoff ready using fun x => claims x η small
  refine ⟨q.support.sup cutoff, fun i hi => ?_⟩
  unfold value Finsupp.sum
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  calc
    _ ≤ ∑ x ∈ q.support, |q x| * η := by
      refine sum_le_sum fun x hx => ?_
      rw [← mul_sub, abs_mul]
      exact mul_le_mul_of_nonneg_left (ready x i ((le_sup hx).trans hi)) (abs_nonneg _)
    _ = c * η := (sum_mul ..).symm
    _ ≤ (c + 1) * η := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) small.le
    _ = ε := mul_div_cancel₀ _ hp.ne'

variable [Archimedean R]

/-- For two safe markets, convergence on every claim implies uniform
relative agreement. This direction also works for unbounded claims. -/
theorem approaches_of_claims (live : ∀ i, (W.atDay i).Nonempty)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q)
    (claims : ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ ε) :
    Approaches W eval P Q := by
  apply (approaches_iff live psafe qsafe).mpr
  intro m q _ ε pos
  obtain ⟨n, ready⟩ := portfolio_of_claims claims q ε pos
  exact ⟨max m n, le_max_left .., ready _ (le_max_right ..)⟩

/-- Each claim can have its own bound and convergence rate. No countable
enumeration of the claim language or uniform bound is needed. -/
theorem approaches_iff_claims (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ x, ∃ b : R, ∀ w ∈ W.atDay 0, |eval w x| ≤ b)
    (psafe : IsLogicalInductorStream W eval Set.univ P)
    (qsafe : IsLogicalInductorStream W eval Set.univ Q) :
    Approaches W eval P Q ↔
      ∀ (x : Φ) (ε : R), 0 < ε → ∃ m, ∀ i ≥ m, |P i x - Q i x| ≤ ε := by
  refine ⟨fun close x => ?_, approaches_of_claims live psafe qsafe⟩
  obtain ⟨_, h⟩ := bounded x
  exact close.claim x h

end Rati.LogicalInduction.Universal
