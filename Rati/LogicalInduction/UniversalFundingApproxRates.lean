/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalSettlement

/-!
# Choosing approximate overnight discounts from adjacent quotes

Fix a factor d greater than one. Take the first feasible discount
among 1, 1/d, 1/d², ... and use zero if none is feasible. Every
admissible discount is at most d times the selected one. The rule
uses only the current evidence and two adjacent quotes. The feasibility
test and the zero case need not be decidable on arbitrary evidence, so
the definition makes no computability assumption.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}
  {s : Set World} {p p' : Φ → R} {r d : ℕ → R} {i : ℕ} {a b c t D : R}

/-- A feasible discount within a prescribed factor of every feasible one. -/
structure ApproxCarry (s : Set World) (eval : World → Φ → R) (p p' : Φ → R) (D t : R) :
    Prop where
  one : 1 ≤ D
  pay : Carries s eval p p' t
  cover : ∀ c, Carries s eval p p' c → c ≤ D * t

theorem Carries.smaller (pay : Carries s eval p p' t)
    (ok : Respects s eval p) (live : s.Nonempty) (nn : 0 ≤ c) (le : c ≤ t) :
    Carries s eval p p' c := by
  refine ⟨nn, fun q b low => ?_⟩
  rcases le_total 0 (value p' q - b) with pos | neg
  · exact (mul_le_mul_of_nonneg_right le pos).trans (pay.2 q b low)
  exact (mul_nonpos_of_nonneg_of_nonpos nn neg).trans (sub_nonneg.mpr (ok q b low live))

open Classical in
/-- Round down on a geometric grid. The first feasible grid point
is canonical even when the admissible discounts have no supremum. -/
noncomputable def approxDiscount (s : Set World) (eval : World → Φ → R) (p p' : Φ → R)
    (D : R) : R :=
  if h : ∃ j : ℕ, Carries s eval p p' (D⁻¹ ^ j) then D⁻¹ ^ Nat.find h else 0

/-- With a decision procedure for each grid point, the positive case
is executable by descending the grid until the first success. The
termination proof does not supply the index to the search. -/
def searchDiscount (test : DecidablePred fun j : ℕ => Carries s eval p p' (D⁻¹ ^ j))
    (hit : ∃ j : ℕ, Carries s eval p p' (D⁻¹ ^ j)) : R :=
  D⁻¹ ^ @Nat.find _ test hit

omit [IsStrictOrderedRing R] in
theorem searchDiscount_eq (test : DecidablePred fun j : ℕ => Carries s eval p p' (D⁻¹ ^ j))
    (hit : ∃ j : ℕ, Carries s eval p p' (D⁻¹ ^ j)) :
    searchDiscount test hit = approxDiscount s eval p p' D := by
  rw [searchDiscount, approxDiscount, dite_eq_left hit]
  exact congrArg (fun h => D⁻¹ ^ @Nat.find _ h hit) (Subsingleton.elim test _)

theorem approxDiscount_spec [Archimedean R] (ok : Respects s eval p) (live : s.Nonempty)
    (large : 1 < D) : ApproxCarry s eval p p' D (approxDiscount s eval p p' D) := by
  classical
  have pos := zero_lt_one.trans large
  unfold approxDiscount
  split
  · next existsGrid =>
    refine ⟨large.le, Nat.find_spec existsGrid, fun z hz => ?_⟩
    cases eq : Nat.find existsGrid with
    | zero =>
      rw [pow_zero, mul_one]
      exact hz.le_one.trans large.le
    | succ j =>
      have prev := Nat.find_min existsGrid (show j < Nat.find existsGrid by omega)
      rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ pos.ne', one_mul]
      exact le_of_not_gt fun lt => prev (hz.smaller ok live (by positivity) lt.le)
  · next empty =>
    refine ⟨large.le, ok.zero_carries live _, fun z hz => ?_⟩
    rw [mul_zero]
    by_contra! positive
    obtain ⟨j, lt⟩ := exists_pow_lt_of_lt_one positive (inv_lt_one_of_one_lt₀ large)
    exact empty ⟨j, hz.smaller ok live (by positivity) lt.le⟩

/-- Compare two quantities after any single unit-risk reinvestment.
Using an approximate discount costs at most one local factor. -/
theorem ApproxCarry.bound (best : ApproxCarry (W.atDay i) eval (P i) (P (i + 1)) D t)
    (ok : Respects (W.atDay i) eval (P i)) (live : (W.atDay i).Nonempty)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (cap : ∀ q, UnitRisk W eval P i q → 0 ≤ tick P i q → a * (1 + tick P i q) ≤ b) :
    a ≤ b * (D * t) := by
  rcases hb.eq_or_lt with eq | pos
  · subst b
    simpa using cap 0 (by intro w _; simp) (by simp)
  rw [mul_comm b, ← div_le_iff₀ pos]
  apply best.cover
  apply (carries_iff ok live (div_nonneg ha pos.le)).mpr
  intro q risk up
  rw [div_mul_eq_mul_div, div_le_iff₀ pos, one_mul]
  exact cap q risk up

/-- Per-date approximation factors d and feasible discounts r. -/
def ApproxRates (W : WorldStream World) (eval : World → Φ → R) (P : Market Φ R)
    (d r : ℕ → R) : Prop :=
  ∀ i, ApproxCarry (W.atDay i) eval (P i) (P (i + 1)) (d i) (r i)

/-- The selected discounts are independent of any terminal guarantee. -/
noncomputable def approxRates (W : WorldStream World) (eval : World → Φ → R)
    (P : Market Φ R) (d : ℕ → R) (i : ℕ) : R :=
  approxDiscount (W.atDay i) eval (P i) (P (i + 1)) (d i)

theorem approxRates_spec [Archimedean R] (ok : Admissible W eval P)
    (live : ∀ n, (W.atDay n).Nonempty) (large : ∀ i, 1 < d i) :
    ApproxRates W eval P d (approxRates W eval P d) :=
  fun i => approxDiscount_spec (ok i) (live i) (large i)

theorem ApproxRates.nonneg (rates : ApproxRates W eval P d r) (n : ℕ) : 0 ≤ balance r n :=
  Finset.prod_nonneg fun j _ => (rates j).pay.1

theorem ApproxRates.one_le (rates : ApproxRates W eval P d r) (n : ℕ) : 1 ≤ balance d n := by
  induction n with
  | zero => exact (balance_zero _).ge
  | succ n ih =>
    rw [balance_succ]
    exact one_le_mul_of_one_le_of_one_le ih (rates n).one

theorem ApproxRates.carry (rates : ApproxRates W eval P d r) {q : Portfolio Φ R}
    (low : ∀ w ∈ W.atDay i, b ≤ value (eval w) q) :
    balance r (i + 1) * (value (P (i + 1)) q - b) ≤ balance r i * (value (P i) q - b) := by
  rw [balance_succ, mul_assoc]
  exact mul_le_mul_of_nonneg_left ((rates i).pay.2 q b low) (rates.nonneg i)

theorem ApproxRates.funded_zero (rates : ApproxRates W eval P d r) (ok : Admissible W eval P) :
    Funded W eval P (balance r) 0 := by
  refine ⟨rates.nonneg, fun _ _ _ low => rates.carry low, fun i q b low w hw => ?_⟩
  rw [zero_mul]
  exact mul_nonneg (rates.nonneg i) (sub_nonneg.mpr (ok i q b low ⟨w, hw⟩))

end Rati.LogicalInduction.Universal
