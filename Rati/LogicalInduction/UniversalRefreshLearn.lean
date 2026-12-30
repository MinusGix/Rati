/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRefresh

/-!
# Reconstructing safe forecasts from one scalar per day

When the total activity of the claims is bounded and unit-spread
portfolios have bounded individual positions, the most recent reply
to each question suffices. Summable errors may be adversarial. The
learner needs neither bound and no access to the target's other prices.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → ℕ → R} {P Q : Market ℕ R}
  {K V : R} {m n i : ℕ} {y z g : ℕ → R}

namespace Refresh

/-- One share of one coordinate per day. -/
noncomputable def coordinates (R : Type*) [Field R] : Probe ℕ R :=
  Probe.scan (fun j => Finsupp.single j 1)

theorem valid (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    (coordinates R).Valid :=
  Probe.scan_valid _

theorem dyadic_cost (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] :
    FiniteCost (fun i => (1 / 2 : R) ^ i) := by
  refine ⟨fun _ => by positivity, 2, fun n => ?_⟩
  have eq : (∑ i ∈ range n, (1 / 2 : R) ^ i) + 2 * (1 / 2 : R) ^ n = 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, pow_succ]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans_eq eq

variable [Archimedean R]

/-- With no further structural conditions the same queries always
identify the target among safe candidates on bounded claims. -/
theorem identifies (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ j, BoundedPayoff W eval (Finsupp.single j 1)) :
    (coordinates R).Identifies W eval := by
  apply Probe.scan_identifies live bounded
  intro P Q _ _ agree
  have same (T : Market ℕ R) : Dictionary.read T (fun j => Finsupp.single j 1) = T := by
    funext i j
    simp [Dictionary.read]
  have pay : Dictionary.payoff eval (fun j => Finsupp.single j 1) = eval := by
    funext w j
    simp [Dictionary.payoff]
  rwa [same P, same Q, pay] at agree

/-- Waiting until the day after a reply does not affect asymptotic
accuracy. We only need small remaining variation of the target. -/
theorem revisits (live : ∀ i, (W.atDay i).Nonempty)
    (bounded : ∀ j, BoundedPayoff W eval (Finsupp.single j 1))
    (var : FiniteVariation W eval P) (err : ∀ i, |y i - P i (slot i)| ≤ g i)
    (budget : FiniteCost g) (j m : ℕ) (ε : R) (pos : 0 < ε) :
    ∃ i ≥ m, |P i j - table y i j| ≤ ε := by
  obtain ⟨t, d, nn, width⟩ := bounded j
  obtain ⟨a, ta, small⟩ := var.small t (div_pos (half_pos pos) (by positivity : 0 < d + 1))
  obtain ⟨b, ab, hb⟩ := budget.small (max a m) (half_pos pos)
  let i := Nat.pair j b
  have bi : b ≤ i := Nat.right_le_pair ..
  have ai := (le_max_left ..).trans (ab.trans bi)
  have eq : slot i = j := by simp [slot, i]
  have left := (small.later ai).distance_nonneg (Nat.le_succ i) (live _)
    nn (width.mono (W.anti (ta.trans ai)))
  rw [value_single, value_single, one_mul, one_mul] at left
  have cost : d * (ε / 2 / (d + 1)) ≤ ε / 2 :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (by positivity)).trans_eq (mul_div_cancel₀ _ (by positivity))
  have right := (err i).trans (hb i bi)
  rw [eq, abs_sub_comm] at right
  refine ⟨i + 1, by omega, ?_⟩
  rw [← eq, latest, eq]
  exact (abs_sub_le _ (P i j) _).trans ((add_le_add (left.trans cost) right).trans_eq
    (add_halves _))

/-- A stronger guarantee than identification. The table is itself
a safe market and tracks the target uniformly over bounded portfolios. -/
theorem learns (h : ActivityBound W eval K)
    (readable : ∀ i (q : Portfolio ℕ R), Spread (W.atDay i) eval q 1 → ∀ j, |q j| ≤ 1)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P)
    (err : ∀ i, |y i - P i (slot i)| ≤ g i) (budget : FiniteCost g) :
    IsLogicalInductorStream W eval Set.univ (table y) ∧ Approaches W eval P (table y) := by
  obtain ⟨a, ok⟩ := (daily_of_safe safe).feasible
  have var := variation_of_li safe
  obtain ⟨b, V, limit⟩ := var
  have finite := variation h readable live (ok _ (le_max_left a b))
    (limit.later (le_max_right ..)) err budget
  exact reconstruct live safe h.position finite
    (revisits live h.position (variation_of_li safe) err budget)

theorem decodes (h : ActivityBound W eval K)
    (readable : ∀ i (q : Portfolio ℕ R), Spread (W.atDay i) eval q 1 → ∀ j, |q j| ≤ 1)
    (live : ∀ i, (W.atDay i).Nonempty) :
    (coordinates R).Decodes W eval table := by
  refine ⟨causal, fun _ safe y replies => learns h readable live safe ?_ (dyadic_cost R)⟩
  intro i
  simpa only [coordinates, Probe.scan, Probe.questions, value_single, one_mul, slot]
    using replies i

end Refresh
end Rati.LogicalInduction.Universal
