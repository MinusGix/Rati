/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPrefixCenters
import Rati.LogicalInduction.UniversalTwoDates

/-!
# Persistence and resolution can coexist with market impossibility

The prefix stream resolves every claim at the same geometric rate.
One constant vector covers each finite window at depth three. Over an
incomplete Archimedean field, even a changing market cannot be safe.

Once the remaining variation is at most one eighth, every singleton
price must be within a quarter of its weight of the compulsory half
weight. Centered prices also control the tails of every binary subseries.
By the dyadic completeness test, this single day's prices would already
supply every missing supremum. By contrast, the same evidence admits
a safe market on each countable sublanguage.
-/

namespace Rati.LogicalInduction.Universal.Prefix

open Finset
open Rati.LogicalInduction.Universal.Dyadic
  (Claim atom radius radius_pos remainder value_remainder partialPrice)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p : Claim → R} {P : Market Claim R} {K V : R} {i : ℕ}

theorem price_tail (center : Centered ((stream R).atDay i) payoff p K) (x : Claim) (n : ℕ) :
    |p x - partialPrice p x n| ≤ radius R n := by
  have nn := BooleanFrontier.centered_nonneg center (live R i)
  have floor := center.respects nn (Within.refl _ _ p (by positivity))
  have lo := floor (remainder R x n) (-radius R n)
    (fun _ hy => (abs_le.mp (tail hy x n)).1) (live R i)
  have hi := floor (-(remainder R x n)) (-radius R n)
    (fun _ hy => by rw [value_neg, neg_le_neg_iff]; exact (abs_le.mp (tail hy x n)).2) (live R i)
  rw [value_neg, neg_le_neg_iff] at hi
  rw [← value_remainder]
  exact abs_le.mpr ⟨lo, hi⟩

/-- Compare all singletons at the same starting date with their eventual
fixed payoffs. The maturity date can depend on the singleton. -/
theorem price_atom (var : VariationAt (stream R) payoff P i V)
    (deep : ∀ n ≥ i, Centered ((stream R).atDay n) payoff (P n) K) (k : ℕ) :
    |P i (atom k) - 1 / 2 * radius R (k + 1)| ≤ 2 * radius R (k + 1) * V := by
  let q : Portfolio Claim R := Finsupp.single (atom k) 1
  let n := max i (k + 1)
  have le : i ≤ n := le_max_left ..
  have late : k < n := le_max_right i (k + 1)
  have fixed (y) (hy : y ∈ (stream R).atDay n) :
      value (payoff y) q = 1 / 2 * radius R (k + 1) := by
    rw [value_single, one_mul, atom_payoff, hy.2 k late]
  have flat : Spread ((stream R).atDay n) payoff q 0 := by
    intro y hy z hz
    rw [fixed y hy, fixed z hz, sub_self]
  have eq := (deep n le).within_one (daily_center R n) (live R n) q 0 le_rfl flat
  rw [mul_zero, abs_nonpos_iff, sub_eq_zero] at eq
  have settled := eq.trans (fixed _ (possible R n))
  have pos := radius_pos (R := R) (k + 1)
  have wide : Spread ((stream R).atDay i) payoff q (2 * radius R (k + 1)) := by
    intro y hy z hz
    simp only [q, value_single, one_mul, atom_payoff]
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    linarith [(abs_le.mp (hy.1 k)).2, (abs_le.mp (hz.1 k)).1]
  have dist := var.distance le (live R n) (by positivity) wide
  rw [settled, value_single, one_mul, abs_sub_comm] at dist
  exact dist

variable [Archimedean R]

variable {Φ : Type*} (R)

theorem resolves_sub (f : Φ → Claim) :
    Resolves (stream R) (fun y x => payoff y (f x)) := by
  apply Resolves.of_claims
  intro x ε pos
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (half_pos pos) (by norm_num : (1 / 2 : R) < 1)
  change radius R n < ε / 2 at small
  exact ⟨n, fun _ hy _ hz => (width hy hz (f x)).trans (by linarith)⟩

theorem resolves : Resolves (stream R) payoff := resolves_sub R id

theorem balanced_iff (m : ℕ) {D : R} (pos : 0 < D) :
    Balanced (stream R) payoff m D ↔ 4 ≤ D :=
  ((resolves R).balanced_iff (fun n _ => live R n)
    (fun n _ => (daily_center R n).finiteUpside) pos).trans (persistsAt_iff R m D)

/-- The same stream admits safety for each countable collection of claims,
including the collection of all singletons. -/
theorem countable_safe [Countable Φ] (f : Φ → Claim) :
    ∃ P, IsLogicalInductorStream (stream R) (fun y x => payoff y (f x)) Set.univ P := by
  apply ((resolves_sub R f).exists_iff (Or.inl inferInstance)).mpr
  refine ⟨fun n => finiteUpside_of_bounded (fun x => ⟨1, fun _ hy => unit hy (f x)⟩),
    0, 4, by norm_num, fun i hi n hn q b B low high => ?_⟩
  have eq (y : World R) : value (payoff y) (q.mapDomain f) = value (fun x => payoff y (f x)) q := by
    simp only [Finsupp.mapDomain, Finsupp.sum, value_finset_sum, value_single]
    rfl
  simp_rw [← eq] at low high ⊢
  exact (persistsAt_iff R 0 4).mpr le_rfl i hi n hn _ b B low high

variable {R}

theorem complete_of_safe (safe : IsLogicalInductorStream (stream R) payoff Set.univ P) :
    HasSuprema R := by
  obtain ⟨a, K, _, deep⟩ := depth_of_li safe
  obtain ⟨i, hi, var⟩ := (variation_of_li safe).small a (show (0 : R) < 1 / 8 by norm_num)
  have prices := price_atom var (fun n hn => deep n (hi.trans hn))
  refine Dyadic.complete_of_series (by norm_num : (0 : R) < 8) ?_ ?_ (price_tail (deep i hi))
  · intro k
    have eq : radius R k = 2 * radius R (k + 1) := by unfold radius; rw [pow_succ]; ring
    linarith only [eq, (abs_le.mp (prices k)).1]
  intro k
  linarith only [(abs_le.mp (prices k)).2, radius_pos (R := R) (k + 1)]

theorem no_market (gap : ¬ HasSuprema R) :
    ¬ ∃ P, IsLogicalInductorStream (stream R) payoff Set.univ P :=
  fun ⟨_, safe⟩ => gap (complete_of_safe safe)

theorem exists_iff_complete :
    (∃ P, IsLogicalInductorStream (stream R) payoff Set.univ P) ↔ HasSuprema R := by
  refine ⟨fun ⟨_, safe⟩ => complete_of_safe safe, fun lub => ?_⟩
  obtain ⟨p, safe⟩ := (fixed_exists_iff (W := stream R) (eval := payoff) lub).mpr
    ⟨fun n => (daily_center R n).finiteUpside, 0, 4, by norm_num, balanced R 0⟩
  exact ⟨fun _ => p, safe⟩

/-- Simultaneous failure of the existence converses for resolving and
persistent evidence, even with common prices on each finite window. -/
theorem rational_counterexample :
    Countable (World ℚ) ∧ ¬ Countable Claim ∧
    (∀ n, ((stream ℚ).atDay n).Nonempty) ∧
    (∀ y ∈ (stream ℚ).atDay 0, ∀ x, |payoff y x| ≤ 1) ∧
    Resolves (stream ℚ) payoff ∧ Persists (stream ℚ) payoff ∧
    (∀ n, Centered ((stream ℚ).atDay n) payoff (quote ℚ n) 1) ∧
    (∀ n i, i ≤ n → Centered ((stream ℚ).atDay i) payoff (quote ℚ n) 3) ∧
    (∀ m, Balanced (stream ℚ) payoff m 4) ∧
    ¬ ∃ P, IsLogicalInductorStream (stream ℚ) payoff Set.univ P :=
  ⟨countable_world, Dyadic.not_countable_claims, live ℚ, fun _ hy => unit hy,
    resolves ℚ, persists ℚ, daily_center ℚ, fun _ _ => window_center ℚ, balanced ℚ,
    no_market fun lub => Dyadic.no_market (Dyadic.exists_iff_complete.mpr lub)⟩

end Rati.LogicalInduction.Universal.Prefix
