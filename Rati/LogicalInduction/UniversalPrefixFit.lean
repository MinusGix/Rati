/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalPrefix
import Rati.LogicalInduction.UniversalFutureFloors

/-!
# A quarter of current spread is the exact price of incompleteness

In the prefix market the compulsory coefficients of later dates lie
halfway between zero and the positive extreme of each free coordinate.
Their displacement from today's quote costs at most one quarter of any
portfolio's spread. A single newly fixed coefficient attains this ratio.

Any better fit would assign uniformly positive dyadic prices to all
singletons and approximate every binary subseries with a geometric tail.
After halving prices the dyadic completeness test applies. Thus delaying
the fitting date cannot reduce the error on an incomplete field.
-/

namespace Rati.LogicalInduction.Universal.Prefix

open Rati.LogicalInduction.Universal.Dyadic
  (Claim atom radius radius_pos remainder value_remainder)

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {i n : ℕ} {ε : R} {p : Claim → R}

/-- Move twice as far in either direction as the later compulsory
coefficients. Both displacements still give possible worlds today. -/
private theorem displaced (le : i ≤ n) {a : R} (small : |a| ≤ 2) :
    sample R i + a • (sample R n - sample R i) ∈ (stream R).atDay i := by
  have fixed (j) (hj : j < i) :
      (sample R i + a • (sample R n - sample R i)) j = 1 / 2 := by
    simp [sample_apply, hj, hj.trans_le le]
  refine ⟨fun j => ?_, fixed⟩
  rcases lt_or_ge j i with early | late
  · rw [fixed j early]
    norm_num
  simp only [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.sub_apply, smul_eq_mul,
    sample_apply, ite_eq_right late.not_gt, sub_zero, zero_add]
  split
  · rw [abs_mul, abs_of_pos (by norm_num : (0 : R) < 1 / 2)]
    linarith
  simp

theorem quote_within (le : i ≤ n) :
    Within ((stream R).atDay i) payoff (quote R i) (quote R n) (1 / 4) := by
  intro q d _ width
  have affine (a : R) :
      payoff (sample R i + a • (sample R n - sample R i)) =
        quote R i + a • (quote R n - quote R i) := by
    funext x
    simp only [payoff, quote, sub_eq_add_neg, value_add, value_smul, value_neg,
      Pi.add_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]
  have up := displaced le (by norm_num : |(2 : R)| ≤ 2)
  have down := displaced le (by norm_num : |(-2 : R)| ≤ 2)
  have left := width _ down _ up
  have right := width _ up _ down
  simp only [affine, value_add_left, value_smul_left, value_sub_left] at left right
  rw [abs_le]
  constructor <;> linarith

theorem quote_futureFit (i : ℕ) (enough : 1 / 4 ≤ ε) :
    FutureFit (stream R) payoff i ε (quote R i) := by
  intro q d hd width n le b low
  have lim := (quote_within le).mono enough q d hd width
  have test : b ≤ value (quote R n) q := low _ (possible R n)
  linarith [(abs_le.mp lim).1]

/-- Test a singleton and its short sale at the date it becomes fixed. -/
theorem fit_atom (fit : FutureFit (stream R) payoff i ε p) (k : ℕ) :
    |p (atom k) - 1 / 2 * radius R (k + 1)| ≤ ε * (2 * radius R (k + 1)) := by
  let q : Portfolio Claim R := Finsupp.single (atom k) 1
  let n := max i (k + 1)
  have le : i ≤ n := le_max_left ..
  have late : k < n := le_max_right i (k + 1)
  have fixed (y) (hy : y ∈ (stream R).atDay n) :
      value (payoff y) q = 1 / 2 * radius R (k + 1) := by
    rw [value_single, one_mul, atom_payoff, hy.2 k late]
  have pos := radius_pos (R := R) (k + 1)
  have wide : Spread ((stream R).atDay i) payoff q (2 * radius R (k + 1)) := by
    intro y hy z hz
    simp only [q, value_single, one_mul, atom_payoff]
    rw [← sub_mul]
    refine mul_le_mul_of_nonneg_right ?_ pos.le
    linarith [(abs_le.mp (hy.1 k)).2, (abs_le.mp (hz.1 k)).1]
  have lo := fit q _ (by positivity) wide n le _ (fun y hy => (fixed y hy).ge)
  have hi := fit (-q) _ (by positivity) wide.neg n le (-(1 / 2 * radius R (k + 1)))
    (fun y hy => by rw [value_neg, fixed y hy])
  simp only [value_neg, q, value_single, one_mul] at lo hi
  rw [abs_le]
  constructor <;> linarith

/-- The first free coordinate witnesses sharpness of the proposed quote
on every ordered field. -/
theorem quote_futureFit_iff (i : ℕ) :
    FutureFit (stream R) payoff i ε (quote R i) ↔ 1 / 4 ≤ ε := by
  refine ⟨fun fit => ?_, quote_futureFit i⟩
  have bound := (abs_le.mp (fit_atom fit i)).1
  rw [quote, atom_payoff, sample_apply, ite_eq_right (lt_irrefl i)] at bound
  apply le_of_mul_le_mul_right _ (radius_pos (R := R) (i + 1))
  linarith

theorem fit_tail (fit : FutureFit (stream R) payoff i ε p) (x : Claim) (n : ℕ) :
    |value p (remainder R x n)| ≤ (1 + 2 * ε) * radius R n := by
  have pos := radius_pos (R := R) n
  have width : Spread ((stream R).atDay i) payoff (remainder R x n) (2 * radius R n) := by
    intro y hy z hz
    linarith [(abs_le.mp (tail hy x n)).2, (abs_le.mp (tail hz x n)).1]
  have lo := fit _ _ (by positivity) width i le_rfl (-radius R n)
    (fun _ hy => (abs_le.mp (tail hy x n)).1)
  have hi := fit _ _ (by positivity) width.neg i le_rfl (-radius R n)
    (fun _ hy => by rw [value_neg, neg_le_neg_iff]; exact (abs_le.mp (tail hy x n)).2)
  rw [value_neg] at hi
  rw [abs_le]
  constructor <;> linarith

/-- On a complete field, one price vector satisfies every future floor
exactly at every starting date. -/
theorem exact_futureFit (lub : HasSuprema R) :
    ∃ p, ∀ i, FutureFit (stream R) payoff i 0 p := by
  obtain ⟨p, center⟩ := (balanced R 0).fixed lub (by norm_num)
    (fun j _ => (daily_center R j).finiteUpside)
  refine ⟨p, fun _ q _ _ _ n _ b low => ?_⟩
  rw [zero_mul, add_zero]
  exact (center n (Nat.zero_le n)).respects (by norm_num) (Within.refl _ _ p (by norm_num))
    q b low (live R n)

variable [Archimedean R]

/-- Any strictly smaller error forces a uniform positive lower bound
on every singleton relative to its weight. Halving all prices absorbs
the error on the remainder portfolios. -/
theorem complete_of_futureFit (fit : FutureFit (stream R) payoff i ε p) (small : ε < 1 / 4) :
    HasSuprema R := by
  have pos : 0 < 1 / 2 - 2 * ε := by linarith
  refine Dyadic.complete_of_series (p := (1 / 2 : R) • p)
    (div_pos (by norm_num : (0 : R) < 4) pos) ?_ ?_ ?_
  · intro k
    have eq : radius R k = 2 * radius R (k + 1) := by unfold radius; rw [pow_succ]; ring
    rw [eq, div_mul_eq_mul_div, le_div_iff₀ pos, Pi.smul_apply, smul_eq_mul]
    linarith only [(abs_le.mp (fit_atom fit k)).1]
  · intro k
    rw [Pi.smul_apply, smul_eq_mul]
    have rp := radius_pos (R := R) (k + 1)
    linarith only [rp, mul_lt_mul_of_pos_right small rp, (abs_le.mp (fit_atom fit k)).2]
  intro x n
  rw [← value_remainder, value_smul_left, abs_mul, abs_of_pos (by norm_num : (0 : R) < 1 / 2)]
  have rp := radius_pos (R := R) n
  linarith only [rp, mul_lt_mul_of_pos_right small rp, fit_tail fit x n]

/-- Exact classification at an arbitrary date and tolerance. -/
theorem futureFit_criterion (i : ℕ) (ε : R) :
    (∃ p, FutureFit (stream R) payoff i ε p) ↔ 0 ≤ ε ∧ (HasSuprema R ∨ 1 / 4 ≤ ε) := by
  constructor
  · rintro ⟨p, fit⟩
    have nn := fit 0 1 zero_le_one (by intro w _ v _; simp) i le_rfl 0 (by simp)
    exact ⟨by simpa using nn, or_iff_not_imp_right.mpr fun h =>
      complete_of_futureFit fit (lt_of_not_ge h)⟩
  rintro ⟨nn, lub | large⟩
  · obtain ⟨p, exactFit⟩ := exact_futureFit lub
    refine ⟨p, fun q d hd width n le b low => ?_⟩
    have lim := exactFit i q d hd width n le b low
    rw [zero_mul, add_zero] at lim
    exact lim.trans (le_add_of_nonneg_right (mul_nonneg nn hd))
  exact ⟨_, quote_futureFit i large⟩

/-- Incomplete fields have a positive minimum error, independent of how
many coefficients are already fixed. -/
theorem futureFit_iff (gap : ¬ HasSuprema R) (i : ℕ) (ε : R) :
    (∃ p, FutureFit (stream R) payoff i ε p) ↔ 1 / 4 ≤ ε := by
  rw [futureFit_criterion, or_iff_right gap]
  exact and_iff_right_of_imp (fun h => le_trans (by norm_num) h)

end Rati.LogicalInduction.Universal.Prefix
