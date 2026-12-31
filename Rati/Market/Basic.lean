/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# Markets in General

Several constructions in this library rest on the same idea. Many predictors bet against each
other, and prices are set so that they cannot all win together. Then none of them can win much, and
so the prices are about as good as the best predictor. This file states the idea once, without
saying what the bets are about or how the prices are found.

* **`Run`** records one run of a market: the starting wealth of each trader, the factor by which
  each round multiplies it, and a tax that is handed out again.
* **`Clears`**: no round creates wealth. This is all that is asked of the prices.
* **`Clears.wealth_le`**: then no trader ever holds more than all held at the start.
* **`Clears.growth_le`**: so no trader beats the market by more than the inverse of its share.
* **`Clears.growth_from_le`**: with a small tax this holds from every round on, not only from the
  first.
* **`weighing_clears`**: every rule that multiplies weights and divides by their average is a market
  that clears. Bayes' rule and multiplicative weights are examples.
* **`share_mul_prod_le`**: the average keeps up with every trader. For likelihoods this says that a
  mixture predicts almost as well as each of its parts.

`Instances` shows that logical induction and the trackers of `TrackerMarket` fit in. `Exploitation`
asks who can take advantage of such prices, and `Caution` what to do where one mistake is too many.
-/

namespace Rati.Market

open scoped BigOperators

variable {I R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- One run of a market, whatever the traders bet on and however the prices are made. All that is
recorded is what happens to wealth. -/
structure Run (I R : Type*) where
  /-- Wealth at the start. -/
  share : I → R
  /-- Round `t` multiplies the wealth of trader `i` by `factor t i`. -/
  factor : ℕ → I → R
  /-- After round `t` this part of all wealth is handed out again, in proportion to `share`. -/
  tax : ℕ → R

namespace Run

/-- Wealth of the traders before round `t`. -/
def wealth (M : Run I R) : ℕ → I → R
  | 0 => M.share
  | t + 1 => fun i => (1 - M.tax t) * (M.wealth t i * M.factor t i) + M.tax t * M.share i

/-- What a trader's wealth would have grown by from round `m` until round `t` without the tax. -/
def growth (M : Run I R) (i : I) (m t : ℕ) : R := ∏ s ∈ Finset.Ico m t, M.factor s i

variable [Fintype I]

/-- A market **clears** when no round creates wealth: the prices are such that, whatever happens,
the gains of some traders are paid by the losses of others. This is the one thing asked of whoever
makes the prices. -/
structure Clears (M : Run I R) : Prop where
  share_pos : ∀ i, 0 < M.share i
  factor_nonneg : ∀ t i, 0 ≤ M.factor t i
  tax_unit : ∀ t, 0 ≤ M.tax t ∧ M.tax t ≤ 1
  no_creation : ∀ t, ∑ i, M.wealth t i * M.factor t i ≤ ∑ i, M.wealth t i

variable {M : Run I R}

omit [Fintype I] in
theorem wealth_nonneg (h0 : ∀ i, 0 ≤ M.share i) (h1 : ∀ t i, 0 ≤ M.factor t i)
    (h2 : ∀ t, 0 ≤ M.tax t ∧ M.tax t ≤ 1) (t : ℕ) (i : I) : 0 ≤ M.wealth t i := by
  induction t with
  | zero => exact h0 i
  | succ t ih =>
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr (h2 t).2) (mul_nonneg ih (h1 t i)))
      (mul_nonneg (h2 t).1 (h0 i))

theorem Clears.wealth_nonneg (h : M.Clears) (t : ℕ) (i : I) : 0 ≤ M.wealth t i :=
  Run.wealth_nonneg (fun i => (h.share_pos i).le) h.factor_nonneg h.tax_unit t i

/-- **Nobody Gets Rich, Together**: in a market that clears, all traders together never hold more
than at the start. -/
theorem Clears.total_le (h : M.Clears) (t : ℕ) : ∑ i, M.wealth t i ≤ ∑ i, M.share i := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    calc ∑ i, M.wealth (t + 1) i = (1 - M.tax t) * ∑ i, M.wealth t i * M.factor t i +
          M.tax t * ∑ i, M.share i := by
          simp only [wealth, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ (1 - M.tax t) * ∑ i, M.share i + M.tax t * ∑ i, M.share i :=
          add_le_add_left (mul_le_mul_of_nonneg_left ((h.no_creation t).trans ih)
            (sub_nonneg.mpr (h.tax_unit t).2)) _
      _ = ∑ i, M.share i := by ring

/-- **Nobody Gets Rich, Alone**: so no single trader ever holds more than all held at the start. -/
theorem Clears.wealth_le (h : M.Clears) (t : ℕ) (i : I) : M.wealth t i ≤ ∑ i, M.share i :=
  (Finset.single_le_sum (fun i _ => h.wealth_nonneg t i) (Finset.mem_univ i)).trans (h.total_le t)

omit [Fintype I] in
/-- Wealth is at least what is left of earlier wealth after growth and tax. -/
theorem wealth_ge (h0 : ∀ i, 0 ≤ M.share i) (h1 : ∀ t i, 0 ≤ M.factor t i)
    (h2 : ∀ t, 0 ≤ M.tax t ∧ M.tax t ≤ 1) (i : I) {m t : ℕ} (hmt : m ≤ t) :
    M.wealth m i * (∏ s ∈ Finset.Ico m t, (1 - M.tax s)) * M.growth i m t ≤ M.wealth t i := by
  induction t, hmt using Nat.le_induction with
  | base => simp [growth]
  | succ t hmt ih =>
    rw [growth, Finset.prod_Ico_succ_top hmt, Finset.prod_Ico_succ_top hmt, wealth]
    have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ih (h1 t i))
      (sub_nonneg.mpr (h2 t).2)
    have h4 := mul_nonneg (h2 t).1 (h0 i)
    rw [growth] at h3
    calc _ = (1 - M.tax t) * (M.wealth m i * (∏ s ∈ Finset.Ico m t, (1 - M.tax s)) *
          (∏ s ∈ Finset.Ico m t, M.factor s i) * M.factor t i) := by ring
      _ ≤ _ := h3.trans (le_add_of_nonneg_right h4)

/-- **No Trader Beats the Market by More Than Its Share**: without tax, the wealth of a trader has
grown by a factor of at most `1 / share i`, when all shares add up to `1`. -/
theorem Clears.growth_le (h : M.Clears) (htax : ∀ t, M.tax t = 0) (i : I) (t : ℕ) :
    M.share i * M.growth i 0 t ≤ ∑ i, M.share i := by
  have h1 := wealth_ge (fun i => (h.share_pos i).le) h.factor_nonneg h.tax_unit i (Nat.zero_le t)
  simp only [htax, sub_zero, Finset.prod_const_one, mul_one] at h1
  exact h1.trans (h.wealth_le t i)

/-- The part of all wealth that is handed out again after round `t`, to give every trader a new
start. -/
def freshStart (t : ℕ) : R := 1 / ((t : R) + 2) ^ 2

theorem freshStart_unit (t : ℕ) : 0 ≤ (freshStart t : R) ∧ (freshStart t : R) ≤ 1 := by
  have h : (0 : R) ≤ t := Nat.cast_nonneg t
  refine ⟨by unfold freshStart; positivity, ?_⟩
  rw [freshStart, div_le_one (by positivity)]
  nlinarith

private theorem prod_freshStart {m t : ℕ} (hmt : m ≤ t) :
    ∏ s ∈ Finset.Ico m t, (1 - (freshStart s : R)) =
      ((m : R) + 1) * (t + 2) / ((m + 2) * (t + 1)) := by
  induction t, hmt using Nat.le_induction with
  | base =>
    have h : (0 : R) ≤ m := Nat.cast_nonneg m
    rw [Finset.Ico_self, Finset.prod_empty, eq_comm, div_eq_one_iff_eq (by positivity)]
    ring
  | succ t hmt ih =>
    have h : (0 : R) ≤ m := Nat.cast_nonneg m
    have h' : (0 : R) ≤ t := Nat.cast_nonneg t
    rw [Finset.prod_Ico_succ_top hmt, ih, freshStart]
    push_cast
    have h1 : (m : R) + 2 ≠ 0 := by positivity
    have h2 : (t : R) + 1 ≠ 0 := by positivity
    have h3 : (t : R) + 2 ≠ 0 := by positivity
    have h4 : (t : R) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- **No Trader Beats the Market for Long at Any Time**: when the part `freshStart t` of all wealth
is handed out again after round `t`, the growth of every trader is bounded from every round `m` on,
and not only from the start. The price is a factor `(m + 1) * (m + 2)`. -/
theorem Clears.growth_from_le (h : M.Clears) (htax : ∀ t, M.tax t = freshStart t) (i : I)
    {m t : ℕ} (hmt : m ≤ t) :
    M.share i * M.growth i m t ≤ (m + 1) * (m + 2) * ∑ i, M.share i := by
  have hs := h.share_pos i
  have hm : (0 : R) ≤ m := Nat.cast_nonneg m
  have ht : (0 : R) ≤ t := Nat.cast_nonneg t
  have hG : 0 ≤ M.growth i m t := Finset.prod_nonneg fun s _ => h.factor_nonneg s i
  -- Every trader holds at least a small part of its share at any time.
  have hfloor : M.share i / ((m : R) + 1) ^ 2 ≤ M.wealth m i := by
    cases m with
    | zero => simp [wealth]
    | succ m =>
      have h1 := mul_nonneg (sub_nonneg.mpr (h.tax_unit m).2)
        (mul_nonneg (h.wealth_nonneg m i) (h.factor_nonneg m i))
      rw [wealth]
      refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left h1)
      rw [htax, freshStart]
      push_cast
      ring
  have h1 := wealth_ge (fun i => (h.share_pos i).le) h.factor_nonneg h.tax_unit i hmt
  have h2 : ∏ s ∈ Finset.Ico m t, (1 - M.tax s) =
      ((m : R) + 1) * (t + 2) / ((m + 2) * (t + 1)) := by
    simp only [htax]
    exact prod_freshStart hmt
  rw [h2] at h1
  have h3 : 1 / (((m : R) + 1) * (m + 2)) ≤
      1 / ((m : R) + 1) ^ 2 * (((m : R) + 1) * (t + 2) / ((m + 2) * (t + 1))) := by
    rw [div_mul_div_comm, one_mul, div_le_div_iff₀ (by positivity) (by positivity)]
    have : ((m : R) + 1) ^ 2 * ((m + 2) * (t + 1)) ≤ ((m : R) + 1) ^ 2 * ((m + 2) * (t + 2)) := by
      gcongr
      linarith
    linarith
  have h4 : M.share i * M.growth i m t * (1 / (((m : R) + 1) * (m + 2))) ≤ ∑ i, M.share i := by
    refine le_trans ?_ (h1.trans (h.wealth_le t i))
    calc _ ≤ M.share i * M.growth i m t *
          (1 / ((m : R) + 1) ^ 2 * (((m : R) + 1) * (t + 2) / ((m + 2) * (t + 1)))) :=
          mul_le_mul_of_nonneg_left h3 (mul_nonneg hs.le hG)
      _ = M.share i / ((m : R) + 1) ^ 2 * (((m : R) + 1) * (t + 2) / ((m + 2) * (t + 1))) *
            M.growth i m t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hfloor (by positivity)) hG
  rw [mul_one_div, div_le_iff₀ (by positivity)] at h4
  linarith

/-! ## Any way of weighing is a market -/

/-- Weights that are multiplied by `gain t i` in round `t`. -/
def weight (share : I → R) (gain : ℕ → I → R) (t : ℕ) (i : I) : R :=
  share i * ∏ s ∈ Finset.range t, gain s i

/-- The average of `gain t`, taken with the weights so far. This is the price of round `t`. -/
def average (share : I → R) (gain : ℕ → I → R) (t : ℕ) : R :=
  (∑ i, weight share gain t i * gain t i) / ∑ i, weight share gain t i

/-- The market in which everybody pays the average for what they get. -/
def weighing (share : I → R) (gain : ℕ → I → R) : Run I R where
  share := share
  factor t i := gain t i / average share gain t
  tax _ := 0

variable [Nonempty I] {share : I → R} {gain : ℕ → I → R}

omit [Fintype I] [Nonempty I] in
theorem weight_pos (hs : ∀ i, 0 < share i) (hg : ∀ t i, 0 < gain t i) (t : ℕ) (i : I) :
    0 < weight share gain t i := mul_pos (hs i) (Finset.prod_pos fun s _ => hg s i)

theorem average_pos (hs : ∀ i, 0 < share i) (hg : ∀ t i, 0 < gain t i) (t : ℕ) :
    0 < average share gain t :=
  div_pos (Finset.sum_pos (fun i _ => mul_pos (weight_pos hs hg t i) (hg t i))
    Finset.univ_nonempty) (Finset.sum_pos (fun i _ => weight_pos hs hg t i) Finset.univ_nonempty)

/-- In the market made by weighing, wealth is weight, scaled to a constant total. -/
theorem weighing_wealth (hs : ∀ i, 0 < share i) (hg : ∀ t i, 0 < gain t i) (t : ℕ) (i : I) :
    (weighing share gain).wealth t i * ∏ s ∈ Finset.range t, average share gain s =
      weight share gain t i := by
  induction t with
  | zero => simp [wealth, weighing, weight]
  | succ t ih =>
    have ha := (average_pos hs hg t).ne'
    rw [Finset.prod_range_succ, wealth]
    simp only [weighing, sub_zero, one_mul, zero_mul, add_zero] at ih ⊢
    calc _ = (weighing share gain).wealth t i * (∏ s ∈ Finset.range t, average share gain s) *
          gain t i := by
          simp only [weighing]
          field_simp
      _ = _ := by
          simp only [weighing]
          rw [ih, weight, weight, Finset.prod_range_succ, mul_assoc]

/-- **Any Weighing Clears**: Bayes' rule, multiplicative weights and every other way of multiplying
weights and dividing by the average is a market that clears. -/
theorem weighing_clears (hs : ∀ i, 0 < share i) (hg : ∀ t i, 0 < gain t i) :
    (weighing share gain).Clears where
  share_pos := hs
  factor_nonneg t i := div_nonneg (hg t i).le (average_pos hs hg t).le
  tax_unit _ := ⟨le_rfl, zero_le_one⟩
  no_creation t := by
    set A := ∏ s ∈ Finset.range t, average share gain s with hA
    have hApos : 0 < A := Finset.prod_pos fun s _ => average_pos hs hg s
    have hw : ∀ i, (weighing share gain).wealth t i = weight share gain t i / A := fun i => by
      rw [eq_div_iff hApos.ne']
      exact weighing_wealth hs hg t i
    have hW : (0 : R) < ∑ i, weight share gain t i :=
      Finset.sum_pos (fun i _ => weight_pos hs hg t i) Finset.univ_nonempty
    have hWg : (0 : R) < ∑ i, weight share gain t i * gain t i :=
      Finset.sum_pos (fun i _ => mul_pos (weight_pos hs hg t i) (hg t i)) Finset.univ_nonempty
    refine le_of_eq ?_
    simp only [hw]
    calc _ = (∑ i, weight share gain t i * gain t i) / A / average share gain t := by
          rw [Finset.sum_div, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [weighing]
          ring
      _ = _ := by
          rw [average, ← Finset.sum_div]
          field_simp

/-- **The Average Keeps Up with Everybody**: the averages multiply to at least the share of any
trader times its own product. For likelihoods this says that a Bayesian mixture predicts almost as
well as each of its parts. For `1 - η * loss` it is the regret bound of multiplicative weights. -/
theorem share_mul_prod_le (hs : ∀ i, 0 < share i) (hg : ∀ t i, 0 < gain t i) (t : ℕ) (i : I) :
    share i * ∏ s ∈ Finset.range t, gain s i ≤
      (∑ i, share i) * ∏ s ∈ Finset.range t, average share gain s := by
  have h1 := (weighing_clears hs hg).wealth_le t i
  have h2 := mul_le_mul_of_nonneg_right h1
    (Finset.prod_nonneg fun s (_ : s ∈ Finset.range t) => (average_pos hs hg s).le)
  rwa [weighing_wealth hs hg t i] at h2

end Run

end Rati.Market
