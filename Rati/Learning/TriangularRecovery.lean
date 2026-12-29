/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.FinExtrema
import Rati.Learning.Occupation

/-! # Recovering coefficients from noisy triangular equations

The lower-order coefficients may have arbitrarily large loadings.
At horizon n, correct each prefix m ≤ n with the latest lower-order
estimates. Select the prefix with smallest propagated error scale.
Unknown multiplicative constants can vary by row and sample path.
-/

noncomputable section
namespace Rati.Learning.Triangular
open Rati.Math Filter Set
open scoped Topology

structure Estimate where
  value : ℝ
  radius : ℝ
  nonneg : 0 ≤ radius

structure System where
  obs : ℕ → ℕ → ℝ
  scale : ℕ → ℕ → ℝ
  loading : (k : ℕ) → Fin k → ℕ → ℝ
  nonneg : ∀ k m, 0 ≤ scale k m

variable {S T : System} {n m k : ℕ} {x : ℕ → ℝ} {C : ℝ}

def best (a : Fin (n + 1) → Estimate) :=
  a (finMin_exists (fun i => (a i).radius)).choose

theorem best_le (a : Fin (n + 1) → Estimate) (i : Fin (n + 1)) :
    (best a).radius ≤ (a i).radius :=
  (finMin_exists (fun j => (a j).radius)).choose_spec.ge.trans (finMin_le _ i)

def System.correct (S : System) (k m : ℕ) (a : Fin k → Estimate) : Estimate where
  value := S.obs k m - ∑ j, S.loading k j m * (a j).value
  radius := S.scale k m + ∑ j, |S.loading k j m| * (a j).radius
  nonneg := add_nonneg (S.nonneg _ _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (abs_nonneg _) (a j).nonneg)

/-- Lower-order estimates use the entire current record, even
when the selected equation comes from a much earlier prefix. -/
def System.fit (S : System) (n k : ℕ) : Estimate :=
  best (n := n) (fun i => S.correct k i (fun j => S.fit n j))
termination_by k
decreasing_by exact j.isLt

theorem System.fit_congr
    (ho : ∀ k m, m ≤ n → S.obs k m = T.obs k m)
    (hs : ∀ k m, m ≤ n → S.scale k m = T.scale k m)
    (hl : ∀ k j m, m ≤ n → S.loading k j m = T.loading k j m) (k : ℕ) :
    S.fit n k = T.fit n k := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    rw [System.fit.eq_def S, System.fit.eq_def T]
    congr 1
    funext i
    have he : (fun j : Fin k => S.fit n j) = fun j : Fin k => T.fit n j :=
      funext fun j => ih j j.isLt
    have hi := Nat.lt_succ_iff.mp i.isLt
    rw [he]
    simp only [System.correct, ho k i hi, hs k i hi, fun j => hl k j i hi]

/-- The k-th equation has diagonal coefficient one and involves
only the k unknowns of smaller index. -/
def System.residual (S : System) (x : ℕ → ℝ) (k m : ℕ) :=
  S.obs k m - ∑ j, S.loading k j m * x j - x k

def System.accurate (S : System) (x : ℕ → ℝ) (k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ m, |S.residual x k m| ≤ C * S.scale k m

theorem System.correct_bound {a : Fin k → Estimate}
    (h : |S.residual x k m| ≤ C * S.scale k m)
    (ha : ∀ j, |(a j).value - x j| ≤ C * (a j).radius) :
    |(S.correct k m a).value - x k| ≤ C * (S.correct k m a).radius := by
  have he : (S.correct k m a).value - x k = S.residual x k m -
      ∑ j, S.loading k j m * ((a j).value - x j) := by
    simp only [System.correct, System.residual, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [he, System.correct, mul_add, Finset.mul_sum]
  refine (abs_sub _ _).trans (add_le_add h ((Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun j _ => ?_)))
  rw [abs_mul, mul_left_comm C]
  exact mul_le_mul_of_nonneg_left (ha j) (abs_nonneg _)

theorem System.fit_bound (h : ∀ j ≤ k, S.accurate x j) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |(S.fit n k).value - x k| ≤ C * (S.fit n k).radius := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    obtain ⟨D, hD, hd⟩ := h k le_rfl
    have he (j : Fin k) := ih j j.isLt (fun i hi => h i (hi.trans j.isLt.le))
    choose A _ ha using he
    obtain ⟨B, hb⟩ := (finite_range A).bddAbove
    refine ⟨max D B, hD.trans (le_max_left _ _), fun n => ?_⟩
    rw [System.fit, best]
    apply System.correct_bound
    · exact (hd _).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (S.nonneg _ _))
    intro j
    exact (ha j n).trans (mul_le_mul_of_nonneg_right
      ((hb (mem_range_self j)).trans (le_max_right _ _)) (S.fit n j).nonneg)

theorem System.radius_tendsto (h : ∀ j ≤ k, Tendsto (S.scale j) atTop (𝓝 0)) :
    Tendsto (fun n => (S.fit n k).radius) atTop (𝓝 0) := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    refine tendsto_order.mpr ⟨fun a ha => Eventually.of_forall fun n =>
      ha.trans_le (S.fit n k).nonneg, fun b hb => ?_⟩
    obtain ⟨m, hm⟩ := ((h k le_rfl).eventually (gt_mem_nhds hb)).exists
    have he (j : Fin k) := ih j j.isLt (fun i hi => h i (hi.trans j.isLt.le))
    have ht : Tendsto (fun n => (S.correct k m (fun j => S.fit n j)).radius)
        atTop (𝓝 (S.scale k m)) := by
      simpa only [System.correct, mul_zero, Finset.sum_const_zero, add_zero] using
        (tendsto_finsetSum Finset.univ fun j _ =>
          (he j).const_mul |S.loading k j m|).const_add (S.scale k m)
    filter_upwards [eventually_ge_atTop m, ht.eventually (gt_mem_nhds hm)] with n hn hb'
    rw [System.fit]
    exact (best_le _ ⟨m, Nat.lt_succ_iff.mpr hn⟩).trans_lt hb'

/-- No relative rate condition between the rows is required. -/
theorem System.fit_tendsto (h : ∀ j ≤ k, S.accurate x j)
    (ht : ∀ j ≤ k, Tendsto (S.scale j) atTop (𝓝 0)) :
    Tendsto (fun n => (S.fit n k).value) atTop (𝓝 (x k)) := by
  obtain ⟨C, _, hc⟩ := S.fit_bound h
  rw [← tendsto_sub_nhds_zero_iff]
  refine squeeze_zero_norm (fun n => ?_) (by simpa using (S.radius_tendsto ht).const_mul C)
  rw [Real.norm_eq_abs]
  exact hc n

theorem System.fit_test (h : ∀ j ≤ k, S.accurate x j)
    (ht : ∀ j ≤ k, Tendsto (S.scale j) atTop (𝓝 0)) (b : ℝ) :
    ∀ᶠ n in atTop, ((S.fit n k).value - b) ^ 2 ≤ (S.fit n k).radius ↔ x k = b := by
  have hr := S.radius_tendsto ht
  by_cases he : x k = b
  · subst b
    obtain ⟨C, _, hc⟩ := S.fit_bound h
    have hz := hr.const_mul (C ^ 2)
    rw [mul_zero] at hz
    filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with n hn
    refine iff_of_true ?_ rfl
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hc n) 2
    rw [sq_abs, mul_pow, sq (S.fit n k).radius, ← mul_assoc] at hh
    exact hh.trans (mul_le_of_le_one_left (S.fit n k).nonneg hn.le)
  have hz := ((S.fit_tendsto h ht).sub_const b).pow 2
  filter_upwards [hr.eventually_lt hz (sq_pos_of_ne_zero (sub_ne_zero.mpr he))] with n hn
  exact iff_of_false hn.not_ge he

end Rati.Learning.Triangular
