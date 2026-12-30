/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionFit
import Rati.LogicalInduction.ForecastContrarian

/-!
# Pathwise cost of learning a separate bias in each concept

The labels can depend on the observed past. The fitted benchmark uses
one Bernoulli parameter per occupied label, chosen after seeing the data.
The forecast is causal. The same half-logarithmic cost is unavoidable
up to one nat per label even with no computation limit.
-/

noncomputable section
namespace Rati.SLT.Disclosure.Coding

open Rati.LogicalInduction Forecast Forecast.Routing BitCost Real Finset

def used (s : Router) (w : Word) : Finset ℕ :=
  (range w.length).image fun j => s (w.take j)

def fitted (s : Router) (w : Word) : ℝ :=
  ∑ i ∈ used s w, fit (record s i w)

def cost (s : Router) (w : Word) : ℝ :=
  ∑ i ∈ used s w, penalty (record s i w).length

def netFit (s : Router) (w : Word) := fitted s w - cost s w

def earnings (f : Rule) (w : Word) := log (capital coin f w : ℝ)

theorem factor_used (s : Router) (w : Word) :
    capital coin (partition s) w = ∏ i ∈ used s w, capital coin kt (record s i w) :=
  kt_factor s w fun _ h => mem_image_of_mem _ (mem_range.mpr h)

theorem pos_partition (s : Router) (w : Word) : 0 < capital coin (partition s) w := by
  rw [factor_used]
  exact prod_pos fun i _ => positive_kt _

theorem partition_log (s : Router) (w : Word) :
    earnings (partition s) w = ∑ i ∈ used s w, earnings kt (record s i w) := by
  unfold earnings
  rw [factor_used, Rat.cast_prod, log_prod]
  exact fun i _ => (Rat.cast_pos.mpr (positive_kt _)).ne'

theorem partition_error (s : Router) (w : Word) :
    |earnings (partition s) w - netFit s w| ≤ (used s w).card := by
  rw [partition_log, netFit, fitted, cost, ← sum_sub_distrib, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ?_
  simpa [earnings] using (sum_le_sum (s := used s w) fun i _ => kt_error (record s i w))

/-- The price of splitting is the extra sum of half-log sample sizes.
One additional nat covers the pooled estimator. -/
theorem split_error (s : Router) (w : Word) :
    |(earnings (partition s) w - earnings kt w) -
      ((fitted s w - fit w) - (cost s w - penalty w.length))| ≤
      (used s w).card + (1:ℝ) := by
  have a := abs_le.mp (partition_error s w)
  have b : |earnings kt w - (fit w - penalty w.length)| ≤ 1 := kt_error w
  unfold netFit at a
  exact abs_le.mpr ⟨by linarith [(abs_le.mp b).1, (abs_le.mp b).2],
    by linarith [(abs_le.mp b).1, (abs_le.mp b).2]⟩

/-- Against any causal learner there is *one* path attaining the lower
bound at all times. A bankrupt learner is treated separately. -/
theorem minimax {f : Rule} (hf : Proper f) (s : Router) :
    ∃ x, Reflects x f (partition s) ∧ ∀ n, let w := past x n
      capital coin f w = 0 ∨
        cost s w - (used s w).card ≤ fitted s w - earnings f w := by
  obtain ⟨x, h, bound⟩ := matching_path hf (partition s)
  refine ⟨x, h, fun n => ?_⟩
  dsimp only
  rcases (capital_nonneg coin_interior hf (past x n)).eq_or_lt with eq | pos
  · exact Or.inl eq.symm
  right
  have e : earnings f (past x n) ≤ earnings (partition s) (past x n) :=
    log_le_log (Rat.cast_pos.mpr pos) (Rat.cast_le.mpr (bound n))
  have a := (abs_le.mp (partition_error s (past x n))).2
  unfold netFit at a
  linarith

/-- One uniform online selection rule, with an explicit charge for
learning which partition to use. -/
theorem adaptive {S : ℕ → Router} (hs : Uniform S) :
    ∃ g, Fast g ∧ Proper g ∧ ∀ i w, 0 < capital coin g w ∧
      netFit (S i) w - (used (S i) w).card - (3 * (i:ℝ) + 1) * log 2 ≤ earnings g w := by
  let E := fun i => partition (S i)
  have good : ∀ i, Proper (E i) := fun _ => proper_partition _
  refine ⟨train E, fast_train (uniform_partition hs), proper_train good, fun i w => ?_⟩
  have h := regret good i w
  have hp := pos_partition (S i) w
  have pos : 0 < capital coin (train E) w :=
    pos_of_mul_pos_right (hp.trans_le h) (by positivity)
  refine ⟨pos, ?_⟩
  have l := log_le_log (Rat.cast_pos.mpr hp : (0:ℝ) < _) (Rat.cast_le.mpr h)
  push_cast at l
  rw [log_mul (by positivity) (Rat.cast_pos.mpr pos).ne', log_pow] at l
  push_cast at l
  have a := (abs_le.mp (partition_error (S i) w)).1
  unfold earnings at a ⊢
  linarith

end Rati.SLT.Disclosure.Coding
