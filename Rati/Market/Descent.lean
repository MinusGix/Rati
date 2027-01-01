/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.WhereToLook
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Descent: Why High Steps Take Long

`WhereToLook` measures how many features one has to look at together before anything shows. Here are
two learners that look at all features in every example and differ in how they learn. One follows
the slope. The other keeps track of all possibilities at once.

* **`agreement_le`**: if the features in `K` decide the truth together, a neuron agrees with it at
  most by the *product* of its weights for these features. So while the weights are small, hardly
  anything is gained (`net_gain_le`), and there is hardly any slope (`slope_le`). Features that have
  been found count as weights of order `1`, and only the others matter (`agreement_le_pow`).
* **`neuron_waits`**, **`descent_waits`**: so a learner who follows the slope from weights of the
  size `ε` needs about `ε ^ (2 - k)` steps before the weights have doubled. Here `k` is the height
  of the step. Then it finds the truth (`descent_arrives`). From outside, this looks like a long
  time without progress and a sudden insight. For `k = 2` there is hardly any wait
  (`descent_arrives_two`).
* **`belief_small`**: somebody who keeps track of all weights at once, from the same examples, is
  almost sure after about `11 k log (8 k)` examples. So the evidence was there nearly all the time.

## Background

That parities are flat near zero and that the order of this flatness decides the time of the search
is well known: see Ben Arous, Gheissari and Jagannath, *Online Stochastic Gradient Descent on
Non-Convex Losses from High-Dimensional Inference*, for the information exponent, and Abbe,
Boix-Adserà and Misiakiewicz for the leap complexity of networks. The statements here are elementary
versions with explicit constants.

## What is not covered

`neuron_waits` follows the slope of the agreement with the truth. The squared error has a further
term, which comes from the neuron itself. `descent_waits` and `descent_arrives` are about the
squared error, but for a model that multiplies all its features and whose weights all start equal.
In the comparison with `belief`, the examples are exact, and the belief starts spread out over all
weights between `0` and `2`, not concentrated near the place where the descent starts.
-/

noncomputable section

namespace Rati.Market

open Finset

/-! ### What a neuron notices -/

section Neuron

variable {F : Type*} [Fintype F] [DecidableEq F]

/-- A feature as a number: `1` or `-1`. -/
def sign (a : ZMod 2) : ℝ := if a = 0 then 1 else -1

theorem sign_add (a b : ZMod 2) : sign (a + b) = sign a * sign b := by
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ (a = 0 ↔ b = 0) := by decide
  unfold sign
  rw [ite_cond_congr (propext (h a b))]
  by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> simp [h1, h2]

omit [Fintype F] [DecidableEq F] in
theorem sign_sum (K : Finset F) (x : F → ZMod 2) : sign (∑ i ∈ K, x i) = ∏ i ∈ K, sign (x i) := by
  classical
  induction K using Finset.induction_on with
  | empty => simp [sign]
  | insert a K h ih => rw [sum_insert h, prod_insert h, sign_add, ih]

theorem sign_cases (a : ZMod 2) : sign a = 1 ∨ sign a = -1 := by
  unfold sign
  split_ifs <;> simp

/-- The average over all situations, which are equally likely. -/
def mean (f : (F → ZMod 2) → ℝ) : ℝ := (∑ x, f x) / Fintype.card (F → ZMod 2)

/-- How well a neuron `σ (∑ i, w i * x i)` agrees on average with the truth that the features in `K`
decide together. -/
def agreement (K : Finset F) (σ : ℝ → ℝ) (w : F → ℝ) : ℝ :=
  mean fun x => (∏ i ∈ K, sign (x i)) * σ (∑ i, w i * sign (x i))

/-- Averaging a situation with the one in which the feature `a` is flipped changes nothing. -/
theorem mean_flip (a : F) (f : (F → ZMod 2) → ℝ) :
    mean f = mean fun x => (f x + f (x + Pi.single a 1)) / 2 := by
  unfold mean
  congr 1
  have h := Equiv.sum_comp (Equiv.addRight (Pi.single a 1 : F → ZMod 2)) f
  simp only [Equiv.coe_addRight] at h
  rw [← sum_div, sum_add_distrib, h]
  ring

theorem sign_flip (a : ZMod 2) : sign (a + 1) = -sign a := by
  rw [sign_add]; simp [sign]

/-- Half the difference that the weight `v` makes. -/
def halfStep (v : ℝ) (σ : ℝ → ℝ) (s : ℝ) : ℝ := (σ (s + v) - σ (s - v)) / 2

theorem agreement_insert {a : F} {K : Finset F} (ha : a ∉ K) (σ : ℝ → ℝ) (w : F → ℝ) :
    agreement (insert a K) σ w = agreement K (halfStep (w a) σ) (Function.update w a 0) := by
  rw [agreement, mean_flip a]
  unfold agreement
  congr 1
  funext x
  have h1 : ∀ i ∈ K, sign ((x + Pi.single a 1 : F → ZMod 2) i) = sign (x i) := fun i hi => by
    rw [Pi.add_apply, Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi ha), add_zero]
  have h2 : sign ((x + Pi.single a 1 : F → ZMod 2) a) = -sign (x a) := by
    rw [Pi.add_apply, Pi.single_eq_same, sign_flip]
  have h3 : ∀ y : F → ZMod 2, (∀ i, i ≠ a → y i = x i) → ∑ i, w i * sign (y i) =
      (∑ i, Function.update w a 0 i * sign (x i)) + w a * sign (y a) := fun y hy => by
    rw [← add_sum_erase _ _ (mem_univ a), ← add_sum_erase (a := a) _ _ (mem_univ a),
      Function.update_self, zero_mul, zero_add, add_comm]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hi), hy i (ne_of_mem_erase hi)]
  rw [prod_insert ha, prod_insert ha, prod_congr rfl h1, h2, h3 x fun _ _ => rfl,
    h3 (x + Pi.single a 1) fun i hi => by rw [Pi.add_apply, Pi.single_eq_of_ne hi, add_zero], h2,
    halfStep]
  rcases sign_cases (x a) with h | h <;> rw [h] <;> ring_nf

theorem halfStep_contDiff {k : ℕ} {σ : ℝ → ℝ} (h : ContDiff ℝ k σ) (v : ℝ) :
    ContDiff ℝ k (halfStep v σ) := by
  unfold halfStep
  fun_prop

theorem halfStep_deriv {k : ℕ} {σ : ℝ → ℝ} (h : ContDiff ℝ k σ) (v s : ℝ) :
    iteratedDeriv k (halfStep v σ) s = halfStep v (iteratedDeriv k σ) s := by
  unfold halfStep
  rw [iteratedDeriv_div_const, iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_comp_add_const, iteratedDeriv_comp_sub_const]

/-- **A Neuron Notices Only the Whole Group**: if the features in `K` decide the outcome together,
then a neuron agrees with the truth at most by the product of all the weights that it gives to them,
times a bound on the derivative of its activation of the order `K.card`. -/
theorem agreement_le (K : Finset F) {σ : ℝ → ℝ} {M : ℝ} (hσ : ContDiff ℝ K.card σ)
    (hM : ∀ s, |iteratedDeriv K.card σ s| ≤ M) (w : F → ℝ) :
    |agreement K σ w| ≤ M * ∏ i ∈ K, |w i| := by
  induction K using Finset.induction_on generalizing σ M w with
  | empty =>
    simp only [card_empty, iteratedDeriv_zero] at hM
    simp only [agreement, mean, prod_empty, one_mul, mul_one]
    have hc : (0 : ℝ) < Fintype.card (F → ZMod 2) := by exact_mod_cast Fintype.card_pos
    rw [abs_div, abs_of_pos hc, div_le_iff₀ hc]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => hM _).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  | insert a K ha ih =>
    rw [card_insert_of_notMem ha] at hσ hM
    have hσ' : ContDiff ℝ K.card σ := hσ.of_le (by exact_mod_cast Nat.le_succ _)
    have h1 := ih (σ := halfStep (w a) σ) (M := M * |w a|) (halfStep_contDiff hσ' _) (fun s => ?_)
      (Function.update w a 0)
    · rw [agreement_insert ha, prod_insert ha, ← mul_assoc]
      refine h1.trans (le_of_eq ?_)
      congr 1
      exact prod_congr rfl fun i hi => by
        rw [Function.update_of_ne (ne_of_mem_of_not_mem hi ha)]
    · rw [halfStep_deriv hσ', halfStep, abs_div, abs_two]
      have hd : Differentiable ℝ (iteratedDeriv K.card σ) :=
        hσ.differentiable_iteratedDeriv _ (by exact_mod_cast Nat.lt_succ_self _)
      have h2 := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ) (s := Set.univ)
        (f := iteratedDeriv K.card σ) (C := M) (fun x _ => hd x)
        (fun x _ => by rw [← iteratedDeriv_succ]; exact hM x) convex_univ
        (Set.mem_univ (s - w a)) (Set.mem_univ (s + w a))
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        show s + w a - (s - w a) = 2 * w a by ring, abs_mul, abs_two] at h2
      linarith

/-- This is the agreement with the truth that `together` describes. -/
theorem agreement_eq (K : Finset F) (σ : ℝ → ℝ) (w : F → ℝ) :
    agreement K σ w = ∑ x, ∑ y, together K x y * (sign y * σ (∑ i, w i * sign (x i))) := by
  rw [agreement, mean, sum_div]
  refine sum_congr rfl fun x _ => ?_
  simp only [together, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [sign_sum]
  ring

/-- **Only What Is Left to Find Counts**: if the neuron gives a small weight, at most `ε`, to those
features of `K` that have not been found yet, then it agrees with the truth at most like `ε` to the
power of their number. -/
theorem agreement_le_pow (K A : Finset F) {σ : ℝ → ℝ} {M ε : ℝ} (hσ : ContDiff ℝ K.card σ)
    (hM : ∀ s, |iteratedDeriv K.card σ s| ≤ M) {w : F → ℝ} (h1 : ∀ i ∈ K ∩ A, |w i| ≤ 1)
    (h2 : ∀ i ∈ K \ A, |w i| ≤ ε) : |agreement K σ w| ≤ M * ε ^ (K \ A).card := by
  refine (agreement_le K hσ hM w).trans (mul_le_mul_of_nonneg_left ?_
    ((abs_nonneg _).trans (hM 0)))
  rw [← prod_inter_mul_prod_sdiff K A]
  refine (mul_le_of_le_one_left (prod_nonneg fun i _ => abs_nonneg _)
    (prod_le_one₀ (fun i _ => abs_nonneg _) h1)).trans ?_
  rw [← prod_const]
  exact prod_le_prod₀ (fun i _ => abs_nonneg _) h2

/-- **Nearly Nothing Is Gained at First**: a network of neurons tries to predict a truth that is a
sum of parities. Compared with predicting nothing, it reduces the squared error at most by this. -/
theorem net_gain_le {N : Type*} [Fintype N] (𝒦 : Finset (Finset F)) (c : Finset F → ℝ) {σ : ℝ → ℝ}
    {M : ℝ} (hσ : ∀ K ∈ 𝒦, ContDiff ℝ K.card σ) (hM : ∀ K ∈ 𝒦, ∀ s, |iteratedDeriv K.card σ s| ≤ M)
    (a : N → ℝ) (w : N → F → ℝ) :
    (mean fun x => (∑ K ∈ 𝒦, c K * ∏ i ∈ K, sign (x i)) ^ 2 / 2) -
      (mean fun x => ((∑ K ∈ 𝒦, c K * ∏ i ∈ K, sign (x i)) -
        ∑ n, a n * σ (∑ i, w n i * sign (x i))) ^ 2 / 2) ≤
      ∑ n, ∑ K ∈ 𝒦, |a n| * |c K| * (M * ∏ i ∈ K, |w n i|) := by
  have hc : (0 : ℝ) < Fintype.card (F → ZMod 2) := by exact_mod_cast Fintype.card_pos
  have h1 : (∑ n, ∑ K ∈ 𝒦, a n * c K * agreement K σ (w n)) =
      mean fun x => (∑ K ∈ 𝒦, c K * ∏ i ∈ K, sign (x i)) *
        ∑ n, a n * σ (∑ i, w n i * sign (x i)) := by
    simp only [agreement, mean, mul_div_assoc', ← sum_div]
    congr 1
    simp only [mul_sum]
    rw [sum_congr rfl fun n _ => sum_comm, sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun n _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun K _ => by ring
  calc _ ≤ mean fun x => (∑ K ∈ 𝒦, c K * ∏ i ∈ K, sign (x i)) *
        ∑ n, a n * σ (∑ i, w n i * sign (x i)) := by
        unfold mean
        rw [← sub_div, ← sum_sub_distrib]
        refine div_le_div_of_nonneg_right (sum_le_sum fun x _ => ?_) hc.le
        nlinarith [sq_nonneg (∑ n, a n * σ (∑ i, w n i * sign (x i)))]
    _ = _ := h1.symm
    _ ≤ _ := sum_le_sum fun n _ => sum_le_sum fun K hK => by
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (agreement_le K (hσ K hK) (hM K hK) _) (by positivity)

/-- How much the agreement changes with the weight of a feature that matters. -/
theorem agreement_slope {K : Finset F} {j : F} (hj : j ∈ K) {σ : ℝ → ℝ} (hσ : Differentiable ℝ σ)
    (w : F → ℝ) :
    HasDerivAt (fun v => agreement K σ (Function.update w j v))
      (agreement (K.erase j) (deriv σ) w) (w j) := by
  unfold agreement mean
  refine HasDerivAt.div_const (HasDerivAt.fun_sum fun x _ => ?_) _
  have h1 : ∀ v, ∑ i, Function.update w j v i * sign (x i) =
      v * sign (x j) + ∑ i ∈ univ.erase j, w i * sign (x i) := fun v => by
    rw [← add_sum_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  have h2 := h1 (w j)
  rw [Function.update_eq_self] at h2
  simp only [h1]
  have h3 : HasDerivAt (fun v => v * sign (x j) + ∑ i ∈ univ.erase j, w i * sign (x i))
      (sign (x j)) (w j) := by
    simpa using ((hasDerivAt_id (w j)).mul_const (sign (x j))).add_const
      (∑ i ∈ univ.erase j, w i * sign (x i))
  have h4 : HasDerivAt (fun v => σ (v * sign (x j) + ∑ i ∈ univ.erase j, w i * sign (x i)))
      (deriv σ (w j * sign (x j) + ∑ i ∈ univ.erase j, w i * sign (x i)) * sign (x j)) (w j) :=
    HasDerivAt.comp (w j) (hσ _).hasDerivAt h3
  refine (h4.const_mul (∏ i ∈ K, sign (x i))).congr_deriv ?_
  rw [h2, ← mul_prod_erase K _ hj]
  rcases sign_cases (x j) with h | h <;> rw [h] <;> ring

/-- **No Slope before the Last Feature**: the slope of the agreement is at most the product of the
weights of all the *other* features that matter. -/
theorem slope_le {K : Finset F} {j : F} (hj : j ∈ K) {σ : ℝ → ℝ} {M : ℝ}
    (hσ : ContDiff ℝ K.card σ) (hM : ∀ s, |iteratedDeriv K.card σ s| ≤ M) (w : F → ℝ) :
    |agreement (K.erase j) (deriv σ) w| ≤ M * ∏ i ∈ K.erase j, |w i| := by
  have h1 : K.card = (K.erase j).card + 1 := (card_erase_add_one hj).symm
  refine agreement_le _ ?_ (fun s => ?_) w
  · rw [h1] at hσ
    exact ((contDiff_succ_iff_deriv (n := (K.erase j).card)).mp (by exact_mod_cast hσ)).2.2
  · rw [← iteratedDeriv_succ', ← h1]
    exact hM s

/-- **A Neuron Waits before It Finds Anything**: in each step, a neuron changes its weights for the
features in `K` in the direction that makes it agree more with the truth. The other weights may
change in any way. If it starts with small weights, at most `ε`, then it needs about `ε ^ (2 - k)`
steps until one of these weights has doubled. -/
theorem neuron_waits {K : Finset F} {σ : ℝ → ℝ} {M η ε : ℝ} (hσ : ContDiff ℝ K.card σ)
    (hM : ∀ s, |iteratedDeriv K.card σ s| ≤ M) (hη : 0 ≤ η) (hε : 0 ≤ ε) {w : ℕ → F → ℝ}
    (h0 : ∀ i ∈ K, |w 0 i| ≤ ε) (hw : ∀ t, ∀ j ∈ K,
      w (t + 1) j = w t j + η * agreement (K.erase j) (deriv σ) (w t)) {T : ℕ}
    (hT : T * (η * M * (2 * ε) ^ (K.card - 1)) ≤ ε) :
    ∀ t ≤ T, ∀ i ∈ K, |w t i| ≤ 2 * ε := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0)
  have hc : 0 ≤ η * M * (2 * ε) ^ (K.card - 1) := by positivity
  have key : ∀ t ≤ T, ∀ i ∈ K, |w t i| ≤ ε + t * (η * M * (2 * ε) ^ (K.card - 1)) := by
    intro t
    induction t with
    | zero => intro _ i hi; simpa using h0 i hi
    | succ t ih =>
      intro ht j hj
      have h1 : ∀ i ∈ K, |w t i| ≤ 2 * ε := fun i hi => by
        have h2 := ih (Nat.le_of_succ_le ht) i hi
        have h3 : (t : ℝ) * (η * M * (2 * ε) ^ (K.card - 1)) ≤ ε :=
          (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le ht) hc).trans hT
        linarith
      have h2 : ∏ i ∈ K.erase j, |w t i| ≤ (2 * ε) ^ (K.card - 1) := by
        rw [← card_erase_of_mem hj, ← prod_const]
        exact prod_le_prod₀ (fun i _ => abs_nonneg _) fun i hi => h1 i (mem_of_mem_erase hi)
      have h3 := (slope_le hj hσ hM (w t)).trans (mul_le_mul_of_nonneg_left h2 hM0)
      rw [hw t j hj, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      refine (abs_add_le _ _).trans (add_le_add (ih (Nat.le_of_succ_le ht) j hj) ?_)
      rw [abs_mul, abs_of_nonneg hη, mul_assoc]
      exact mul_le_mul_of_nonneg_left h3 hη
  intro t ht i hi
  have h3 : (t : ℝ) * (η * M * (2 * ε) ^ (K.card - 1)) ≤ ε :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc).trans hT
  linarith [key t ht i hi]

end Neuron

/-! ### One model, two learners -/

section Chain

variable {F : Type*} [Fintype F]

/-- The squared error of somebody who predicts the product of all features, times the product of the
weights `w`. Here the truth is the product of all features. -/
def chainLoss (w : F → ℝ) : ℝ := (1 - ∏ i, w i) ^ 2 / 2

/-- The error is the same in every situation. So each example shows it exactly. -/
theorem chainLoss_eq (w : F → ℝ) (x : F → ZMod 2) :
    (∏ i, sign (x i) - ∏ i, w i * sign (x i)) ^ 2 / 2 = chainLoss w := by
  have h1 : (∏ i, sign (x i)) ^ 2 = 1 := by
    rw [← prod_pow]
    exact prod_eq_one fun i _ => by rcases sign_cases (x i) with h | h <;> rw [h] <;> norm_num
  rw [prod_mul_distrib, chainLoss]
  linear_combination (1 - ∏ i, w i) ^ 2 / 2 * h1

/-- The slope of the error in the direction of one weight. -/
theorem chainLoss_slope [DecidableEq F] (w : F → ℝ) (j : F) :
    HasDerivAt (fun v => chainLoss (Function.update w j v))
      (-((1 - ∏ i, w i) * ∏ i ∈ univ.erase j, w i)) (w j) := by
  have h1 : ∀ v, ∏ i, Function.update w j v i = v * ∏ i ∈ univ.erase j, w i := fun v => by
    rw [← mul_prod_erase _ _ (mem_univ j), Function.update_self]
    congr 1
    exact prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  simp only [chainLoss, h1]
  have h2 := ((((hasDerivAt_id (w j)).mul_const (∏ i ∈ univ.erase j, w i)).const_sub 1).pow 2
    ).div_const 2
  refine h2.congr_deriv ?_
  rw [← mul_prod_erase _ _ (mem_univ j)]
  simp only [id]
  ring

/-- Gradient descent with the step size `η`, if all `k` weights start at `ε`. Then they stay equal,
and this is what they are after `t` steps. -/
def descend (k : ℕ) (η ε : ℝ) : ℕ → ℝ
  | 0 => ε
  | t + 1 => descend k η ε t + η * ((1 - descend k η ε t ^ k) * descend k η ε t ^ (k - 1))

theorem descend_step [DecidableEq F] (η ε : ℝ) (t : ℕ) (j : F) :
    descend (Fintype.card F) η ε (t + 1) = descend (Fintype.card F) η ε t -
      η * deriv (fun v => chainLoss (Function.update
        (fun _ => descend (Fintype.card F) η ε t) j v)) (descend (Fintype.card F) η ε t) := by
  rw [(chainLoss_slope (fun _ => descend (Fintype.card F) η ε t) j).deriv, descend]
  simp only [prod_const, card_univ, card_erase_of_mem (mem_univ j)]
  ring

variable {k : ℕ} {η ε : ℝ}

/-- **Descent Waits at the Saddle**: it takes at least about `ε ^ (2 - k)` steps until the weights
have doubled. -/
theorem descent_waits (hη : 0 ≤ η) (hε : 0 < ε) (hε1 : 2 * ε ≤ 1) {T : ℕ}
    (hT : T * (η * (2 * ε) ^ (k - 1)) ≤ ε) : ∀ t ≤ T, descend k η ε t ≤ 2 * ε := by
  have hc : 0 ≤ η * (2 * ε) ^ (k - 1) := by positivity
  have key : ∀ t ≤ T, 0 ≤ descend k η ε t ∧
      descend k η ε t ≤ ε + t * (η * (2 * ε) ^ (k - 1)) := by
    intro t
    induction t with
    | zero => intro _; simp [descend, hε.le]
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le ht)
      have h3 : (t : ℝ) * (η * (2 * ε) ^ (k - 1)) ≤ ε :=
        (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_of_succ_le ht) hc).trans hT
      have h4 : descend k η ε t ≤ 2 * ε := by linarith
      have h5 : descend k η ε t ^ k ≤ 1 := pow_le_one₀ h1 (h4.trans hε1)
      have h6 : 0 ≤ descend k η ε t ^ k := pow_nonneg h1 _
      have h7 : descend k η ε t ^ (k - 1) ≤ (2 * ε) ^ (k - 1) := pow_le_pow_left₀ h1 h4 _
      have h8 : 0 ≤ descend k η ε t ^ (k - 1) := pow_nonneg h1 _
      have h9 : (1 - descend k η ε t ^ k) * descend k η ε t ^ (k - 1) ≤ (2 * ε) ^ (k - 1) :=
        (mul_le_of_le_one_left h8 (by linarith)).trans h7
      rw [descend, Nat.cast_add_one, add_mul, one_mul, ← add_assoc]
      exact ⟨add_nonneg h1 (mul_nonneg hη (mul_nonneg (by linarith) h8)),
        add_le_add h2 (mul_le_mul_of_nonneg_left h9 hη)⟩
  intro t ht
  have h3 : (t : ℝ) * (η * (2 * ε) ^ (k - 1)) ≤ ε :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast ht) hc).trans hT
  linarith [(key t ht).2]

/-- **But Then It Finds the Truth**: for `k ≥ 3`, all weights have reached `1 / 2` after at most
`4 / (η ε ^ (k - 2))` steps. So the waiting time is of this order. -/
theorem descent_arrives (hk : 3 ≤ k) (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) {T : ℕ}
    (hT : 4 ≤ T * (η * ε ^ (k - 2))) : ∃ t ≤ T, 1 / 2 ≤ descend k η ε t := by
  by_contra! h
  have hT0 : 0 < T := Nat.pos_of_ne_zero fun h0 => by
    rw [h0, Nat.cast_zero, zero_mul] at hT; linarith
  have key : ∀ t ≤ T, 0 < descend k η ε t ∧
      (1 / descend k η ε t) ^ (k - 2) ≤ (1 / ε) ^ (k - 2) - t * (η / 4) := by
    intro t
    induction t with
    | zero => intro _; simp [descend, hε]
    | succ t ih =>
      intro ht
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le ht)
      have h3 := h t (Nat.le_of_succ_le ht)
      set u := descend k η ε t with hu
      have h4 : u ^ k ≤ 1 / 2 := by
        refine (pow_le_pow_of_le_one h1.le (by linarith) (by omega : 1 ≤ k)).trans ?_
        rw [pow_one]; exact h3.le
      have h5 : 0 < u ^ (k - 1) := pow_pos h1 _
      have h6 : 0 < u ^ k := pow_pos h1 _
      have hstep : descend k η ε (t + 1) = u + η * ((1 - u ^ k) * u ^ (k - 1)) := rfl
      set δ := η * ((1 - u ^ k) * u ^ (k - 1)) with hδ
      have h7 : η / 2 * u ^ (k - 1) ≤ δ := by rw [hδ]; nlinarith [mul_pos hη h5]
      have h8 : δ ≤ u := by
        have : (1 - u ^ k) * u ^ (k - 1) ≤ u := by
          refine (mul_le_of_le_one_left h5.le (by linarith)).trans ?_
          refine (pow_le_pow_of_le_one h1.le (by linarith) (by omega : 1 ≤ k - 1)).trans ?_
          rw [pow_one]
        rw [hδ]
        exact (mul_le_of_le_one_left (mul_nonneg (by linarith) h5.le) hη1).trans this
      have h9 : 0 < δ := lt_of_lt_of_le (by positivity) h7
      have hpos : 0 < u + δ := by linarith
      rw [hstep]
      refine ⟨hpos, ?_⟩
      have h10 : (1 / (u + δ)) ^ (k - 2) ≤ (1 / u) ^ (k - 2) * (u / (u + δ)) := by
        rw [show 1 / (u + δ) = 1 / u * (u / (u + δ)) by field_simp, mul_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (pow_le_pow_of_le_one (by positivity) ((div_le_one hpos).mpr (by linarith))
          (by omega : 1 ≤ k - 2)).trans ?_
        rw [pow_one]
      have h11 : η / 4 ≤ (1 / u) ^ (k - 2) * (δ / (u + δ)) := by
        have h12 : η / 4 = (1 / u) ^ (k - 2) * (η / 2 * u ^ (k - 1) / (2 * u)) := by
          rw [show k - 1 = k - 2 + 1 by omega, pow_succ, one_div, inv_pow]
          field_simp
          norm_num
        rw [h12]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact div_le_div₀ h9.le h7 hpos (by linarith)
      have h13 : (1 / u) ^ (k - 2) * (u / (u + δ)) =
          (1 / u) ^ (k - 2) - (1 / u) ^ (k - 2) * (δ / (u + δ)) := by
        field_simp; ring
      rw [Nat.cast_add_one, add_mul, one_mul]
      linarith
  obtain ⟨h1, h2⟩ := key T le_rfl
  have h3 : 0 < (1 / descend k η ε T) ^ (k - 2) := by positivity
  have h4 : (1 / ε) ^ (k - 2) * 4 ≤ T * η := by
    have h5 : 0 < ε ^ (k - 2) := pow_pos hε _
    rw [one_div, inv_pow, inv_mul_le_iff₀ h5]
    linarith
  linarith

/-- **Two Features Do Not Have to Wait**: for `k = 2`, both weights have reached `1 / 2` after at
most `7 / (3 η) * log (1 / (2 ε))` steps. So here the time grows only with the logarithm of
`1 / ε`. -/
theorem descent_arrives_two (hη : 0 < η) (hη1 : η ≤ 1) (hε : 0 < ε) {T : ℕ}
    (hT : 7 * Real.log (1 / (2 * ε)) ≤ 3 * η * T) : ∃ t ≤ T, 1 / 2 ≤ descend 2 η ε t := by
  by_contra! h
  have key : ∀ t ≤ T, ε * (1 + 3 / 4 * η) ^ t ≤ descend 2 η ε t := by
    intro t
    induction t with
    | zero => intro _; simp [descend]
    | succ t ih =>
      intro ht
      have h1 := ih (by lia)
      have h2 := h t (by lia)
      have h3 : 0 < descend 2 η ε t := lt_of_lt_of_le (by positivity) h1
      rw [descend, pow_succ]
      set w := descend 2 η ε t
      have h4 : 3 / 4 ≤ 1 - w ^ 2 := by nlinarith
      have h5 : w * (1 + 3 / 4 * η) ≤ w + η * ((1 - w ^ 2) * w ^ (2 - 1)) := by
        have := mul_le_mul_of_nonneg_right h4 (mul_nonneg hη.le h3.le)
        norm_num
        linarith
      calc ε * ((1 + 3 / 4 * η) ^ t * (1 + 3 / 4 * η))
          = ε * (1 + 3 / 4 * η) ^ t * (1 + 3 / 4 * η) := by ring
        _ ≤ w * (1 + 3 / 4 * η) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ _ := h5
  have h1 := (key T le_rfl).trans_lt (h T le_rfl)
  have h2 : 0 < 1 + 3 / 4 * η := by positivity
  have h3 := Real.log_lt_log (by positivity) h1
  rw [Real.log_mul hε.ne' (pow_pos h2 T).ne', Real.log_pow] at h3
  have h4 : Real.log (1 / (2 * ε)) = Real.log (1 / 2) - Real.log ε := by
    rw [← Real.log_div (by norm_num) hε.ne']
    congr 1
    field_simp
  have h5 : 3 / 7 * η ≤ Real.log (1 + 3 / 4 * η) := by
    refine le_trans ?_ (Real.one_sub_inv_le_log_of_pos h2)
    rw [← sub_nonneg]
    have : 1 - (1 + 3 / 4 * η)⁻¹ - 3 / 7 * η =
        (3 / 4 * η - 3 / 7 * η * (1 + 3 / 4 * η)) / (1 + 3 / 4 * η) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by nlinarith) h2.le
  have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) T)
  linarith

open MeasureTheory

/-- All weights between `0` and `2`. -/
def weightBox (F : Type*) : Set (F → ℝ) := Set.univ.pi fun _ => Set.Icc 0 2

/-- What somebody believes about the weights after `n` examples, if at first all weights in the box
are equally likely and the observations have normal errors with variance `1`. By `chainLoss_eq`, the
error of `w` on each example is `chainLoss w`, if the examples themselves happen to be exact. -/
def belief (n : ℕ) (U : Set (F → ℝ)) : ℝ :=
  (∫ w in U ∩ weightBox F, Real.exp (-(n * chainLoss w))) /
    ∫ w in weightBox F, Real.exp (-(n * chainLoss w))

theorem volume_cube (a b : ℝ) (h : a ≤ b) :
    volume.real (Set.univ.pi fun _ : F => Set.Icc a b) = (b - a) ^ Fintype.card F := by
  rw [Measure.real, volume_pi_pi]
  simp [Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr h)]

/-- **A Believer Does Not Wait**: whoever keeps track of all weights at once knows after few
examples that the product of the weights is more than `1 / 2`. -/
theorem belief_le [Nonempty F] (n : ℕ) :
    belief n {w : F → ℝ | ∏ i, w i ≤ 1 / 2} ≤
      (8 * Fintype.card F) ^ Fintype.card F * Real.exp (-(3 / 32 * n)) := by
  set k := Fintype.card F with hk
  have hk0 : (0 : ℝ) < k := by exact_mod_cast Fintype.card_pos
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hcont : Continuous fun w : F → ℝ => Real.exp (-(n * chainLoss w)) := by
    unfold chainLoss; fun_prop
  have hbox : IsCompact (weightBox F) := isCompact_univ_pi fun _ => isCompact_Icc
  have hint : IntegrableOn (fun w : F → ℝ => Real.exp (-(n * chainLoss w))) (weightBox F) :=
    hcont.continuousOn.integrableOn_compact hbox
  have hV : volume.real (weightBox F) = 2 ^ k := by
    rw [weightBox, volume_cube 0 2 (by norm_num), sub_zero]
  let good : Set (F → ℝ) := Set.univ.pi fun _ => Set.Icc (1 - 1 / (4 * (k : ℝ))) 1
  have hq : 1 / (4 * (k : ℝ)) ≤ 1 / 4 := by
    refine one_div_le_one_div_of_le (by norm_num) ?_
    have : (1 : ℝ) ≤ k := by exact_mod_cast Fintype.card_pos (α := F)
    linarith
  have hgood : good ⊆ weightBox F :=
    Set.pi_mono fun i _ => Set.Icc_subset_Icc (by linarith) (by norm_num)
  have hG : volume.real good = (1 / (4 * (k : ℝ))) ^ k := by
    rw [volume_cube _ _ (by linarith [one_div_pos.mpr (mul_pos four_pos hk0)]), ← hk]
    congr 1; ring
  have h1 : ∫ w in {w : F → ℝ | ∏ i, w i ≤ 1 / 2} ∩ weightBox F, Real.exp (-(n * chainLoss w)) ≤
      Real.exp (-(n / 8)) * 2 ^ k := by
    have h2 : volume ({w : F → ℝ | ∏ i, w i ≤ 1 / 2} ∩ weightBox F) < ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt hbox.measure_lt_top
    have h0 := norm_setIntegral_le_of_norm_le_const (C := Real.exp (-(n / 8)))
      (f := fun w : F → ℝ => Real.exp (-(n * chainLoss w))) h2 fun w hw => ?_
    · refine (le_abs_self _).trans (h0.trans ?_)
      rw [← hV]
      exact mul_le_mul_of_nonneg_left (measureReal_mono Set.inter_subset_right
        hbox.measure_lt_top.ne) (Real.exp_pos _).le
    · rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_exp, neg_le_neg_iff]
      have h3 : 1 / 8 ≤ chainLoss w := by
        have h4 : ∏ i, w i ≤ 1 / 2 := hw.1
        unfold chainLoss
        nlinarith
      nlinarith
  have h5 : (1 / (4 * (k : ℝ))) ^ k * Real.exp (-(n / 32)) ≤
      ∫ w in weightBox F, Real.exp (-(n * chainLoss w)) := by
    have hm : MeasurableSet good := MeasurableSet.univ_pi fun _ => measurableSet_Icc
    refine le_trans ?_ (setIntegral_mono_set hint (Filter.Eventually.of_forall fun w =>
      (Real.exp_pos _).le) (Filter.Eventually.of_forall fun w hw => hgood hw))
    rw [← hG, mul_comm]
    refine setIntegral_ge_of_const_le_real hm ((measure_mono hgood).trans_lt
      hbox.measure_lt_top).ne (fun w hw => ?_) (hint.mono_set hgood)
    rw [Real.exp_le_exp, neg_le_neg_iff]
    have h6 : ∀ i, 1 - 1 / (4 * (k : ℝ)) ≤ w i ∧ w i ≤ 1 := fun i => hw i (Set.mem_univ i)
    have h7 : 3 / 4 ≤ ∏ i, w i := by
      have h8 := one_add_mul_le_pow (a := -(1 / (4 * (k : ℝ)))) (by linarith) k
      have h9 : ∏ _i : F, (1 - 1 / (4 * (k : ℝ))) ≤ ∏ i, w i :=
        prod_le_prod₀ (fun i _ => by linarith) fun i _ => (h6 i).1
      rw [prod_const, card_univ, ← hk] at h9
      have h10 : (k : ℝ) * -(1 / (4 * (k : ℝ))) = -(1 / 4) := by field_simp
      rw [h10, ← sub_eq_add_neg, ← sub_eq_add_neg] at h8
      linarith
    have h11 : ∏ i, w i ≤ 1 := prod_le_one₀ (fun i _ => by linarith [(h6 i).1]) fun i _ => (h6 i).2
    have h12 : chainLoss w ≤ 1 / 32 := by unfold chainLoss; nlinarith
    nlinarith
  have h13 : 0 < (1 / (4 * (k : ℝ))) ^ k * Real.exp (-(n / 32)) := by positivity
  rw [belief, div_le_iff₀ (h13.trans_le h5)]
  refine h1.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h5 (by positivity)))
  rw [show -((n : ℝ) / 8) = -(3 / 32 * n) + -(n / 32) by ring, Real.exp_add,
    show (8 * (k : ℝ)) ^ k = 2 ^ k * (4 * k) ^ k by rw [← mul_pow]; ring, one_div, inv_pow]
  field_simp

/-- So about `11 (k log (8 k) + log (1 / δ))` examples are enough to be wrong with chance `δ`. -/
theorem belief_small [Nonempty F] {δ : ℝ} (hδ : 0 < δ) {n : ℕ}
    (hn : 32 / 3 * (Fintype.card F * Real.log (8 * Fintype.card F) + Real.log (1 / δ)) ≤ n) :
    belief n {w : F → ℝ | ∏ i, w i ≤ 1 / 2} ≤ δ := by
  refine (belief_le n).trans ?_
  have hk0 : (0 : ℝ) < 8 * Fintype.card F := by
    have : (0 : ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
    positivity
  rw [← Real.exp_log (pow_pos hk0 (Fintype.card F)), ← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_) (Real.exp_log hδ).le
  rw [Real.log_pow]
  rw [one_div, Real.log_inv] at hn
  linarith

end Chain

end Rati.Market
