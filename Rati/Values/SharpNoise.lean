/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.RareQuestions
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Bernoulli
import Mathlib.Probability.Moments.SubGaussian

/-!
# Sharp Sampling Noise for Rarely Asked Questions

`RareQuestions` bounds a group's sampling noise by its own count, but through second moments, so a
failure probability `δ` costs `1 / δ`. Here it costs `log (1 / δ)`.

## Results

* **`exp_surprise_le_one`**: the exponential moment bound behind Hoeffding's inequality, for sums of
  answers minus chances whose coefficients depend on earlier answers.
* **`exp_surprise_sq_le_one`**: the exponential form of `noise_expected`. For sums `X k` whose
  squared coefficients add up to at most `1` at each round, the exponential of
  `(∑ k, X k ^ 2) / n - harmonic n / 4` has mean at most `1`, where `n` is the random count. The
  proof is an induction on the run, with no union bound over counts or over the sums.
* **`all_le_of_exp_le`**: quantities with bounded exponential moments are all small at once, and a
  failure probability `δ` costs `log (1 / δ)`. `all_le_of_exp_le_bits` states it over `ℚ`, and
  `all_times_le_of_exp_le` covers all rounds at once at the same price.
* **`surprise_sq_prob`**: so `∑ k, X k ^ 2 ≤ n * (harmonic n / 4 + log (1 / δ))` with probability
  at least `1 - δ`. `abs_surprise_prob` is the case of one sum, and `calm_prob` the case of the
  forecast bins of every group at once.
* **`questions_recover_in_bits`**, **`groups_recover_in_bits`** and
  **`certified_split_learns_in_bits`**: the recovery theorems of `RareQuestions` with failure
  probability `(1 / 2) ^ ℓ` at a cost of `2 * ℓ`. When one question is asked per round, the run
  length no longer enters the allowance.

## What is not sharp

For a count fixed in advance and one sum, Hoeffding's inequality gives `n / 2 * log (2 / δ)`. Here
the logarithm of `1 / δ` has twice that constant, and the random count costs `harmonic n / 4`, where
the law of the iterated logarithm suggests a double logarithm. Counting `ℓ` instead of
`ℓ * log 2` keeps the statements rational and loses a further factor of about `1.44` on that term.
The factor `m + 2` in `rate` is unchanged. It comes from turning a bound on the squared errors of
the bins into one on their absolute errors, not from the noise bound.
-/

namespace Rati.Values.RareQuestions

open scoped BigOperators
open Rati.LogicalInduction.OnlineCalibration
open Rati.LogicalInduction.DefensiveLI Rati.LogicalInduction.BanditDefensiveLI
open Rati.LogicalInduction.ContextualBanditLI Rati.LogicalInduction.BanditOmniprediction
open Rati.LogicalInduction.AdaptiveBanditOmniprediction
open Rati.LogicalInduction.PerformativeOmniprediction

/-! ## §1. Exponential moments -/

section Exponential

/-- Hoeffding's lemma for one yes/no answer with chance `ρ` of a yes. -/
theorem yes_no_mgf_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (x : ℝ) :
    ρ * Real.exp (x * (1 - ρ)) + (1 - ρ) * Real.exp (x * (0 - ρ)) ≤ Real.exp (x ^ 2 / 8) := by
  let μ : MeasureTheory.Measure ℝ := ProbabilityTheory.bernoulliMeasure 1 0 ⟨ρ, h0, h1⟩
  have hμ : ∀ f : ℝ → ℝ, ∫ y, f y ∂μ = ρ * f 1 + (1 - ρ) * f 0 := fun f => by
    simp [μ, ProbabilityTheory.integral_bernoulliMeasure]
  have hmem : ∀ᵐ y ∂μ, id y ∈ Set.Icc (0 : ℝ) 1 :=
    ProbabilityTheory.bernoulliMeasure_apply_of_notMem_of_notMem _ measurableSet_Icc.compl
      (by simp) (by simp)
  have h := (ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc aemeasurable_id hmem).mgf_le x
  rw [ProbabilityTheory.mgf, hμ, hμ] at h
  norm_num at h ⊢
  convert h using 2
  ring

/-- `yes_no_mgf_le` with a constant `A` added to the exponent. -/
theorem yes_no_mgf_add_le {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) (A x : ℝ) :
    ρ * Real.exp (A + x * (1 - ρ)) + (1 - ρ) * Real.exp (A + x * (0 - ρ)) ≤
      Real.exp (A + x ^ 2 / 8) := by
  rw [Real.exp_add, Real.exp_add, Real.exp_add, mul_left_comm ρ, mul_left_comm (1 - ρ), ← mul_add]
  exact mul_le_mul_of_nonneg_left (yes_no_mgf_le h0 h1 x) (Real.exp_pos A).le

variable {ι : Type*}

/-- `sum_law_succ` for real-valued functions of the answers. -/
theorem sum_law_succ_real (r : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ)
    (f : (Fin (T + 1) → Bool) → ℝ) :
    ∑ h, (law r (T + 1) h : ℝ) * f h = ∑ h₀, (law r T h₀ : ℝ) *
      (r T h₀ * f (Fin.snoc h₀ true) + (1 - r T h₀) * f (Fin.snoc h₀ false)) := by
  rw [← (finSnocEquiv T Bool).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun h₀ _ => ?_
  simp only [finSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_bool, law_snoc, ↓reduceIte,
    Bool.false_eq_true]
  push_cast
  ring

theorem law_sum_one_real (r : (t : ℕ) → (Fin t → Bool) → ℚ) (T : ℕ) :
    ∑ h, (law r T h : ℝ) = 1 := by
  exact_mod_cast law_sum_one r T

variable [DecidableEq ι]

/-- Answers minus their chances, summed over the active rounds of group `i` with coefficients `c`.
The coefficient of a round may depend on the answers before it. -/
abbrev surprise (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (r : (t : ℕ) → (Fin t → Bool) → ℚ)
    (i : ι) (c : (t : ℕ) → (Fin t → Bool) → ℚ) : (T : ℕ) → (Fin T → Bool) → ℚ :=
  total S i fun t h₀ b => c t h₀ * (boolToRat b - r t h₀)

/-- **Exponential Moments**: `exp (x * X - x ^ 2 / 8 * V)` has mean at most `1`, where `X` is the
sum of answers minus chances with coefficients `c` and `V` is the sum of `c ^ 2`, both over the
active rounds of group `i`. -/
theorem exp_surprise_le_one (S : (t : ℕ) → (Fin t → Bool) → Finset ι)
    {r : (t : ℕ) → (Fin t → Bool) → ℚ} (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (i : ι)
    (c : (t : ℕ) → (Fin t → Bool) → ℚ) (x : ℝ) (T : ℕ) :
    ∑ h, (law r T h : ℝ) * Real.exp (x * surprise S r i c T h -
      x ^ 2 / 8 * total S i (fun t h₀ _ => c t h₀ ^ 2) T h) ≤ 1 := by
  induction T with
  | zero => simp [law, total, adaptQueryMartSum]
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    simp only [surprise, total_snoc]
    by_cases hi : i ∈ S T h₀
    · simp only [hi, ↓reduceIte, boolToRat, Bool.false_eq_true]
      set X : ℚ := total S i (fun t h₀ b => c t h₀ *
        ((if b = true then (1 : ℚ) else 0) - r t h₀)) T h₀
      set V : ℚ := total S i (fun t h₀ _ => c t h₀ ^ 2) T h₀
      refine le_trans (le_of_eq ?_) ((yes_no_mgf_add_le (Rat.cast_nonneg.mpr (hr T h₀).1)
        (by exact_mod_cast (hr T h₀).2) (x * X - x ^ 2 / 8 * V - (x * c T h₀) ^ 2 / 8)
        (x * c T h₀)).trans (le_of_eq ?_))
      · push_cast
        congr 3 <;> ring
      · congr 1
        ring
    · simp only [hi, ↓reduceIte, add_zero]
      linarith

/-- One step of `exp_surprise_sq_le_one`: `M` is the sum so far, `w` the coefficients of the next
answer, `ρ` its chance and `n` the count so far. -/
private theorem exp_sq_step {κ : Type*} [Fintype κ] {M w : κ → ℝ} (hw : ∑ k, w k ^ 2 ≤ 1) {ρ : ℝ}
    (h0 : 0 ≤ ρ) (h1 : ρ ≤ 1) {n : ℕ} (hn : n = 0 → ∀ k, M k = 0) :
    ρ * Real.exp ((∑ k, (M k + w k * (1 - ρ)) ^ 2) / (n + 1)) +
      (1 - ρ) * Real.exp ((∑ k, (M k + w k * (0 - ρ)) ^ 2) / (n + 1)) ≤
        Real.exp ((∑ k, M k ^ 2) / n + ((n : ℝ) + 1)⁻¹ / 4) := by
  set D : ℝ := ∑ k, M k ^ 2 with hD
  set a : ℝ := ∑ k, M k * w k with ha
  set s : ℝ := ∑ k, w k ^ 2 with hs
  set u : ℝ := ((n : ℝ) + 1)⁻¹ with hu
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hu0 : 0 < u := inv_pos.mpr hn1
  have hu1 : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hs0 : 0 ≤ s := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp : ∀ y : ℝ, ∑ k, (M k + w k * y) ^ 2 = D + 2 * a * y + s * y ^ 2 := fun y => by
    rw [hD, ha, hs, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  have hcs : a ^ 2 ≤ D := (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans
    (mul_le_of_le_one_right hD0 hw)
  have hDn : u * D + u ^ 2 * D ≤ D / n := by
    rcases Nat.eq_zero_or_pos n with h | hpos
    · have hz : D = 0 := Finset.sum_eq_zero fun k _ => by rw [hn h k]; ring
      simp [hz]
    · have hp : (0 : ℝ) < n := by exact_mod_cast hpos
      rw [le_div_iff₀ hp]
      have h2 : (u + u ^ 2) * n ≤ 1 := by
        rw [hu]
        field_simp
        nlinarith
      nlinarith
  -- The exponent is linear in the answer once the square is written around its mean.
  set x : ℝ := u * (2 * a + s * (1 - 2 * ρ)) with hx
  have hmain : u * (D + s * (ρ * (1 - ρ))) + x ^ 2 / 8 ≤ D / n + u / 4 := by
    have h3 : x ^ 2 / 8 ≤ u ^ 2 * a ^ 2 + u ^ 2 * s ^ 2 * (1 - 2 * ρ) ^ 2 / 4 := by
      nlinarith [sq_nonneg (u * (2 * a - s * (1 - 2 * ρ)))]
    have h4 : u ^ 2 * s ^ 2 ≤ u * s := by
      have : u * s ≤ 1 := (mul_le_of_le_one_right hu0.le hw).trans hu1
      nlinarith [mul_nonneg hu0.le hs0]
    have h5 : u * s ≤ u := mul_le_of_le_one_right hu0.le hw
    nlinarith [mul_le_mul_of_nonneg_left hcs (sq_nonneg u), sq_nonneg (1 - 2 * ρ),
      mul_le_mul_of_nonneg_right h4 (sq_nonneg (1 - 2 * ρ))]
  refine le_trans (le_of_eq ?_) ((yes_no_mgf_add_le h0 h1 _ x).trans (Real.exp_le_exp.mpr hmain))
  rw [hexp, hexp, div_eq_inv_mul, div_eq_inv_mul, ← hu]
  congr 3 <;> · rw [hx]; ring

/-- **Exponential Moments Against a Group's Own Count**: let `X k` be sums of answers minus chances
over the active rounds of group `i`, with coefficients whose squares add up to at most `1` at each
round. Then `exp ((∑ k, X k ^ 2) / n - harmonic n / 4)` has mean at most `1`, where `n` is the
group's count. The count may be random and may depend on the answers, and the number of sums does
not enter. Since `1 + x ≤ exp x`, this strengthens `noise_expected`. -/
theorem exp_surprise_sq_le_one {κ : Type*} [Fintype κ]
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (i : ι) {c : κ → (t : ℕ) → (Fin t → Bool) → ℚ}
    (hc : ∀ t h₀, ∑ k, c k t h₀ ^ 2 ≤ 1) (T : ℕ) :
    ∑ h, (law r T h : ℝ) * Real.exp (((∑ k, surprise S r i (c k) T h ^ 2) / asked S i T h -
      harmonic (asked S i T h) / 4 : ℚ)) ≤ 1 := by
  induction T with
  | zero => simp [law, asked]
  | succ T ih =>
    rw [sum_law_succ_real]
    refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
      (Rat.cast_nonneg.mpr (law_nonneg hr T h₀))).trans ih
    simp only [surprise, total_snoc, asked_snoc]
    by_cases hi : i ∈ S T h₀
    · simp only [hi, ↓reduceIte, boolToRat, Bool.false_eq_true]
      set M : κ → ℚ := fun k => total S i (fun t h₀ b => c k t h₀ *
        ((if b = true then (1 : ℚ) else 0) - r t h₀)) T h₀ with hM
      set n : ℕ := asked S i T h₀ with hn
      have h := mul_le_mul_of_nonneg_left (exp_sq_step (M := fun k => (M k : ℝ))
        (w := fun k => (c k T h₀ : ℝ)) (by exact_mod_cast hc T h₀)
        (Rat.cast_nonneg.mpr (hr T h₀).1) (by exact_mod_cast (hr T h₀).2) (n := n)
        fun h0 k => by exact_mod_cast total_eq_zero S i _ h0)
        (Real.exp_pos (-(harmonic (n + 1) / 4 : ℚ))).le
      rw [mul_add, mul_left_comm _ (r T h₀ : ℝ), ← Real.exp_add,
        mul_left_comm _ (1 - (r T h₀ : ℝ)), ← Real.exp_add, ← Real.exp_add] at h
      refine le_trans (le_of_eq ?_) (h.trans (le_of_eq ?_))
      · push_cast
        congr 3 <;> ring
      · rw [harmonic_succ]
        push_cast
        congr 1
        ring
    · simp only [hi, ↓reduceIte, add_zero]
      linarith

end Exponential

/-! ## §2. Events of high probability -/

section Events

/-- **Exponential Moments Give Confidence at a Logarithmic Price**: if `exp (Ψ j)` has mean at most
`1` for each of finitely many quantities `Ψ j` of the answers, then `Ψ j ≤ L j` for all `j` at once
with probability at least `1 - ∑ j, exp (- L j)`. -/
theorem all_le_of_exp_le {J : Type*} [Fintype J] {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {T : ℕ} {Ψ : J → (Fin T → Bool) → ℝ}
    (hΨ : ∀ j, ∑ h, (law r T h : ℝ) * Real.exp (Ψ j h) ≤ 1) (L : J → ℝ) :
    1 - ∑ j, Real.exp (-L j) ≤
      ∑ h ∈ Finset.univ.filter (fun h => ∀ j, Ψ j h ≤ L j), (law r T h : ℝ) := by
  have hlaw : ∀ h, (0 : ℝ) ≤ law r T h := fun h => Rat.cast_nonneg.mpr (law_nonneg hr T h)
  have hbad : ∀ h, ¬ (∀ j, Ψ j h ≤ L j) → 1 ≤ ∑ j, Real.exp (-L j) * Real.exp (Ψ j h) :=
    fun h hh => by
      obtain ⟨j, hj⟩ := not_forall.mp hh
      push Not at hj
      calc (1 : ℝ) ≤ Real.exp (-L j) * Real.exp (Ψ j h) := by
            rw [← Real.exp_add, Real.one_le_exp_iff]
            linarith
        _ ≤ _ := Finset.single_le_sum (f := fun j => Real.exp (-L j) * Real.exp (Ψ j h))
            (fun j _ => by positivity) (Finset.mem_univ j)
  have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ (fun h => ∀ j, Ψ j h ≤ L j)
    fun h => (law r T h : ℝ)
  rw [law_sum_one_real] at hsplit
  have hsmall : ∑ h ∈ Finset.univ.filter (fun h => ¬ ∀ j, Ψ j h ≤ L j), (law r T h : ℝ) ≤
      ∑ j, Real.exp (-L j) := by
    calc _ ≤ ∑ h ∈ Finset.univ.filter (fun h => ¬ ∀ j, Ψ j h ≤ L j),
            (law r T h : ℝ) * ∑ j, Real.exp (-L j) * Real.exp (Ψ j h) :=
          Finset.sum_le_sum fun h hh =>
            le_mul_of_one_le_right (hlaw h) (hbad h (Finset.mem_filter.mp hh).2)
      _ ≤ ∑ h, (law r T h : ℝ) * ∑ j, Real.exp (-L j) * Real.exp (Ψ j h) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun h _ _ =>
            mul_nonneg (hlaw h) (Finset.sum_nonneg fun j _ => by positivity)
      _ = ∑ j, Real.exp (-L j) * ∑ h, (law r T h : ℝ) * Real.exp (Ψ j h) := by
          simp only [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun h _ => by ring
      _ ≤ ∑ j, Real.exp (-L j) := Finset.sum_le_sum fun j _ =>
          mul_le_of_le_one_right (Real.exp_pos _).le (hΨ j)
  linarith

/-- `all_le_of_exp_le` with failure probabilities given in bits. A bit costs `log 2 ≤ 7 / 10`. -/
theorem all_le_of_exp_le_log_two {J : Type*} [Fintype J] {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {T : ℕ} {Ψ : J → (Fin T → Bool) → ℝ}
    (hΨ : ∀ j, ∑ h, (law r T h : ℝ) * Real.exp (Ψ j h) ≤ 1) (ℓ : J → ℕ) :
    1 - ∑ j, (1 / 2) ^ ℓ j ≤
      ∑ h ∈ Finset.univ.filter (fun h => ∀ j, Ψ j h ≤ 7 / 10 * ℓ j), law r T h := by
  have h := all_le_of_exp_le hr hΨ fun j => 7 / 10 * (ℓ j : ℝ)
  have hexp : ∑ j, Real.exp (-(7 / 10 * (ℓ j : ℝ))) ≤ ∑ j, (1 / 2 : ℝ) ^ ℓ j :=
    Finset.sum_le_sum fun j _ => by
      rw [← Real.exp_log (by positivity : (0 : ℝ) < (1 / 2) ^ ℓ j), Real.exp_le_exp, Real.log_pow,
        one_div, Real.log_inv]
      have h1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9] :
        Real.log 2 ≤ 7 / 10) (Nat.cast_nonneg (α := ℝ) (ℓ j))
      linarith
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  exact (sub_le_sub_left hexp 1).trans h

/-- `Ψ`, frozen as soon as it exceeds `L`. -/
private noncomputable def frozen (L : ℝ) (Ψ : (t : ℕ) → (Fin t → Bool) → ℝ) :
    (t : ℕ) → (Fin t → Bool) → ℝ
  | 0, h => Ψ 0 h
  | t + 1, h =>
    if L < frozen L Ψ t (Fin.init h) then frozen L Ψ t (Fin.init h) else Ψ (t + 1) h

private theorem frozen_eq {L : ℝ} {Ψ : (t : ℕ) → (Fin t → Bool) → ℝ} {t : ℕ} {h : Fin t → Bool}
    (hL : frozen L Ψ t h ≤ L) : frozen L Ψ t h = Ψ t h := by
  cases t with
  | zero => rfl
  | succ t =>
    rw [frozen] at hL ⊢
    split_ifs at hL ⊢ with h1
    · exact absurd hL (not_le.mpr h1)
    · rfl

private theorem frozen_prefix {L : ℝ} {Ψ : (t : ℕ) → (Fin t → Bool) → ℝ} {T : ℕ}
    {h : Fin T → Bool} (hL : frozen L Ψ T h ≤ L) {t : ℕ} (ht : t ≤ T) :
    Ψ t (pathPrefix ht h) ≤ L := by
  induction T with
  | zero =>
    obtain rfl := Nat.le_zero.mp ht
    exact (frozen_eq hL).symm.le.trans hL
  | succ T ih =>
    rcases ht.eq_or_lt with rfl | hlt
    · rw [pathPrefix_refl]
      exact (frozen_eq hL).symm.le.trans hL
    · have hinit : frozen L Ψ T (Fin.init h) ≤ L := by
        rw [frozen] at hL
        split_ifs at hL with h1
        · exact hL
        · exact not_lt.mp h1
      exact ih hinit (Nat.lt_succ_iff.mp hlt)

/-- **At All Times at Once**: suppose every `exp (Ψ j)` starts at most at `1` and does not grow on
average from one round to the next. Then each `Ψ j` stays below its bound at every round up to `T`,
with the same probability that `all_le_of_exp_le_log_two` gives for round `T` alone. -/
theorem all_times_le_of_exp_le {J : Type*} [Fintype J] {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {Ψ : J → (t : ℕ) → (Fin t → Bool) → ℝ}
    (h0 : ∀ j h, Ψ j 0 h ≤ 0)
    (hstep : ∀ j t h₀, (r t h₀ : ℝ) * Real.exp (Ψ j (t + 1) (Fin.snoc h₀ true)) +
      (1 - r t h₀) * Real.exp (Ψ j (t + 1) (Fin.snoc h₀ false)) ≤ Real.exp (Ψ j t h₀))
    (ℓ : J → ℕ) (T : ℕ) :
    1 - ∑ j, (1 / 2) ^ ℓ j ≤ ∑ h ∈ Finset.univ.filter (fun h : Fin T → Bool =>
      ∀ j t, ∀ ht : t ≤ T, Ψ j t (pathPrefix ht h) ≤ 7 / 10 * ℓ j), law r T h := by
  have hmean : ∀ j t, ∑ h, (law r t h : ℝ) * Real.exp (frozen (7 / 10 * ℓ j) (Ψ j) t h) ≤ 1 :=
    fun j t => by
    induction t with
    | zero =>
      rw [Fintype.sum_unique]
      simp only [law, frozen, Rat.cast_one, one_mul, Real.exp_le_one_iff]
      exact h0 j _
    | succ t ih =>
      rw [sum_law_succ_real]
      refine (Finset.sum_le_sum fun h₀ _ => mul_le_mul_of_nonneg_left ?_
        (Rat.cast_nonneg.mpr (law_nonneg hr t h₀))).trans ih
      by_cases h1 : 7 / 10 * (ℓ j : ℝ) < frozen (7 / 10 * ℓ j) (Ψ j) t h₀
      · simp only [frozen, Fin.init_snoc, h1, ↓reduceIte]
        linarith
      · have h2 := frozen_eq (not_lt.mp h1)
        simp only [frozen, Fin.init_snoc, h1, ↓reduceIte]
        rw [h2]
        exact hstep j t h₀
  refine (all_le_of_exp_le_log_two hr (fun j => hmean j T) ℓ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => law_nonneg hr T h)
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j t ht =>
    frozen_prefix ((Finset.mem_filter.mp hh).2 j) ht⟩

/-- `all_le_of_exp_le` in exact rational arithmetic, with failure probabilities given in bits. -/
theorem all_le_of_exp_le_bits {J : Type*} [Fintype J] {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) {T : ℕ} {Ψ : J → (Fin T → Bool) → ℚ}
    (hΨ : ∀ j, ∑ h, (law r T h : ℝ) * Real.exp (Ψ j h) ≤ 1) (ℓ : J → ℕ) :
    1 - ∑ j, (1 / 2) ^ ℓ j ≤ ∑ h ∈ Finset.univ.filter (fun h => ∀ j, Ψ j h ≤ ℓ j), law r T h := by
  have h := all_le_of_exp_le hr hΨ fun j => (ℓ j : ℝ)
  have hexp : ∑ j, Real.exp (-(ℓ j : ℝ)) ≤ ∑ j, (1 / 2 : ℝ) ^ ℓ j :=
    Finset.sum_le_sum fun j _ => by
      rw [← mul_neg_one, Real.exp_nat_mul]
      refine pow_le_pow_left₀ (Real.exp_pos _).le ?_ _
      rw [Real.exp_neg, one_div]
      exact inv_anti₀ two_pos (by linarith [Real.exp_one_gt_d9])
  rw [← Rat.cast_le (K := ℝ)]
  push_cast
  refine ((sub_le_sub_left hexp 1).trans h).trans (le_of_eq (Finset.sum_congr ?_ fun _ _ => rfl))
  ext h
  simp only [Finset.mem_filter]
  norm_cast

variable {ι : Type*} [DecidableEq ι]

private theorem sum_sq_le_of_div_le {J κ : Type*} [Fintype κ]
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) {r : (t : ℕ) → (Fin t → Bool) → ℚ} (i : J → ι)
    (c : J → κ → (t : ℕ) → (Fin t → Bool) → ℚ) (j : J) {T : ℕ} (h : Fin T → Bool) {L : ℝ}
    (hj : (∑ k, (surprise S r (i j) (c j k) T h : ℝ) ^ 2) / asked S (i j) T h -
      harmonic (asked S (i j) T h) / 4 ≤ L) :
    ∑ k, (surprise S r (i j) (c j k) T h : ℝ) ^ 2 ≤
      asked S (i j) T h * (harmonic (asked S (i j) T h) / 4 + L) := by
  rcases Nat.eq_zero_or_pos (asked S (i j) T h) with h0 | hpos
  · have hz : ∑ k, (surprise S r (i j) (c j k) T h : ℝ) ^ 2 = 0 := Finset.sum_eq_zero fun k _ => by
      rw [surprise, total_eq_zero S (i j) _ h0]
      simp
    simp [hz, h0]
  · have hn : 0 < (asked S (i j) T h : ℝ) := by exact_mod_cast hpos
    rw [← div_le_iff₀' hn]
    linarith

/-- **Noise Is Small Against Its Own Count, With High Probability**: finitely many families of sums
of answers minus chances, each family over the active rounds of its own group `i j` and with
coefficients whose squares add up to at most `1` at each round. With probability at least
`1 - ∑ j, exp (- L j)`, every family has sum of squares at most `n * (harmonic n / 4 + L j)`, where
`n` is the count of its group. -/
theorem surprise_sq_prob {J κ : Type*} [Fintype J] [Fintype κ]
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (i : J → ι)
    {c : J → κ → (t : ℕ) → (Fin t → Bool) → ℚ} (hc : ∀ j t h₀, ∑ k, c j k t h₀ ^ 2 ≤ 1)
    (L : J → ℝ) (T : ℕ) :
    1 - ∑ j, Real.exp (-L j) ≤ ∑ h ∈ Finset.univ.filter (fun h => ∀ j,
      ((∑ k, surprise S r (i j) (c j k) T h ^ 2 : ℚ) : ℝ) ≤
        asked S (i j) T h * (harmonic (asked S (i j) T h) / 4 + L j)), (law r T h : ℝ) := by
  refine (all_le_of_exp_le hr (fun j => exp_surprise_sq_le_one S hr (i j) (hc j) T) L).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
      Rat.cast_nonneg.mpr (law_nonneg hr T h))
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have hj := (Finset.mem_filter.mp hh).2 j
  push_cast at hj ⊢
  exact sum_sq_le_of_div_le S i c j h hj

/-- **One Sum Against a Random Count**: let `X` be the sum of answers minus chances over the active
rounds of group `i`, with coefficients of size at most `1` that may depend on earlier answers. With
probability at least `1 - δ`, `|X| ≤ √(n * (harmonic n / 4 + log (1 / δ)))`, where `n` is the
group's count, which may be random. Here `harmonic n ≤ 1 + log n`. -/
theorem abs_surprise_prob (S : (t : ℕ) → (Fin t → Bool) → Finset ι)
    {r : (t : ℕ) → (Fin t → Bool) → ℚ} (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (i : ι)
    {c : (t : ℕ) → (Fin t → Bool) → ℚ} (hc : ∀ t h₀, |c t h₀| ≤ 1) {δ : ℝ} (hδ : 0 < δ) (T : ℕ) :
    1 - δ ≤ ∑ h ∈ Finset.univ.filter (fun h => |(surprise S r i c T h : ℝ)| ≤
      √(asked S i T h * (harmonic (asked S i T h) / 4 + Real.log (1 / δ)))), (law r T h : ℝ) := by
  have h := surprise_sq_prob (J := Unit) (κ := Unit) S hr (fun _ => i) (c := fun _ _ => c)
    (fun _ t h₀ => by simpa using hc t h₀) (fun _ => Real.log (1 / δ)) T
  simp only [Finset.univ_unique, Finset.sum_singleton, one_div, Real.log_inv, neg_neg,
    Real.exp_log hδ] at h
  refine h.trans (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ =>
    Rat.cast_nonneg.mpr (law_nonneg hr T h))
  have := (Finset.mem_filter.mp hh).2 ()
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Real.abs_le_sqrt ?_⟩
  rw [one_div, Real.log_inv]
  exact_mod_cast this

/-- `surprise_sq_prob` in exact rational arithmetic, with failure probabilities given in bits:
family `j` fails with probability at most `(1 / 2) ^ ℓ j`, and pays `ℓ j` for it. -/
theorem surprise_sq_prob_bits {J κ : Type*} [Fintype J] [Fintype κ]
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) {r : (t : ℕ) → (Fin t → Bool) → ℚ}
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (i : J → ι)
    {c : J → κ → (t : ℕ) → (Fin t → Bool) → ℚ} (hc : ∀ j t h₀, ∑ k, c j k t h₀ ^ 2 ≤ 1)
    (ℓ : J → ℕ) (T : ℕ) :
    1 - ∑ j, (1 / 2) ^ ℓ j ≤ ∑ h ∈ Finset.univ.filter (fun h => ∀ j,
      ∑ k, surprise S r (i j) (c j k) T h ^ 2 ≤
        asked S (i j) T h * (harmonic (asked S (i j) T h) / 4 + ℓ j)), law r T h := by
  refine (all_le_of_exp_le_bits hr (fun j => exp_surprise_sq_le_one S hr (i j) (hc j) T) ℓ).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (fun h hh => ?_) fun h _ _ => law_nonneg hr T h)
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun j => ?_⟩
  have hj := (Finset.mem_filter.mp hh).2 j
  exact_mod_cast sum_sq_le_of_div_le (L := (ℓ j : ℝ)) S i c j h (by exact_mod_cast hj)

variable [Fintype ι]

/-- Answers for which every group's squared noise, added up over the forecast bins, is at most its
count times `harmonic n / 4 + ℓ i`, where `n` is that count. `ℓ i` is the number of bits of
confidence asked for group `i`. Compare `quiet`, which allows `harmonic T / (4 * δ i)`. -/
def calm (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (F r : (t : ℕ) → (Fin t → Bool) → ℚ) (m : ℕ)
    (ℓ : ι → ℕ) (T : ℕ) : Finset (Fin T → Bool) :=
  Finset.univ.filter fun h => ∀ i, ∑ k, noise S F r m i k T h ^ 2 ≤
    asked S i T h * (harmonic (asked S i T h) / 4 + ℓ i)

/-- The noise allowance of `calm` is at most that of `quiet` at the same failure probability, as
soon as `harmonic T ≥ 4`. -/
theorem calm_allowance_le {n T : ℕ} (hn : n ≤ T) (hT : 4 ≤ harmonic T) (ℓ : ℕ) :
    harmonic n / 4 + ℓ ≤ harmonic T / (4 * (1 / 2) ^ ℓ) := by
  have hmono : harmonic n ≤ harmonic T :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn) fun _ _ _ => by positivity
  have hpow : (ℓ : ℚ) + 1 ≤ 2 ^ ℓ := by exact_mod_cast Nat.lt_two_pow_self
  rw [one_div, inv_pow, ← div_div, div_inv_eq_mul]
  nlinarith

/-- The answers are calm except with probability `∑ i, (1 / 2) ^ ℓ i`. -/
theorem calm_prob (S : (t : ℕ) → (Fin t → Bool) → Finset ι)
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} (hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1)
    (hr : ∀ t h₀, 0 ≤ r t h₀ ∧ r t h₀ ≤ 1) (m : ℕ) (ℓ : ι → ℕ) (T : ℕ) :
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ calm S F r m ℓ T, law r T h :=
  surprise_sq_prob_bits S hr id (c := fun _ k t h₀ => tentWeight m k (F t h₀))
    (fun _ t h₀ => tentWeight_sq_sum_le_one m (hF t h₀).1 (hF t h₀).2) ℓ T

end Events

/-! ## §3. Recovering values with a logarithmic price for confidence -/

section Recovery

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- **Rare Questions, One at a Time, With Confidence in Bits**: under the existing forecaster, with
probability at least `1 - ∑ i, (1 / 2) ^ ℓ i`, every question `i` recovers its own value with an
error allowance that depends on how often `i` was asked and on `ℓ i`. Neither the run length nor
the other questions enter the allowance.

In `questions_recover_at_own_rate` a failure probability `δ i` costs `harmonic T / (2 * δ i)`. Here
`(1 / 2) ^ ℓ i` costs `2 * ℓ i`. -/
theorem questions_recover_in_bits (q : (t : ℕ) → (Fin t → Bool) → ι) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {v α : ι → ℚ} {δ_s : ℚ} (hα : ∀ i, α i ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀ p, 0 ≤ p → p ≤ 1 →
      |Y t h₀ p - ((1 - α (q t h₀)) * v (q t h₀) + α (q t h₀) * p)| ≤ δ_s)
    (ℓ : ι → ℕ) (T : ℕ) :
    let S : (t : ℕ) → (Fin t → Bool) → Finset ι := fun t h₀ => {q t h₀}
    let F := perfStochForecast (pick q) m
    let good := calm S F (fun t h₀ => Y t h₀ (F t h₀)) m ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, perfPathProb (pick q) m Y T h ∧
    ∀ h ∈ good, ∀ i, ∑ t ∈ rounds S i T h, |F t (before h t) - v i| ≤
      (rate m (asked S i T h) (6 + harmonic (asked S i T h) / 2 + 2 * ℓ i) +
        δ_s * asked S i T h) / |1 - α i| + 2 / (m + 1) * asked S i T h := by
  intro S F good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := perfStochForecast_in_unit (pick q) m
  refine ⟨?_, fun h hh i => ?_⟩
  · simp only [perfPathProb_eq_law]
    exact calm_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m ℓ T
  · have hmiss := one_question_miss_le q m i T h
    rw [mul_comm] at hmiss
    have := cone_recovery hF ((Finset.mem_filter.mp hh).2 i) hmiss (le_refl (v i)) (hα i) hδ_s
      fun t ht => by
        have hq : i = q t (before h t) := Finset.mem_singleton.mp (Finset.mem_filter.mp ht).2
        refine ⟨v i, le_rfl, le_rfl, ?_⟩
        have := hanch t (before h t) (F t (before h t)) (hF _ _).1 (hF _ _).2
        rwa [← hq] at this
    simp only [distToInterval_self] at this
    rwa [show ∀ H l : ℚ, 2 * 3 + 2 * (H / 4 + l) = 6 + H / 2 + 2 * l from
      fun H l => by ring] at this

/-- **Rare Groups That Overlap Others, With Confidence in Bits**: with the own-count forecaster the
same holds for groups that may be active together, each with its own interval of values. The
forecaster's own error, unlike the sampling noise, still carries the harmonic number of the run
length. -/
theorem groups_recover_in_bits {prio : ι → ℚ} (hprio : ∀ i, 0 < prio i)
    (S : (t : ℕ) → (Fin t → Bool) → Finset ι) (m : ℕ)
    {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {lo hi α : ι → ℚ} {δ_s : ℚ} (hv : ∀ i, lo i ≤ hi i) (hα : ∀ i, α i ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀, ∀ i ∈ S t h₀, ∀ p, 0 ≤ p → p ≤ 1 →
      ∃ v, lo i ≤ v ∧ v ≤ hi i ∧ |Y t h₀ p - ((1 - α i) * v + α i * p)| ≤ δ_s)
    (ℓ : ι → ℕ) (T : ℕ) :
    let F := ownForecast prio S m
    let r : (t : ℕ) → (Fin t → Bool) → ℚ := fun t h₀ => Y t h₀ (F t h₀)
    let good := calm S F r m ℓ T
    1 - ∑ i, (1 / 2) ^ ℓ i ≤ ∑ h ∈ good, law r T h ∧
    ∀ h ∈ good, ∀ i, ∑ t ∈ rounds S i T h, distToInterval (lo i) (hi i) (F t (before h t)) ≤
      (rate m (asked S i T h) (2 * ((2 + ∑ j, prio j) * harmonic T / prio i) +
        harmonic (asked S i T h) / 2 + 2 * ℓ i) + δ_s * asked S i T h) / |1 - α i| +
          2 / (m + 1) * asked S i T h := by
  intro F r good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := ownForecast_in_unit prio S m
  refine ⟨calm_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m ℓ T,
    fun h hh i => ?_⟩
  have := cone_recovery hF ((Finset.mem_filter.mp hh).2 i) (own_miss_le hprio S m
    (fun _ _ => Or.inr (Finset.subset_univ _)) (Finset.mem_univ i) T h) (hv i) (hα i) hδ_s
    fun t ht => hanch t _ i (Finset.mem_filter.mp ht).2 _ (hF _ _).1 (hF _ _).2
  rwa [show ∀ A H l : ℚ, 2 * A + 2 * (H / 4 + l) = 2 * A + H / 2 + 2 * l from
    fun A H l => by ring] at this

/-- Calm answers `h` are quiet for some shares `d`, which depend on `h`, with the same allowance. So
what a theorem says about every quiet `h`, for all shares, also holds for every calm `h`. The
probability of being calm is a separate matter, see `calm_prob`. -/
theorem exists_quiet_of_calm {S : (t : ℕ) → (Fin t → Bool) → Finset ι}
    {F r : (t : ℕ) → (Fin t → Bool) → ℚ} {m : ℕ} {ℓ : ι → ℕ} {T : ℕ} {h : Fin T → Bool}
    (hh : h ∈ calm S F r m ℓ T) :
    ∃ d : ι → ℚ, (∀ i, 0 < d i) ∧ h ∈ quiet S F r m d T ∧ ∀ i A,
      rate m (asked S i T h) (A + harmonic T / (2 * d i)) =
        rate m (asked S i T h) (A + harmonic (asked S i T h) / 2 + 2 * ℓ i) := by
  have hcalm := (Finset.mem_filter.mp hh).2
  have hpos : ∀ i, asked S i T h ≠ 0 →
      0 < harmonic T ∧ 0 < harmonic (asked S i T h) / 4 + ℓ i := fun i hi => by
    have hT : T ≠ 0 := fun h0 => hi (Nat.le_zero.mp (h0 ▸ asked_le S i T h))
    have := harmonic_pos hi
    exact ⟨harmonic_pos hT, by positivity⟩
  set d : ι → ℚ := fun i => if asked S i T h = 0 then 1 else
    harmonic T / (4 * (harmonic (asked S i T h) / 4 + ℓ i)) with hd
  have hval : ∀ i, asked S i T h ≠ 0 →
      harmonic T / (4 * d i) = harmonic (asked S i T h) / 4 + ℓ i := fun i hi => by
    obtain ⟨h1, h2⟩ := hpos i hi
    simp only [hd, hi, ↓reduceIte]
    field_simp
  refine ⟨d, fun i => ?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => ?_⟩, fun i A => ?_⟩
  · by_cases hi : asked S i T h = 0
    · simp [hd, hi]
    · obtain ⟨h1, h2⟩ := hpos i hi
      simp only [hd, hi, ↓reduceIte]
      positivity
  · by_cases hi : asked S i T h = 0
    · have := hcalm i
      rw [hi] at this ⊢
      simpa using this
    · rw [hval i hi]
      exact hcalm i
  · by_cases hi : asked S i T h = 0
    · simp [rate, hi]
    · congr 1
      linear_combination 2 * hval i hi

/-- **After a Certified Split, With Confidence in Bits (`ℚ`-exact)**: the setting and conclusions of
`certified_split_learns_at_own_rates`, with probability at least `1 - ∑ x, (1 / 2) ^ ℓ x` and with
the noise part of each allowance set by the concept's own count and `ℓ x`. -/
theorem certified_split_learns_in_bits {Ω Z Z' : Type*} [Fintype Z] [DecidableEq Z]
    [Fintype Z'] [DecidableEq Z']
    {φ : Ω → Z} {φ' : Ω → Z'} {π : Z' → Z} {C : DiffBounds Z ℚ} {C' : DiffBounds Z' ℚ}
    {ε_ret : ℚ} {w : Z → ℚ} {w' : Z' → ℚ}
    (hcert : ConceptSplitCertificate φ φ' π C C' ε_ret w w')
    {v' : Z' → ℚ} (hv' : C'.Allows v') (hunit : ∀ z', |v' z'| ≤ 1)
    (q : (t : ℕ) → (Fin t → Bool) → Z') (m : ℕ) {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    {α : Z → ℚ} {δ_s : ℚ} (hα : ∀ z, α z ≠ 1) (hδ_s : 0 ≤ δ_s)
    (hanch : ∀ t h₀ p, 0 ≤ p → p ≤ 1 →
      |Y t h₀ p - ((1 - α (π (q t h₀))) * v' (q t h₀) + α (π (q t h₀)) * p)| ≤ δ_s)
    (ℓ : Z ⊕ Z' → ℕ) (T : ℕ) :
    let S : (t : ℕ) → (Fin t → Bool) → Finset (Z ⊕ Z') :=
      fun t h₀ => {Sum.inl (π (q t h₀)), Sum.inr (q t h₀)}
    let parts : Z → ℚ := fun z => (Finset.univ.filter fun z' => π z' = z).card
    let F := ownForecast (Sum.elim (fun _ => 1) fun z' => 1 / parts (π z')) S m
    let r : (t : ℕ) → (Fin t → Bool) → ℚ := fun t h₀ => Y t h₀ (F t h₀)
    let good := calm S F r m ℓ T
    1 - ∑ x, (1 / 2) ^ ℓ x ≤ ∑ h ∈ good, law r T h ∧
    ∀ h ∈ good,
      let n : Z ⊕ Z' → ℚ := fun x => asked S x T h
      (∀ z', ∑ t ∈ rounds S (Sum.inr z') T h, |F t (before h t) - v' z'| ≤
        (rate m (asked S (Sum.inr z') T h) (8 * parts (π z') * harmonic T +
            harmonic (asked S (Sum.inr z') T h) / 2 + 2 * ℓ (Sum.inr z')) +
          δ_s * n (Sum.inr z')) / |1 - α (π z')| + 2 / (m + 1) * n (Sum.inr z')) ∧
      ∃ v : Z → ℚ, C.Allows v ∧ ∀ z, 0 < n (Sum.inl z) →
        |(∑ t ∈ rounds S (Sum.inl z) T h, F t (before h t)) / n (Sum.inl z) - v z| ≤
          ε_ret + ∑ z' ∈ Finset.univ.filter (fun z' => π z' = z),
              |n (Sum.inr z') / n (Sum.inl z) - w' z' / w z| +
            (rate m (asked S (Sum.inl z) T h) (8 * harmonic T +
              harmonic (asked S (Sum.inl z) T h) / 2 + 2 * ℓ (Sum.inl z)) / n (Sum.inl z) +
                δ_s) / |1 - α z| := by
  intro S parts F r good
  have hF : ∀ t h₀, 0 ≤ F t h₀ ∧ F t h₀ ≤ 1 := ownForecast_in_unit _ S m
  refine ⟨calm_prob S hF (fun t h₀ => hY t h₀ _ (hF t h₀).1 (hF t h₀).2) m ℓ T, fun h hh => ?_⟩
  obtain ⟨d, hd, hquiet, hrate⟩ := exists_quiet_of_calm hh
  have := (certified_split_learns_at_own_rates hcert hv' hunit q m hY hα hδ_s hanch hd T).2 h hquiet
  simp only [← hrate]
  exact this

end Recovery

end Rati.Values.RareQuestions
