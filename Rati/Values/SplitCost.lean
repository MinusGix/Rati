/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.RunningAverage
import Mathlib.Data.Int.CardIntervalMod
import Mathlib.MeasureTheory.Constructions.UnitInterval
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Splitting a Concept Multiplies the Questions Needed

A learner wants to know, for each of `k` parts of a concept, the chance `θ i` of a yes to a question
about that part. Each question is about one part, and the learner may choose it in the light of all
earlier answers. Choosing cleverly does not avoid the cost of the split: `k` parts need `k` times as
many questions as one, up to a factor that tends to `1` as the accuracy demanded increases.

The error measured is the expected squared error, averaged over the parts. A bound on it has to hold
for all chances `θ`.

## Results

* **`no_split_learned_faster`**: after `T` questions, however chosen, and for any way of estimating
  the parts from the answers, no bound on the error is below
  `(2 * a / (2 * a + 1)) ^ 2 / (4 * (T / k + 2 * a))`. Here `a ≥ 1` is any natural number.
* **`split_error_gt`**: the same with `a` chosen. After at most `r ^ 2 * k` questions, with `r ≥ 1`,
  every bound on the error is above `1 / (4 * (r + 2) ^ 2)`.
* **`schedule_error_le`**: when the order of the questions is fixed in advance, the running average
  of a part asked about `n` times has expected squared error at most
  `gain ^ 2 / (4 * (n + 2 * gain - 1))`. The answers may depend on the forecasts, if they are
  anchored as in `RunningAverage`.
* **`taking_turns_error_le`**: asking about the parts in turn, `n` times each, gives error at most
  `1 / (4 * (n + 1))`.
* **`split_question_cost`**: to bring the error down to `1 / (4 * (r + 2) ^ 2)`, more than
  `r ^ 2 * k` questions are needed and `(r + 2) ^ 2 * k` are enough. This holds for every `k`,
  including `k = 1`.

## The argument for the lower bound

The chances get independent symmetric Beta densities as a prior. For one part, integration by parts
(`integral_beta_parts`) bounds the error of any guess from below by the prior mean of
`θ i * (1 - θ i)`, less a multiple of the number of times the part was asked about (`error_ge`).
Summed over all answers the first term does not depend on how the questions were chosen. Summed over
the parts the second depends only on `T`.

## What is not covered

* The two bounds agree only to first order, as the number of questions per part grows. The best
  possible error is not determined.
* The parts are unrelated: the lower bound is against all `θ` in the unit cube. It says nothing
  about parts whose chances are known to be close to each other or to that of the old concept.
* The error is a mean over the parts with equal weights, in expectation over the answers. There is
  no lower bound here for weighted errors or for the probability of a large error.
* The lower bound is for answers with fixed chances. The questions and the estimates are functions
  of the answers, without randomness of the learner's own.
-/

namespace Rati.Values.SplitCost

open scoped BigOperators unitInterval
open MeasureTheory
open Rati.LogicalInduction.BanditDefensiveLI Rati.LogicalInduction.OnlineCalibration
open Rati.LogicalInduction.PerformativeOmniprediction
open Rati.Values.RareQuestions Rati.Values.RunningAverage

/-! ## §1. The chance of a run of answers -/

section Law

variable {ι : Type*} [DecidableEq ι]

/-- How often question `i` was asked and got the answer `b`. -/
private def tally (q : (t : ℕ) → (Fin t → Bool) → ι) (b : Bool) (i : ι) :
    (t : ℕ) → (Fin t → Bool) → ℕ
  | 0, _ => 0
  | t + 1, h => tally q b i t (Fin.init h) +
      if i = q t (Fin.init h) ∧ h (Fin.last t) = b then 1 else 0

private theorem tally_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (b : Bool) (i : ι) (t : ℕ)
    (h₀ : Fin t → Bool) (c : Bool) : tally q b i (t + 1) (Fin.snoc h₀ c) =
      tally q b i t h₀ + if i = q t h₀ ∧ c = b then 1 else 0 := by
  conv_lhs => unfold tally
  simp only [Fin.init_snoc, Fin.snoc_last]

private theorem tally_add (q : (t : ℕ) → (Fin t → Bool) → ι) (i : ι) (T : ℕ) (h : Fin T → Bool) :
    tally q true i T h + tally q false i T h = asked (one q) i T h := by
  induction T with
  | zero => rfl
  | succ T ih =>
    simp only [tally, asked, one, Finset.mem_singleton, ← ih]
    cases h (Fin.last T) <;> by_cases hq : i = q T (Fin.init h) <;> simp [hq] <;> omega

variable [Fintype ι]

private theorem sum_asked (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ) (h : Fin T → Bool) :
    ∑ i, asked (one q) i T h = T := by
  induction T with
  | zero => simp [asked]
  | succ T ih => simp [asked, Finset.sum_add_distrib, ih, one]

/-- The chance of the answers `h` when question `i` gets a yes with chance `x i`. It is `law` over
the reals, written as a product over the questions. -/
private def chance (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ) (h : Fin T → Bool) (x : ι → ℝ) :
    ℝ :=
  ∏ i, x i ^ tally q true i T h * (1 - x i) ^ tally q false i T h

private theorem chance_snoc (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ) (h₀ : Fin T → Bool)
    (b : Bool) (x : ι → ℝ) : chance q (T + 1) (Fin.snoc h₀ b) x =
      chance q T h₀ x * if b then x (q T h₀) else 1 - x (q T h₀) := by
  simp only [chance, tally_snoc]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ (q T h₀)),
    ← Finset.mul_prod_erase (a := q T h₀) _ (fun i => x i ^ _ * _) (Finset.mem_univ _),
    Finset.prod_congr rfl (g := fun i => x i ^ tally q true i T h₀ *
      (1 - x i) ^ tally q false i T h₀) fun i hi => by simp [Finset.ne_of_mem_erase hi]]
  cases b <;> simp [pow_succ] <;> ring

private theorem law_eq_chance (q : (t : ℕ) → (Fin t → Bool) → ι) (θ : ι → ℚ) (T : ℕ)
    (h : Fin T → Bool) :
    (law (fun t h₀ => θ (q t h₀)) T h : ℝ) = chance q T h fun i => (θ i : ℝ) := by
  induction T with
  | zero => simp [law, chance, tally]
  | succ T ih =>
    obtain ⟨h₀, b, rfl⟩ : ∃ h₀ b, h = Fin.snoc h₀ b :=
      ⟨Fin.init h, h (Fin.last T), (Fin.snoc_init_self h).symm⟩
    rw [law_snoc, chance_snoc, Rat.cast_mul, ih]
    cases b <;> simp

private theorem continuous_chance (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ)
    (h : Fin T → Bool) : Continuous (chance q T h) := by
  unfold chance
  fun_prop

omit [DecidableEq ι] [Fintype ι] in
/-- A bound on a continuous function of the chances holds on the unit cube if it holds at rational
points. -/
private theorem le_of_rat_le {F : (ι → ℝ) → ℝ} (hF : Continuous F) {C : ℝ}
    (hC : ∀ θ : ι → ℚ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) → F (fun i => (θ i : ℝ)) ≤ C) (x : ι → I) :
    F (fun i => (x i : ℝ)) ≤ C := by
  have hclamp : Continuous fun y : ι → ℝ => F fun i => max 0 (min 1 (y i)) := by fun_prop
  have hdense : DenseRange fun (θ : ι → ℚ) (i : ι) => (θ i : ℝ) :=
    DenseRange.piMap fun _ => Rat.denseRange_cast
  have h := hdense.induction_on (p := fun y => F (fun i => max 0 (min 1 (y i))) ≤ C)
    (fun i => (x i : ℝ)) (isClosed_le hclamp continuous_const) fun θ => by
      have := hC (fun i => max 0 (min 1 (θ i))) fun i =>
        ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
      simpa using this
  simpa [min_eq_right (x _).2.2, max_eq_right (x _).2.1] using h

private theorem sum_chance (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ) (x : ι → I) :
    ∑ h, chance q T h (fun i => (x i : ℝ)) = 1 := by
  have hc : Continuous fun y => ∑ h, chance q T h y :=
    continuous_finsetSum _ fun h _ => continuous_chance q T h
  have hrat : ∀ θ : ι → ℚ, ∑ h, chance q T h (fun i => (θ i : ℝ)) = 1 := fun θ => by
    simp only [← law_eq_chance, ← Rat.cast_sum, law_sum_one, Rat.cast_one]
  refine le_antisymm (le_of_rat_le hc (fun θ _ => (hrat θ).le) x) ?_
  have := le_of_rat_le (F := fun y => -∑ h, chance q T h y) hc.neg (C := -1)
    (fun θ _ => by rw [hrat θ]) x
  linarith

end Law

/-! ## §2. One part with a prior -/

section Prior

/-- An unnormalised Beta density. -/
private def beta (m n : ℕ) (x : I) : ℝ := (x : ℝ) ^ m * (1 - x) ^ n

private theorem beta_nonneg (m n : ℕ) (x : I) : 0 ≤ beta m n x :=
  mul_nonneg (pow_nonneg x.2.1 _) (pow_nonneg (sub_nonneg.mpr x.2.2) _)

private theorem continuous_beta (m n : ℕ) : Continuous (beta m n) := by
  unfold beta
  fun_prop

private theorem integrable_of_continuous {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {f : X → ℝ}
    (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

private theorem integral_unit (f : ℝ → ℝ) : ∫ x : I, f x = ∫ x in (0 : ℝ)..1, f x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  exact integral_subtype measurableSet_Icc f

/-- Integration by parts: the derivative of `(α * x + β) * x ^ (m + 1) * (1 - x) ^ (n + 1)`
integrates to zero. -/
private theorem integral_beta_parts (m n : ℕ) (α β : ℝ) :
    ∫ x : I, beta m n x * ((α * x + β) * ((m + 1) - (m + n + 2) * x) + α * (x * (1 - x))) = 0 := by
  have hd : ∀ x : ℝ, HasDerivAt (fun x => (α * x + β) * (x ^ (m + 1) * (1 - x) ^ (n + 1)))
      (x ^ m * (1 - x) ^ n * ((α * x + β) * ((m + 1) - (m + n + 2) * x) + α * (x * (1 - x)))) x :=
    fun x => by
      have h1 : HasDerivAt (fun x : ℝ => α * x + β) α x := by
        simpa using ((hasDerivAt_id x).const_mul α).add_const β
      have h2 : HasDerivAt (fun x : ℝ => 1 - x) (-1) x := by
        simpa using (hasDerivAt_id x).const_sub 1
      refine (h1.mul ((hasDerivAt_pow (m + 1) x).mul (h2.pow (n + 1)))).congr_deriv ?_
      push_cast
      simp only [Pi.mul_apply, Pi.pow_apply]
      ring
  refine (integral_unit fun x : ℝ => x ^ m * (1 - x) ^ n *
    ((α * x + β) * ((m + 1) - (m + n + 2) * x) + α * (x * (1 - x)))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp

private theorem integral_beta_pos (m n : ℕ) : 0 < ∫ x, beta m n x := by
  refine (integral_unit fun x : ℝ => x ^ m * (1 - x) ^ n).symm ▸
    intervalIntegral.intervalIntegral_pos_of_pos_on
      (Continuous.intervalIntegrable (by fun_prop) _ _) (fun x hx => ?_) zero_lt_one
  have := sub_pos.mpr hx.2
  have := hx.1
  positivity

/-- The mean of `x * (1 - x)` under the symmetric prior. -/
private theorem prior_spread (b : ℕ) : ∫ x, beta b b x * (x * (1 - x)) =
    (b + 1) / (2 * (2 * b + 3)) * ∫ x, beta b b x := by
  have hb : (2 * b + 3 : ℝ) ≠ 0 := by positivity
  have h := integral_beta_parts b b (1 / (2 * b + 3)) (-(1 / (2 * (2 * b + 3))))
  have he : ∀ x : I, beta b b x * ((1 / (2 * b + 3) * x + -(1 / (2 * (2 * b + 3)))) *
      ((b + 1) - (b + b + 2) * x) + 1 / (2 * b + 3) * (x * (1 - x))) =
        beta b b x * (x * (1 - x)) - (b + 1) / (2 * (2 * b + 3)) * beta b b x := fun x => by
    field_simp
    ring
  have hc := continuous_beta b b
  simp only [he] at h
  rw [integral_sub (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)), integral_const_mul] at h
  linarith

/-- A lower bound for the squared error of a guess `c` for the chance `x` under a Beta density. It
does not depend on `c`, and the number `μ` is free. -/
private theorem error_ge (m n : ℕ) (c μ : ℝ) :
    2 * μ * (∫ x, beta m n x * (x * (1 - x))) - μ ^ 2 * (m + n + 2) / 4 * ∫ x, beta m n x ≤
      ∫ x, beta m n x * (c - x) ^ 2 := by
  have hc := continuous_beta m n
  have h := integral_beta_parts m n (μ ^ 2 * (m + n + 2) - 2 * μ) (2 * μ * c - μ ^ 2 * (m + 1))
  rw [← integral_const_mul, ← integral_const_mul, ← integral_sub
    (integrable_of_continuous (by fun_prop)) (integrable_of_continuous (by fun_prop)),
    ← sub_nonneg, ← integral_sub (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)), ← h]
  refine integral_mono (integrable_of_continuous (by fun_prop))
    (integrable_of_continuous (by fun_prop)) fun x => ?_
  have h1 : 0 ≤ (c - x - μ * ((m + 1) - (m + n + 2) * x)) ^ 2 +
      μ ^ 2 * (m + n + 2) * ((x : ℝ) - 1 / 2) ^ 2 := by positivity
  have := mul_nonneg (beta_nonneg m n x) h1
  dsimp only
  linarith

end Prior

/-! ## §3. No method learns the parts of a concept faster -/

section LowerBound

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- Independent parts: a factor that depends on one part is integrated over that part alone. -/
private theorem integral_part (g : ι → I → ℝ) (i : ι) (F : I → ℝ) :
    ∫ x : ι → I, (∏ j, g j (x j)) * F (x i) =
      (∏ j ∈ Finset.univ.erase i, ∫ y, g j y) * ∫ y, g i y * F y := by
  have h := integral_fintype_prod_volume_eq_prod (𝕜 := ℝ)
    (Function.update g i fun y => g i y * F y)
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self,
    Finset.prod_congr rfl (g := fun j => ∫ y, g j y) fun j hj => by
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]] at h
  rw [← h]
  refine integral_congr_ae (.of_forall fun x => ?_)
  dsimp only
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ i),
    ← Finset.prod_erase_mul _ (fun j => Function.update g i _ j (x j)) (Finset.mem_univ i),
    Function.update_self, mul_assoc]
  congr 1
  exact Finset.prod_congr rfl fun j hj => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The unnormalised prior: independent symmetric Beta densities. -/
private def prior (b : ℕ) (x : ι → I) : ℝ := ∏ i, beta b b (x i)

omit [DecidableEq ι] in
private theorem continuous_prior (b : ℕ) : Continuous (prior (ι := ι) b) :=
  continuous_finsetProd _ fun i _ => (continuous_beta b b).comp (continuous_apply i)

private theorem prior_mul_chance (b : ℕ) (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ)
    (h : Fin T → Bool) (x : ι → I) : prior b x * chance q T h (fun i => (x i : ℝ)) =
      ∏ i, beta (b + tally q true i T h) (b + tally q false i T h) (x i) := by
  rw [prior, chance, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [beta, pow_add]
  ring

/-- `error_ge` for part `i` after the answers `h`, when all parts have a prior. -/
private theorem part_error_ge (b : ℕ) (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ)
    (h : Fin T → Bool) (i : ι) (c μ : ℝ) :
    2 * μ * (∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) * (x i * (1 - x i))) -
      μ ^ 2 / 4 * ((asked (one q) i T h + 2 * (b + 1)) *
        ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ))) ≤
      ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) * (c - x i) ^ 2 := by
  set g : ι → I → ℝ := fun j => beta (b + tally q true j T h) (b + tally q false j T h) with hg
  have hone := integral_part g i fun _ => 1
  have hspread := integral_part g i fun y => y * (1 - y)
  have herr := integral_part g i fun y => (c - y) ^ 2
  simp only [mul_one] at hone
  simp only [prior_mul_chance]
  rw [hone, hspread, herr]
  have hP : 0 ≤ ∏ j ∈ Finset.univ.erase i, ∫ y, g j y :=
    Finset.prod_nonneg fun j _ => (integral_beta_pos _ _).le
  have hmul := mul_le_mul_of_nonneg_left (error_ge (b + tally q true i T h)
    (b + tally q false i T h) c μ) hP
  have hN : (asked (one q) i T h : ℝ) = tally q true i T h + tally q false i T h := by
    rw [← tally_add]
    push_cast
    rfl
  refine le_trans (le_of_eq ?_) hmul
  rw [hN]
  push_cast
  ring

/-- `part_error_ge` summed over the parts and the answers. How the questions were chosen no longer
matters. -/
private theorem bayes_bound [Nonempty ι] (q : (t : ℕ) → (Fin t → Bool) → ι) (T b : ℕ)
    (f : (Fin T → Bool) → ι → ℝ) {C : ℝ}
    (hC : ∀ x : ι → I, ∑ i, ∑ h, chance q T h (fun i => (x i : ℝ)) * (f h i - x i) ^ 2 ≤
      Fintype.card ι * C) (μ : ℝ) :
    2 * μ * (Fintype.card ι * ((b + 1) / (2 * (2 * b + 3)))) -
      μ ^ 2 / 4 * (T + 2 * (b + 1) * Fintype.card ι) ≤ Fintype.card ι * C := by
  set Z : ℝ := ∫ x : ι → I, prior b x with hZ
  have hZpos : 0 < Z := by
    rw [hZ]
    unfold prior
    rw [integral_fintype_prod_volume_eq_prod]
    exact Finset.prod_pos fun i _ => integral_beta_pos _ _
  have hprior := continuous_prior (ι := ι) b
  have hch : ∀ h, Continuous fun x : ι → I => chance q T h (fun i => (x i : ℝ)) := fun h =>
    (continuous_chance q T h).comp (by fun_prop)
  -- averaging a function of the chances over all answers
  have hsum : ∀ F : (ι → I) → ℝ, Continuous F →
      ∑ h, ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) * F x =
        ∫ x, prior b x * F x := fun F hF => by
    have hint : ∀ h, Integrable fun x : ι → I => prior b x *
        chance q T h (fun i => (x i : ℝ)) * F x := fun h =>
      integrable_of_continuous ((hprior.mul (hch h)).mul hF)
    rw [← integral_finsetSum _ fun h _ => hint h]
    refine integral_congr_ae (.of_forall fun x => ?_)
    dsimp only
    rw [← Finset.sum_mul, ← Finset.mul_sum, sum_chance, mul_one]
  have hspread : ∀ i, ∑ h, ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) *
      (x i * (1 - x i)) = (b + 1) / (2 * (2 * b + 3)) * Z := fun i => by
    rw [hsum (fun x => x i * (1 - x i)) (by fun_prop)]
    have h1 := integral_part (fun _ : ι => beta b b) i fun y => y * (1 - y)
    have h2 := integral_part (fun _ : ι => beta b b) i fun _ => 1
    simp only [mul_one] at h2
    rw [hZ]
    unfold prior
    rw [h1, h2, prior_spread]
    ring
  have hcount : ∑ i, ∑ h, (asked (one q) i T h + 2 * (b + 1) : ℝ) *
      ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) =
        (T + 2 * (b + 1) * Fintype.card ι) * Z := by
    have h1 := hsum (fun _ => 1) continuous_const
    simp only [mul_one] at h1
    rw [Finset.sum_comm, hZ, ← h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.sum_mul, Finset.sum_add_distrib, ← Nat.cast_sum, sum_asked, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    ring
  have hrisk : ∑ i, ∑ h, ∫ x : ι → I, prior b x * chance q T h (fun i => (x i : ℝ)) *
      (f h i - x i) ^ 2 ≤ Fintype.card ι * C * Z := by
    have hint : ∀ i h, Integrable fun x : ι → I => prior b x *
        chance q T h (fun i => (x i : ℝ)) * (f h i - x i) ^ 2 := fun i h =>
      integrable_of_continuous ((hprior.mul (hch h)).mul (by fun_prop))
    rw [Finset.sum_congr rfl fun i _ => (integral_finsetSum _ fun h _ => hint i h).symm,
      ← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun h _ => hint i h, hZ,
      ← integral_const_mul]
    refine integral_mono (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun h _ =>
      hint i h) (integrable_of_continuous (by fun_prop)) fun x => ?_
    have h0 : 0 ≤ prior b x := Finset.prod_nonneg fun i _ => beta_nonneg b b (x i)
    have := mul_le_mul_of_nonneg_left (hC x) h0
    simp only [Finset.mul_sum, ← mul_assoc] at this
    dsimp only
    linarith
  have htotal := (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun h _ =>
    part_error_ge b q T h i (f h i) μ).trans hrisk
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, hspread, hcount, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at htotal
  refine le_of_mul_le_mul_right (le_trans (le_of_eq ?_) htotal) hZpos
  ring

/-- **No Split Is Learned Faster**: `T` questions are asked about the parts `ι`, each chosen in the
light of the earlier answers, and part `i` gets a yes with chance `θ i`. The parts are then
estimated by any function `f` of the answers. If the expected squared error, averaged over the
parts, is at most `C` for all chances `θ`, then `C` is at least about `1 / (4 * n)`, where
`n = T / k` is the number of questions per part. The number `a` is free. It is the parameter of the
Beta prior in the proof, and any choice of the order of `√n` makes the bound `1 / (4 * n)` to first
order. -/
theorem no_split_learned_faster {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ) {a : ℕ} (ha : 1 ≤ a)
    (f : (Fin T → Bool) → ι → ℚ) {C : ℚ}
    (hC : ∀ θ : ι → ℚ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      ∑ i, ∑ h, law (fun t h₀ => θ (q t h₀)) T h * (f h i - θ i) ^ 2 ≤ Fintype.card ι * C) :
    (2 * a / (2 * a + 1)) ^ 2 / (4 * ((T : ℚ) / Fintype.card ι + 2 * a)) ≤ C := by
  classical
  obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
  set k : ℕ := Fintype.card ι with hk
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr Fintype.card_pos
  have hcont : Continuous fun y : ι → ℝ =>
      ∑ i, ∑ h, chance q T h y * ((f h i : ℝ) - y i) ^ 2 :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun h _ =>
      (continuous_chance q T h).mul (by fun_prop)
  have hreal := le_of_rat_le hcont (C := k * C) fun θ hθ => by
    simp only [← law_eq_chance]
    exact_mod_cast hC θ hθ
  have hN : (0 : ℝ) < T + 2 * (b + 1) * k := by positivity
  have h := bayes_bound q T b (fun h i => (f h i : ℝ)) hreal
    (4 * (k * ((b + 1) / (2 * (2 * b + 3)))) / (T + 2 * (b + 1) * k))
  rw [← hk] at h
  have hgoal : (2 * (b + 1) / (2 * (b + 1) + 1)) ^ 2 / (4 * ((T : ℝ) / k + 2 * (b + 1))) ≤ C := by
    refine le_of_mul_le_mul_left (le_trans (le_of_eq ?_) h) hk0
    have h3 : (2 * b + 3 : ℝ) ≠ 0 := by positivity
    have h4 : (2 * (b + 1) + 1 : ℝ) = 2 * b + 3 := by ring
    have h5 : (T : ℝ) / k + 2 * (b + 1) = (T + 2 * (b + 1) * k) / k := by field_simp
    rw [h4, h5]
    field_simp
    ring
  have : (((2 * ((b + 1 : ℕ) : ℚ) / (2 * ((b + 1 : ℕ) : ℚ) + 1)) ^ 2 /
      (4 * ((T : ℚ) / k + 2 * ((b + 1 : ℕ) : ℚ))) : ℚ) : ℝ) ≤ C := by
    push_cast
    exact hgoal
  exact_mod_cast this

/-- **Few Questions per Part Leave a Large Error**: after at most `r ^ 2` questions per part, no
bound on the average expected squared error is as small as `1 / (4 * (r + 2) ^ 2)`. By
`taking_turns_error_le`, `r ^ 2` questions per part can achieve `1 / (4 * (r ^ 2 + 1))`. -/
theorem split_error_gt {ι : Type*} [Fintype ι] [Nonempty ι]
    (q : (t : ℕ) → (Fin t → Bool) → ι) {T r : ℕ} (hr : 1 ≤ r)
    (hT : T ≤ r ^ 2 * Fintype.card ι) (f : (Fin T → Bool) → ι → ℚ) {C : ℚ}
    (hC : ∀ θ : ι → ℚ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
      ∑ i, ∑ h, law (fun t h₀ => θ (q t h₀)) T h * (f h i - θ i) ^ 2 ≤ Fintype.card ι * C) :
    1 / (4 * ((r : ℚ) + 2) ^ 2) < C := by
  have hk0 : (0 : ℚ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hn : (T : ℚ) / Fintype.card ι ≤ r ^ 2 := by
    rw [div_le_iff₀ hk0]
    exact_mod_cast hT
  have hn0 : (0 : ℚ) ≤ (T : ℚ) / Fintype.card ι := by positivity
  have hr' : (1 : ℚ) ≤ r := by exact_mod_cast hr
  obtain ⟨a, ha, hra⟩ : ∃ a : ℕ, 1 ≤ a ∧ (r = 2 * a ∨ r + 1 = 2 * a) :=
    ⟨(r + 1) / 2, by omega, by omega⟩
  refine lt_of_lt_of_le ?_ (no_split_learned_faster q T ha f hC)
  set n : ℚ := (T : ℚ) / Fintype.card ι
  rcases hra with h | h
  · have h' : (2 * a : ℚ) = r := by exact_mod_cast h.symm
    rw [h', div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((r : ℚ) + 1) ^ 2 * (4 * (n + r)) ≤ (r + 1) ^ 2 * (4 * (r ^ 2 + r)) := by gcongr
    nlinarith [mul_pos (by linarith : (0 : ℚ) < r) (by nlinarith : (0 : ℚ) < r ^ 2 + r - 1)]
  · have h' : (2 * a : ℚ) = r + 1 := by exact_mod_cast h.symm
    rw [h', div_pow, div_div, div_lt_div_iff₀ (by positivity) (by positivity)]
    have h1 : ((r : ℚ) + 1 + 1) ^ 2 * (4 * (n + (r + 1))) ≤
        (r + 1 + 1) ^ 2 * (4 * (r ^ 2 + (r + 1))) := by gcongr
    have h2 : (0 : ℚ) < r ^ 3 + 4 * r ^ 2 + 4 * r := by positivity
    nlinarith

end LowerBound

/-! ## §4. A fixed schedule matches this -/

section Schedule

variable {ι : Type*} [DecidableEq ι]

private theorem asked_schedule (s : ℕ → ι) (i : ι) (T : ℕ) (h : Fin T → Bool) :
    asked (one fun t _ => s t) i T h = T.count fun t => s t = i := by
  induction T with
  | zero => simp [asked]
  | succ T ih =>
    rw [asked, ih, Nat.count_succ]
    simp only [one, Finset.mem_singleton, eq_comm]

/-- **Error Under a Fixed Schedule**: when round `t` is about part `s t` whatever the answers, the
running average of a part has expected squared distance to its value interval at most
`gain ^ 2 / (4 * (n + 2 * gain - 1))`, where `n` is the number of rounds about that part.
`repeated_question_error_le` is the case of a single part. -/
theorem schedule_error_le {gain lo hi α : ι → ℚ} {Y : (t : ℕ) → (Fin t → Bool) → ℚ → ℚ}
    (s : ℕ → ι) (hg : ∀ i, 1 ≤ gain i) (hα : ∀ i, 1 / gain i ≤ 1 - α i ∧ 1 - α i ≤ 2)
    (hY : ∀ t h₀ p, 0 ≤ p → p ≤ 1 → 0 ≤ Y t h₀ p ∧ Y t h₀ p ≤ 1)
    (hanch : Anchored (fun t _ => s t) lo hi α Y) {i : ι} (hv : lo i ≤ 1 ∧ 0 ≤ hi i) (T : ℕ) :
    let q : (t : ℕ) → (Fin t → Bool) → ι := fun t _ => s t
    ∑ h, law (fun t h₀ => Y t h₀ (average q gain t h₀)) T h * gap q gain lo hi i T h ≤
      gain i ^ 2 / (4 * (T.count (fun t => s t = i) + 2 * gain i - 1)) := by
  intro q
  have h := expected_gap_le (q := q) hg hα hY hanch hv T
  have hgi := hg i
  simp only [q, asked_schedule, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, law_sum_one,
    one_mul] at h
  set n : ℚ := ((T.count fun t => s t = i : ℕ) : ℚ)
  have hn : 0 ≤ n := Nat.cast_nonneg _
  set E := ∑ h, law (fun t h₀ => Y t h₀ (average q gain t h₀)) T h * gap q gain lo hi i T h
    with hE
  have hsum : ∑ h, law (fun t h₀ => Y t h₀ (average q gain t h₀)) T h *
      ((n + 2 * gain i - 1) ^ 2 * gap q gain lo hi i T h) = (n + 2 * gain i - 1) ^ 2 * E := by
    rw [hE, Finset.mul_sum]
    exact Finset.sum_congr rfl fun h _ => by ring
  rw [hsum] at h
  have hs : 0 < n + 2 * gain i - 1 := by linarith
  rw [le_div_iff₀ (by linarith)]
  have hkey : (n + 2 * gain i - 1) * ((n + 2 * gain i - 1) * E) ≤
      (n + 2 * gain i - 1) * (gain i ^ 2 / 4) := by
    nlinarith [mul_nonneg (sq_nonneg (gain i - 1)) (by linarith : (0 : ℚ) ≤ 2 * gain i - 1)]
  linarith [le_of_mul_le_mul_left hkey hs]

private theorem turns_count {k : ℕ} [NeZero k] (n : ℕ) (i : Fin k) :
    (n * k).count (fun t => Fin.ofNat k t = i) = n := by
  have h : (fun t => Fin.ofNat k t = i) = fun t => t ≡ i [MOD k] := by
    funext t
    rw [Fin.ext_iff, Nat.ModEq, Nat.mod_eq_of_lt i.2]
    rfl
  have hk := Nat.pos_of_neZero k
  simp only [h, Nat.count_modEq_card _ hk]
  simp [hk]

/-- **Taking Turns**: when `k` parts are asked about in turn, `n` times each, the running averages
have expected squared error at most `1 / (4 * (n + 1))`, for all chances `θ`. The bound is stated
for the sum over the parts, as in `no_split_learned_faster`. -/
theorem taking_turns_error_le {k : ℕ} [NeZero k] (n : ℕ) {θ : Fin k → ℚ}
    (hθ : ∀ i, 0 ≤ θ i ∧ θ i ≤ 1) :
    let q : (t : ℕ) → (Fin t → Bool) → Fin k := fun t _ => Fin.ofNat k t
    ∑ i, ∑ h, law (fun t h₀ => θ (q t h₀)) (n * k) h *
      (estimate q (fun _ => 1) (n * k) h i - θ i) ^ 2 ≤ k * (1 / (4 * (n + 1))) := by
  intro q
  have hpart : ∀ i, ∑ h, law (fun t h₀ => θ (q t h₀)) (n * k) h *
      (estimate q (fun _ => 1) (n * k) h i - θ i) ^ 2 ≤ 1 / (4 * (n + 1)) := fun i => by
    have h := schedule_error_le (gain := fun _ => 1) (lo := θ) (hi := θ) (α := fun _ => 0)
      (Y := fun t _ _ => θ (Fin.ofNat k t)) (fun t => Fin.ofNat k t) (fun _ => le_rfl)
      (fun _ => by norm_num) (fun t _ _ _ _ => hθ _)
      (fun t _ _ _ _ => ⟨θ (Fin.ofNat k t), ⟨le_rfl, le_rfl⟩, by ring⟩) (i := i)
      ⟨(hθ i).2, (hθ i).1⟩ (n * k)
    have hdist : ∀ x y : ℚ, distToInterval y y x ^ 2 = (x - y) ^ 2 := fun x y => by
      rw [distToInterval, ← sq_abs (x - y), abs_eq_max_neg, neg_sub, max_comm (x - y),
        max_eq_right (le_max_iff.mpr (by
          rcases le_total x y with h | h
          · exact .inl (sub_nonneg.mpr h)
          · exact .inr (sub_nonneg.mpr h)))]
    simp only [gap, hdist, turns_count] at h
    refine h.trans (le_of_eq ?_)
    ring_nf
  exact (Finset.sum_le_sum fun i _ => hpart i).trans (by simp)

end Schedule

/-! ## §5. The number of questions needed -/

/-- After `T` questions chosen by `q`, the estimates `f` have expected squared error at most `C`,
averaged over the parts, whatever the chances `θ`. -/
def Learns {ι : Type*} [Fintype ι] (q : (t : ℕ) → (Fin t → Bool) → ι) (T : ℕ)
    (f : (Fin T → Bool) → ι → ℚ) (C : ℚ) : Prop :=
  ∀ θ : ι → ℚ, (∀ i, 0 ≤ θ i ∧ θ i ≤ 1) →
    ∑ i, ∑ h, law (fun t h₀ => θ (q t h₀)) T h * (f h i - θ i) ^ 2 ≤ Fintype.card ι * C

/-- **The Cost of a Split**: to learn `k` parts to average expected squared error
`1 / (4 * (r + 2) ^ 2)`, more than `r ^ 2 * k` questions are needed and `(r + 2) ^ 2 * k` are
enough. Both numbers are `k` times those for a single part, and their ratio tends to `1` as `r`
grows. -/
theorem split_question_cost (k : ℕ) [NeZero k] {r : ℕ} (hr : 1 ≤ r) :
    (∀ (q : (t : ℕ) → (Fin t → Bool) → Fin k) (T : ℕ) (f : (Fin T → Bool) → Fin k → ℚ),
      Learns q T f (1 / (4 * ((r : ℚ) + 2) ^ 2)) → r ^ 2 * k < T) ∧
    ∃ (q : (t : ℕ) → (Fin t → Bool) → Fin k) (f : (Fin ((r + 2) ^ 2 * k) → Bool) → Fin k → ℚ),
      Learns q ((r + 2) ^ 2 * k) f (1 / (4 * ((r : ℚ) + 2) ^ 2)) := by
  refine ⟨fun q T f h => ?_, fun t _ => Fin.ofNat k t, _, fun θ hθ =>
    (taking_turns_error_le ((r + 2) ^ 2) hθ).trans ?_⟩
  · by_contra! hT
    exact lt_irrefl _ (split_error_gt q hr (by rwa [Fintype.card_fin]) f h)
  · rw [Fintype.card_fin]
    push_cast
    gcongr
    linarith

end Rati.Values.SplitCost
