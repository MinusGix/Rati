/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.Descent
import Mathlib.LinearAlgebra.Matrix.Dual

/-!
# Where New Features Come From

`WhereToLook` is given a list of features. A new feature, made from old ones, can turn a high step
into a low one. Can one invent such features before one knows what they are good for?

**Not out of nothing.** The number `R` says how much some questions are related, by adding up their
correlations. Unrelated questions have `R = 1`.

* **`one_look_tells_little`**: a look that can show `m` different things tells at most `R (m - 1)`
  bits about all questions together, however it was invented. This is sharp (`looks_sharp`).
* **`looks_find`**, **`no_list_for_everything`**: so for `n` unrelated questions one needs about `n`
  looks, whichever features one invents first. Lists that make all steps low have to be long, and
  `blocks_suffice` has nearly the best length.

**A feature can be good for many questions in two ways.** It can be a *summary*, and then the
questions are related. What the answer to one question tells about another one depends only on their
correlation (`answer_tells`). Or it can be a *building block*. Then it is worth about as much as
there are ways to combine it with others (`feature_opens`).

**Good features are answers to easier questions.** Let the outcomes be sums of coins. Then a look at
some features tells all about the sums that one can make of them, and nothing about other sums
(`look_at_sums`).

* **`answers_become_features`**, **`step_by_step`**: somebody who keeps every answer as a feature
  answers a question about `k` of `N` coins after `k` questions, with `k (N + k) ^ 2` looks.
* **`all_at_once`**: without the easier questions this takes about `N choose k` looks, and inventing
  features does not help. So it helps that somebody *asks* the easier questions. Which ones they ask
  says where to look.
* **`relatives_help`**: if two questions share a part, the answer to one of them is as good as the
  shared part itself, up to the features in which they differ.

`descent_arrives_two` says the same about descent: for two features at a time there is hardly any
wait.

## Background

That a look is worth little if there are many unrelated questions is the idea behind the
*statistical query dimension* of Blum, Furst, Jackson, Kearns, Mansour and Rudich. Cornacchia and
Mossel, and Abbe, Cornacchia and Lotfi prove that networks learn sums of coins faster with a
curriculum. They make the examples easier. Here the questions are easier.

## What is not covered

What a look tells is counted as if one had unlimited data. The bounds limit how many different
things one looks at, and not how long one thinks: a look at everything at once answers all
questions, and whoever knows that the answer is a sum can solve equations instead of searching. The
ladder in `step_by_step` is built by somebody who knows the last question. Nothing here says that
the world asks its questions in a good order.
-/

namespace Rati.Market

open Finset Filter Topology
open scoped BigOperators Matrix

/-! ## §1. What one look can be worth -/

/-- How much less surprising an answer is than a fair coin, in nats, if "yes" is more likely than
"no" by `a`. -/
noncomputable def tilt (a : ℝ) : ℝ :=
  (1 + a) / 2 * Real.log (1 + a) + (1 - a) / 2 * Real.log (1 - a)

private theorem tilt_hasSum {a : ℝ} (h : |a| < 1) :
    HasSum (fun k : ℕ => a ^ 2 * (a ^ 2) ^ k / ((2 * k + 1) * (2 * k + 2))) (tilt a) := by
  have h1 := (Real.hasSum_log_sub_log_of_abs_lt_one h).mul_left (a / 2)
  have h2 := (Real.hasSum_pow_div_log_of_abs_lt_one (x := a ^ 2)
    (by rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg a) h two_ne_zero)).mul_left (1 / 2)
  have h3 := h1.sub h2
  have h4 := abs_lt.mp h
  have h5 : Real.log (1 - a ^ 2) = Real.log (1 + a) + Real.log (1 - a) := by
    rw [← Real.log_mul (by linarith) (by linarith)]
    ring_nf
  convert h3 using 1
  · funext k
    have h6 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h7 : ((k : ℝ) + 1) ≠ 0 := by positivity
    rw [show a ^ (2 * k + 1) = a * (a ^ 2) ^ k by rw [pow_succ, pow_mul, mul_comm], pow_succ]
    field_simp
    ring
  · rw [h5, tilt]
    ring

/-- Knowing that "yes" is more likely than "no" by `a` is worth at most `a ^ 2` bits. This is sharp
for `a = 1`. -/
theorem tilt_le {a : ℝ} (h : |a| ≤ 1) : tilt a ≤ a ^ 2 * Real.log 2 := by
  rcases eq_or_ne a 0 with rfl | h0
  · simp [tilt]
  rcases h.lt_or_eq with h1 | h1
  swap
  · rcases abs_eq one_pos.le |>.mp h1 with rfl | rfl <;> norm_num [tilt]
  have key : ∀ b : ℝ, |a| < b → b < 1 → tilt a * b ^ 2 ≤ a ^ 2 * tilt b := fun b hb hb1 => by
    have hb0 := (abs_nonneg a).trans_lt hb
    have h2 := (tilt_hasSum h1).mul_right (b ^ 2)
    have h3 := (tilt_hasSum (a := b) (by rwa [abs_of_pos hb0])).mul_left (a ^ 2)
    refine hasSum_le (fun k => ?_) h2 h3
    have h4 : (a ^ 2) ^ k ≤ (b ^ 2) ^ k :=
      pow_le_pow_left₀ (sq_nonneg a) (sq_le_sq' (by linarith [(abs_lt.mp hb).1])
        (abs_lt.mp hb).2.le) k
    have h5 : (0 : ℝ) < (2 * k + 1) * (2 * k + 2) := by positivity
    rw [div_mul_eq_mul_div, mul_div_assoc', div_le_div_iff_of_pos_right h5]
    nlinarith [mul_le_mul_of_nonneg_left h4 (mul_nonneg (sq_nonneg a) (sq_nonneg b))]
  have hc : Continuous tilt := by
    have h2 := Real.continuous_mul_log
    have h3 : Continuous fun a : ℝ => (1 + a) * Real.log (1 + a) :=
      h2.comp (continuous_const.add continuous_id)
    have h4 : Continuous fun a : ℝ => (1 - a) * Real.log (1 - a) :=
      h2.comp (continuous_const.sub continuous_id)
    have h5 : tilt = fun a => ((1 + a) * Real.log (1 + a) + (1 - a) * Real.log (1 - a)) / 2 := by
      funext a
      rw [tilt]
      ring
    rw [h5]
    exact (h3.add h4).div_const 2
  have h2 : Tendsto (fun b : ℝ => tilt a * b ^ 2) (𝓝[<] 1) (𝓝 (tilt a * 1 ^ 2)) :=
    ((continuous_const.mul (continuous_pow 2)).tendsto 1).mono_left nhdsWithin_le_nhds
  have h3 : Tendsto (fun b : ℝ => a ^ 2 * tilt b) (𝓝[<] 1) (𝓝 (a ^ 2 * tilt 1)) :=
    ((continuous_const.mul hc).tendsto 1).mono_left nhdsWithin_le_nhds
  have h4 := le_of_tendsto_of_tendsto h2 h3 (by
    filter_upwards [Ioo_mem_nhdsLT h1] with b hb using key b hb.1 hb.2)
  have h5 : tilt 1 = Real.log 2 := by norm_num [tilt]
  rwa [one_pow, mul_one, h5] at h4

theorem tilt_neg (a : ℝ) : tilt (-a) = tilt a := by
  rw [tilt, tilt, sub_neg_eq_add, ← sub_eq_add_neg, add_comm]

/-- And it is worth at least `a ^ 2 / 2` nats. This is sharp for small `a`. -/
theorem le_tilt {a : ℝ} (h : |a| ≤ 1) : a ^ 2 / 2 ≤ tilt a := by
  rcases h.lt_or_eq with h1 | h1
  · have h2 := le_hasSum (tilt_hasSum h1) 0 fun k _ => by positivity
    simpa using h2
  · have h2 := Real.one_sub_inv_le_log_of_pos (two_pos : (0 : ℝ) < 2)
    rcases abs_eq one_pos.le |>.mp h1 with rfl | rfl <;> norm_num [tilt] at h2 ⊢ <;> linarith

private theorem sum_answers (g : ZMod 2 → ℝ) : ∑ y, g y = g 0 + g 1 := Fin.sum_univ_two g

private theorem sign_zero : sign 0 = 1 := rfl

private theorem sign_one : sign 1 = -1 := rfl

section Kin

variable {X C J : Type*} [Fintype X] [Fintype C] [DecidableEq C] [Fintype J]

/-- A question with the answers `0` and `1`. The situation is `x` with the chance `μ x`, and then
the answer `0` is more likely than the answer `1` by `s x`. -/
noncomputable def asks (μ s : X → ℝ) (x : X) (y : ZMod 2) : ℝ := μ x * ((1 + sign y * s x) / 2)

/-- What a look tells about the answer: how much less surprising it is than a fair coin. -/
noncomputable def tells (μ s : X → ℝ) (f : X → C) : ℝ := Real.log 2 - leftover (asks μ s) f

/-- Questions whose answers are fair coins before one looks. The number `R` says how much they are
related: for each of them, the correlations with all questions, itself included, add up to at most
`R`. So unrelated questions have `R = 1`, and `n` times the same question has `R = n`. -/
structure Questions (μ : X → ℝ) (s : J → X → ℝ) (R : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  sum_one : ∑ x, μ x = 1
  bounded : ∀ j x, |s j x| ≤ 1
  fair : ∀ j, ∑ x, μ x * s j x = 0
  related : ∀ i, ∑ j, |∑ x, μ x * (s i x * s j x)| ≤ R

variable {μ : X → ℝ}

omit [Fintype C] [Fintype J] in
private theorem abs_shown_le (h0 : ∀ x, 0 ≤ μ x) {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1) (f : X → C)
    (c : C) : |∑ x with f x = c, μ x * s x| ≤ ∑ x with f x = c, μ x :=
  (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
    rw [abs_mul, abs_of_nonneg (h0 x)]
    exact mul_le_of_le_one_right (h0 x) (hs x))

theorem asks_law (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1) :
    IsLaw (asks μ s) where
  nonneg x y := by
    have h2 := abs_le.mp (hs x)
    refine mul_nonneg (h0 x) (div_nonneg ?_ two_pos.le)
    rcases sign_cases y with h | h <;> rw [h] <;> linarith
  sum_one := by
    rw [← h1]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_answers, asks, asks, sign_zero, sign_one]
    ring

/-- What a look tells, exactly: each thing that it can show moves the answer away from a fair coin
by the quotient that stands here. -/
theorem tells_eq (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1)
    (f : X → C) : tells μ s f = ∑ c, (∑ x with f x = c, μ x) *
      tilt ((∑ x with f x = c, μ x * s x) / ∑ x with f x = c, μ x) := by
  have h2 : ∑ c, ∑ x with f x = c, μ x = 1 := by
    rw [← h1, sum_fiberwise]
  rw [tells, leftover_eq, sum_comm, sub_eq_iff_eq_add, ← sum_add_distrib]
  calc Real.log 2 = ∑ c, (∑ x with f x = c, μ x) * Real.log 2 := by rw [← sum_mul, h2, one_mul]
    _ = _ := sum_congr rfl fun c _ => ?_
  have hg := abs_shown_le h0 hs f c
  have hm : 0 ≤ ∑ x with f x = c, μ x := sum_nonneg fun x _ => h0 x
  set m := ∑ x with f x = c, μ x with hm_def
  set g := ∑ x with f x = c, μ x * s x with hg_def
  have h3 : ∀ y, shows (asks μ s) f c y = (m + sign y * g) / 2 := fun y => by
    simp only [shows, m, g]
    rw [mul_sum, ← sum_add_distrib, sum_div]
    refine sum_congr rfl fun x _ => ?_
    rw [asks]
    ring
  have h4 : ∑ z, shows (asks μ s) f c z = m := by
    rw [sum_answers, h3, h3, sign_zero, sign_one]
    ring
  rcases hm.eq_or_lt with h5 | h5
  · have h6 : g = 0 := abs_nonpos_iff.mp (hg.trans h5.symm.le)
    simp only [h3, ← h5, h6]
    simp
  have h6 : ∀ y, shows (asks μ s) f c y * Real.log (1 / expects (asks μ s) f c y) =
      m * ((1 + sign y * (g / m)) / 2 *
        (Real.log 2 - Real.log (1 + sign y * (g / m)))) := fun y => by
    have h7 : expects (asks μ s) f c y = (1 + sign y * (g / m)) / 2 := by
      rw [expects, h4, h3]
      field_simp
    have h8 : shows (asks μ s) f c y = m * ((1 + sign y * (g / m)) / 2) := by
      rw [h3]
      field_simp
    rw [h7, h8, mul_assoc]
    rcases eq_or_ne (1 + sign y * (g / m)) 0 with h9 | h9
    · simp [h9]
    · rw [one_div_div, Real.log_div two_ne_zero h9]
  rw [sum_answers, h6, h6, sign_zero, sign_one, tilt]
  ring_nf

/-- What a look tells is at most the square of how far it moves the answer from a fair coin. -/
theorem tells_le (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1)
    (f : X → C) : tells μ s f ≤
      (∑ c, (∑ x with f x = c, μ x * s x) ^ 2 / ∑ x with f x = c, μ x) * Real.log 2 := by
  rw [tells_eq h0 h1 hs, sum_mul]
  refine sum_le_sum fun c _ => ?_
  have hg := abs_shown_le h0 hs f c
  have hm : 0 ≤ ∑ x with f x = c, μ x := sum_nonneg fun x _ => h0 x
  set m := ∑ x with f x = c, μ x
  set g := ∑ x with f x = c, μ x * s x
  rcases hm.eq_or_lt with h5 | h5
  · simp [← h5]
  have ha : |g / m| ≤ 1 := by rwa [abs_div, abs_of_pos h5, div_le_one h5]
  calc m * tilt (g / m) ≤ m * ((g / m) ^ 2 * Real.log 2) :=
        mul_le_mul_of_nonneg_left (tilt_le ha) hm
    _ = _ := by field_simp

/-- **An Answer Is a Feature for the Relatives of Its Question**: what the answer `a` to one fair
question tells about another one depends on nothing but their correlation. By `le_tilt` and
`tilt_le`, this is between half its square in nats and its square in bits. -/
theorem answer_tells (h0 : ∀ x, 0 ≤ μ x) (h1 : ∑ x, μ x = 1) {s : X → ℝ} (hs : ∀ x, |s x| ≤ 1)
    (hf : ∑ x, μ x * s x = 0) {a : X → ZMod 2} (ha : ∑ x, μ x * sign (a x) = 0) :
    tells μ s a = tilt (∑ x, μ x * (sign (a x) * s x)) := by
  have h2 : ∀ (b : ZMod 2) (G : X → ℝ), ∑ x with a x = b, μ x * G x =
      (∑ x, μ x * G x + sign b * ∑ x, μ x * (sign (a x) * G x)) / 2 := fun b G => by
    rw [mul_sum, ← sum_add_distrib, sum_div, sum_filter]
    refine sum_congr rfl fun x _ => ?_
    have h3 : ∀ c b : ZMod 2, (if c = b then (1 : ℝ) else 0) = (1 + sign b * sign c) / 2 := by
      intro c b
      have h4 : c = 0 ∨ c = 1 := by revert c; decide
      have h5 : b = 0 ∨ b = 1 := by revert b; decide
      rcases h4 with rfl | rfl <;> rcases h5 with rfl | rfl <;> norm_num [sign]
    calc (if a x = b then μ x * G x else 0) = (if a x = b then 1 else 0) * (μ x * G x) := by
          split_ifs <;> simp
      _ = _ := by rw [h3]; ring
  have h3 : ∀ b, ∑ x with a x = b, μ x = 1 / 2 := fun b => by
    have h4 := h2 b fun _ => 1
    simp only [mul_one] at h4
    rw [h4, h1, ha, mul_zero, add_zero]
  rw [tells_eq h0 h1 hs, sum_answers, h3, h3, h2, h2, hf, sign_zero, sign_one]
  set ρ := ∑ x, μ x * (sign (a x) * s x)
  rw [show (0 + 1 * ρ) / 2 / (1 / 2) = ρ by ring, show (0 + -1 * ρ) / 2 / (1 / 2) = -ρ by ring,
    tilt_neg]
  ring

/-- Correlations with related questions add up to at most `R` times the variance. -/
theorem Questions.bessel {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R) (hR : 0 < R)
    (h : X → ℝ) : ∑ j, (∑ x, μ x * (h x * s j x)) ^ 2 ≤
      R * (∑ x, μ x * h x ^ 2 - (∑ x, μ x * h x) ^ 2) := by
  set m := ∑ x, μ x * h x
  set g := fun j => ∑ x, μ x * (h x * s j x)
  set u := fun x => ∑ j, g j * s j x
  have h1 : ∑ x, μ x * u x = 0 := by
    simp only [u, mul_sum]
    rw [sum_comm]
    refine sum_eq_zero fun j _ => ?_
    have := hs.fair j
    calc ∑ x, μ x * (g j * s j x) = g j * ∑ x, μ x * s j x := by
          rw [mul_sum]; exact sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [this, mul_zero]
  have h2 : ∑ x, μ x * (h x * u x) = ∑ j, g j ^ 2 := by
    simp only [u, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sq]
    conv_rhs => rw [show g j * g j = g j * ∑ x, μ x * (h x * s j x) from rfl, mul_sum]
    exact sum_congr rfl fun x _ => by ring
  have h3 : ∑ x, μ x * u x ^ 2 ≤ R * ∑ j, g j ^ 2 := by
    have h4 : ∑ x, μ x * u x ^ 2 = ∑ i, ∑ j, g i * g j * ∑ x, μ x * (s i x * s j x) := by
      have h5 : ∀ x, μ x * u x ^ 2 = ∑ i, ∑ j, g i * g j * (μ x * (s i x * s j x)) := fun x => by
        rw [sq, sum_mul_sum, mul_sum]
        refine sum_congr rfl fun i _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun j _ => by ring
      simp only [h5]
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      simp only [mul_sum]
    have h5 : ∀ i j, |∑ x, μ x * (s i x * s j x)| = |∑ x, μ x * (s j x * s i x)| := fun i j => by
      simp only [mul_comm (s i _)]
    calc ∑ x, μ x * u x ^ 2
        ≤ ∑ i, ∑ j, (g i ^ 2 + g j ^ 2) / 2 * |∑ x, μ x * (s i x * s j x)| := by
          rw [h4]
          refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
          refine (le_abs_self _).trans ?_
          rw [abs_mul]
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          rw [abs_mul]
          nlinarith [sq_nonneg (|g i| - |g j|), sq_abs (g i), sq_abs (g j)]
      _ = ∑ i, g i ^ 2 * ∑ j, |∑ x, μ x * (s i x * s j x)| := by
          have h6 : ∀ i j, (g i ^ 2 + g j ^ 2) / 2 * |∑ x, μ x * (s i x * s j x)| =
              g i ^ 2 / 2 * |∑ x, μ x * (s i x * s j x)| +
                g j ^ 2 / 2 * |∑ x, μ x * (s j x * s i x)| := fun i j => by
            rw [h5 j i]; ring
          simp only [h6, sum_add_distrib]
          rw [sum_comm (f := fun i j => g j ^ 2 / 2 * |∑ x, μ x * (s j x * s i x)|),
            ← sum_add_distrib]
          refine sum_congr rfl fun i _ => ?_
          rw [← mul_sum]
          ring
      _ ≤ ∑ i, g i ^ 2 * R :=
          sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hs.related i) (sq_nonneg _)
      _ = R * ∑ j, g j ^ 2 := by rw [← sum_mul, mul_comm]
  have h4 : 0 ≤ ∑ x, μ x * (h x - m - u x / R) ^ 2 :=
    sum_nonneg fun x _ => mul_nonneg (hs.nonneg x) (sq_nonneg _)
  have h5 : ∑ x, μ x * (h x - m - u x / R) ^ 2 = ∑ x, μ x * h x ^ 2 - m ^ 2 -
      2 / R * ∑ x, μ x * (h x * u x) + 2 * m / R * ∑ x, μ x * u x +
        1 / R ^ 2 * ∑ x, μ x * u x ^ 2 := by
    have h6 : ∀ x, μ x * (h x - m - u x / R) ^ 2 = μ x * h x ^ 2 - 2 * m * (μ x * h x) +
        m ^ 2 * μ x - 2 / R * (μ x * (h x * u x)) + 2 * m / R * (μ x * u x) +
          1 / R ^ 2 * (μ x * u x ^ 2) := fun x => by
      field_simp
      ring
    simp only [h6, sum_add_distrib, sum_sub_distrib, ← mul_sum]
    rw [hs.sum_one]
    change _ - 2 * m * m + _ - _ + _ + _ = _
    ring
  rw [h5, h1, h2] at h4
  have h6 : 1 / R ^ 2 * ∑ x, μ x * u x ^ 2 ≤ 1 / R * ∑ j, g j ^ 2 := by
    calc _ ≤ 1 / R ^ 2 * (R * ∑ j, g j ^ 2) := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = _ := by field_simp
  have h7 : 1 / R * ∑ j, g j ^ 2 ≤ ∑ x, μ x * h x ^ 2 - m ^ 2 := by
    have : 2 / R * ∑ j, g j ^ 2 = 1 / R * ∑ j, g j ^ 2 + 1 / R * ∑ j, g j ^ 2 := by ring
    linarith
  rwa [one_div, inv_mul_le_iff₀ hR] at h7

/-- **A Concept Is Worth What the Questions Have in Common**: a look that can show `m` different
things tells at most `R (m - 1)` bits in total about all questions together. Here it does not matter
how the look was invented. -/
theorem one_look_tells_little {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R) (hR : 0 < R)
    (f : X → C) : ∑ j, tells μ (s j) f ≤ R * (Fintype.card C - 1) * Real.log 2 := by
  have h1 : ∀ c, ∑ j, (∑ x with f x = c, μ x * s j x) ^ 2 / (∑ x with f x = c, μ x) ≤
      R * (1 - ∑ x with f x = c, μ x) := fun c => by
    set m := ∑ x with f x = c, μ x
    have hm : 0 ≤ m := sum_nonneg fun x _ => hs.nonneg x
    have h2 := hs.bessel hR fun x => if f x = c then 1 else 0
    have h3 : ∀ j, ∑ x, μ x * ((if f x = c then (1 : ℝ) else 0) * s j x) =
        ∑ x with f x = c, μ x * s j x := fun j => by
      rw [sum_filter]
      exact sum_congr rfl fun x _ => by split_ifs <;> simp
    have h4 : ∑ x, μ x * (if f x = c then (1 : ℝ) else 0) ^ 2 = m := by
      simp only [m, sum_filter]
      exact sum_congr rfl fun x _ => by split_ifs <;> simp
    have h5 : ∑ x, μ x * (if f x = c then (1 : ℝ) else 0) = m := by
      simp only [m, sum_filter]
      exact sum_congr rfl fun x _ => by split_ifs <;> simp
    simp only [h3] at h2
    rw [h4, h5] at h2
    rw [← sum_div]
    rcases hm.eq_or_lt with h6 | h6
    · rw [← h6]
      simpa using hR.le
    · rw [div_le_iff₀ h6]
      linarith
  have h2 : ∑ c, ∑ x with f x = c, μ x = 1 := by rw [← hs.sum_one, sum_fiberwise]
  calc ∑ j, tells μ (s j) f
      ≤ ∑ j, (∑ c, (∑ x with f x = c, μ x * s j x) ^ 2 / ∑ x with f x = c, μ x) * Real.log 2 :=
        sum_le_sum fun j _ => tells_le hs.nonneg hs.sum_one (hs.bounded j) f
    _ = (∑ c, ∑ j, (∑ x with f x = c, μ x * s j x) ^ 2 / ∑ x with f x = c, μ x) * Real.log 2 := by
        rw [← sum_mul, sum_comm]
    _ ≤ (∑ c, R * (1 - ∑ x with f x = c, μ x)) * Real.log 2 :=
        mul_le_mul_of_nonneg_right (sum_le_sum fun c _ => h1 c) (Real.log_nonneg one_le_two)
    _ = _ := by rw [← mul_sum, sum_sub_distrib, h2]; simp

omit [Fintype C] in
theorem tells_nonneg [Finite C] {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R) (j : J)
    (f : X → C) :
    0 ≤ tells μ (s j) f := by
  have h := leftover_le_log (asks_law hs.nonneg hs.sum_one (hs.bounded j)) f
  rw [ZMod.card] at h
  exact sub_nonneg.mpr (by exact_mod_cast h)

/-- A selection of the questions is not more related than all of them. -/
theorem Questions.comp {I : Type*} [Fintype I] {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R)
    {e : I → J} (he : Function.Injective e) : Questions μ (fun i => s (e i)) R where
  nonneg := hs.nonneg
  sum_one := hs.sum_one
  bounded i := hs.bounded (e i)
  fair i := hs.fair (e i)
  related i := by
    classical
    refine le_trans ?_ (hs.related (e i))
    rw [← sum_image (f := fun j => |∑ x, μ x * (s (e i) x * s j x)|) fun a _ b _ h => he h]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => abs_nonneg _

/-- **Inventing Blindly Does Not Help**: `T` looks that show `m` things each answer at most
`T R (m - 1) / g` questions to at least `g` bits. So among many questions that have nothing to do
with each other, hardly any is answered by few looks, whichever features one invents for them. -/
theorem looks_find {s : J → X → ℝ} {R : ℝ} (hs : Questions μ s R) (hR : 0 < R) {T : Type*}
    [Fintype T] (look : T → X → C) (g : ℝ) [DecidablePred fun j => ∃ t,
      g * Real.log 2 ≤ tells μ (s j) (look t)] :
    ((univ.filter fun j => ∃ t, g * Real.log 2 ≤ tells μ (s j) (look t)).card : ℝ) * g ≤
      Fintype.card T * (R * (Fintype.card C - 1)) := by
  have h2 := Real.log_pos one_lt_two
  refine le_of_mul_le_mul_right ?_ h2
  have h3 : ∀ j, 0 ≤ ∑ t, tells μ (s j) (look t) := fun j =>
    sum_nonneg fun t _ => tells_nonneg hs j (look t)
  calc ((univ.filter fun j => ∃ t, g * Real.log 2 ≤ tells μ (s j) (look t)).card : ℝ) * g *
        Real.log 2
      = ∑ _j ∈ univ.filter fun j => ∃ t, g * Real.log 2 ≤ tells μ (s j) (look t),
          g * Real.log 2 := by rw [sum_const, nsmul_eq_mul, mul_assoc]
    _ ≤ ∑ j ∈ univ.filter fun j => ∃ t, g * Real.log 2 ≤ tells μ (s j) (look t),
          ∑ t, tells μ (s j) (look t) := sum_le_sum fun j hj => by
        obtain ⟨t, ht⟩ := (mem_filter.mp hj).2
        exact ht.trans (single_le_sum (fun t _ => tells_nonneg hs j (look t)) (mem_univ t))
    _ ≤ ∑ j, ∑ t, tells μ (s j) (look t) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun j _ _ => h3 j
    _ = ∑ t, ∑ j, tells μ (s j) (look t) := sum_comm
    _ ≤ ∑ _t : T, R * (Fintype.card C - 1) * Real.log 2 :=
        sum_le_sum fun t _ => one_look_tells_little hs hR (look t)
    _ = _ := by simp; ring

end Kin

/-! ## §2. What a list of features can be worth -/

section Library

variable {X G A J : Type*} [Fintype X] [Fintype G] [DecidableEq G] [Fintype A] [DecidableEq A]
  [Fintype J] {μ : X → ℝ} {s : J → X → ℝ} {R g : ℝ}

/-- A look at the features in `S` shows at most `a ^ |S|` different things. -/
theorem glance_tells_little (hs : Questions μ s R) (hR : 0 < R) (φ : G → X → A) (S : Finset G) :
    ∑ j, tells μ (s j) (fun x => glance S fun i => φ i x) ≤
      R * ((Fintype.card A : ℝ) ^ S.card - 1) * Real.log 2 := by
  have h1 := one_look_tells_little hs hR fun x (i : S) => φ i x
  have h2 : (Fintype.card (S → A) : ℝ) = (Fintype.card A : ℝ) ^ S.card := by simp
  rw [h2] at h1
  refine le_trans (sum_le_sum fun j _ => ?_) h1
  have h3 := leftover_mono (asks_law hs.nonneg hs.sum_one (hs.bounded j))
    (fun x (i : S) => φ i x) fun (c : S → A) i => if h : i ∈ S then some (c ⟨i, h⟩) else none
  refine sub_le_sub_left (h3.trans (le_of_eq ?_)) _
  congr 1

theorem answered_by [Nonempty A] (hs : Questions μ s R) (hR : 0 < R) (φ : G → X → A) {l : ℕ}
    (𝒮 : Finset (Finset G)) (hl : ∀ S ∈ 𝒮, S.card ≤ l)
    (h : ∀ j, ∃ S ∈ 𝒮, g * Real.log 2 ≤ tells μ (s j) (fun x => glance S fun i => φ i x)) :
    Fintype.card J * g ≤ 𝒮.card * (R * ((Fintype.card A : ℝ) ^ l - 1)) := by
  have h2 := Real.log_pos one_lt_two
  have h3 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine le_of_mul_le_mul_right ?_ h2
  calc Fintype.card J * g * Real.log 2 = ∑ _j : J, g * Real.log 2 := by simp; ring
    _ ≤ ∑ j, ∑ S ∈ 𝒮, tells μ (s j) (fun x => glance S fun i => φ i x) :=
        sum_le_sum fun j _ => by
          obtain ⟨S, hS, ht⟩ := h j
          exact ht.trans (single_le_sum
            (f := fun S => tells μ (s j) (fun x => glance S fun i => φ i x))
            (fun S _ => tells_nonneg hs j _) hS)
    _ = ∑ S ∈ 𝒮, ∑ j, tells μ (s j) (fun x => glance S fun i => φ i x) := sum_comm
    _ ≤ ∑ S ∈ 𝒮, R * ((Fintype.card A : ℝ) ^ l - 1) * Real.log 2 := sum_le_sum fun S hS =>
        (glance_tells_little hs hR φ S).trans (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (sub_le_sub_right (pow_le_pow_right₀ h3 (hl S hS)) 1) hR.le)
          h2.le)
    _ = _ := by rw [sum_const, nsmul_eq_mul]; ring

/-- **No List Is Good for Everything**: if each of `n` questions is answered to at least `g` bits by
a look at `l` of `M` features with `a` values each, then `n g ≤ (M + 1) ^ l R (a ^ l - 1)`. This
holds for all features that one could invent. -/
theorem no_list_for_everything [Nonempty A] (hs : Questions μ s R) (hR : 0 < R) (φ : G → X → A)
    {l : ℕ} (h : ∀ j, ∃ S : Finset G, S.card ≤ l ∧
      g * Real.log 2 ≤ tells μ (s j) (fun x => glance S fun i => φ i x)) :
    Fintype.card J * g ≤ (Fintype.card G + 1) ^ l * (R * ((Fintype.card A : ℝ) ^ l - 1)) := by
  have h3 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (answered_by hs hR φ (univ.filter fun S : Finset G => S.card ≤ l)
    (fun S hS => (mem_filter.mp hS).2) fun j => ?_).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_looks_le l)
      (mul_nonneg hR.le (sub_nonneg.mpr (one_le_pow₀ h3))))
  obtain ⟨S, hS, h4⟩ := h j
  exact ⟨S, mem_filter.mpr ⟨mem_univ S, hS⟩, h4⟩

/-- **A Concept Is Worth What It Can Be Combined With**: if each of `n` questions is answered by a
look at one feature `i` together with up to `l` others, then `n` is at most about the number of
these combinations. Alone, with `l = 0`, a feature with two values answers at most `R` questions
completely. -/
theorem feature_opens [Nonempty A] (hs : Questions μ s R) (hR : 0 < R) (φ : G → X → A) (i : G)
    {l : ℕ} (h : ∀ j, ∃ S : Finset G, S.card ≤ l ∧
      g * Real.log 2 ≤ tells μ (s j) (fun x => glance (insert i S) fun i => φ i x)) :
    Fintype.card J * g ≤ (Fintype.card G + 1) ^ l * (R * ((Fintype.card A : ℝ) ^ (l + 1) - 1)) := by
  have h3 : (1 : ℝ) ≤ Fintype.card A := by exact_mod_cast Fintype.card_pos
  refine (answered_by hs hR φ ((univ.filter fun S : Finset G => S.card ≤ l).image (insert i))
    (fun S hS => ?_) fun j => ?_).trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast card_image_le.trans (card_looks_le l))
      (mul_nonneg hR.le (sub_nonneg.mpr (one_le_pow₀ h3))))
  · obtain ⟨S', hS', rfl⟩ := mem_image.mp hS
    exact (card_insert_le _ _).trans (Nat.add_le_add_right (mem_filter.mp hS').2 1)
  · obtain ⟨S, hS, h4⟩ := h j
    exact ⟨insert i S, mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ S, hS⟩), h4⟩

end Library

/-! ## §3. Sums of coins -/

section Sums

variable {F G : Type*} [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G]

/-- All situations are equally likely: each feature is a fair coin. -/
noncomputable def coins (F : Type*) [Fintype F] [DecidableEq F] (_ : F → ZMod 2) : ℝ :=
  1 / Fintype.card (F → ZMod 2)

/-- The question whether the sum of the coins chosen by `v` is odd. -/
noncomputable def odd (v x : F → ZMod 2) : ℝ := sign (v ⬝ᵥ x)

theorem coins_nonneg (x : F → ZMod 2) : 0 ≤ coins F x := by unfold coins; positivity

theorem coins_sum : ∑ x, coins F x = 1 := by simp [coins]

omit [DecidableEq F] in
theorem odd_bounded (v x : F → ZMod 2) : |odd v x| ≤ 1 := by
  rcases sign_cases (v ⬝ᵥ x) with h | h <;> simp [odd, h]

/-- This is the truth that `WhereToLook` calls hidden together. -/
theorem asks_odd (K : Finset F) :
    asks (coins F) (odd fun i => if i ∈ K then 1 else 0) = together K := by
  funext x y
  have h1 : (fun i => if i ∈ K then (1 : ZMod 2) else 0) ⬝ᵥ x = ∑ i ∈ K, x i := by
    simp [dotProduct]
  have h2 : ∀ a b : ZMod 2, (1 + sign b * sign a) / 2 = if a = b then 1 else 0 := by
    intro a b
    have : a = 0 ∨ a = 1 := by revert a; decide
    have : b = 0 ∨ b = 1 := by revert b; decide
    rcases ‹a = 0 ∨ a = 1› with rfl | rfl <;> rcases ‹b = 0 ∨ b = 1› with rfl | rfl <;>
      norm_num [sign]
  rw [asks, odd, h1, h2, together, coins]
  split_ifs <;> simp

/-- If a look does not change when `z` is added to the situation, but the answer does, then the look
tells nothing about the answer. -/
theorem look_misses {C : Type*} [DecidableEq C] {v z : F → ZMod 2} (hz : v ⬝ᵥ z = 1)
    {f : (F → ZMod 2) → C} (hf : ∀ x, f (x + z) = f x) (c : C) :
    ∑ x with f x = c, coins F x * odd v x = 0 := by
  have h1 : ∑ x with f x = c, coins F x * odd v x = -∑ x with f x = c, coins F x * odd v x := by
    conv_lhs => rw [sum_filter, ← Equiv.sum_comp (Equiv.addRight z)]
    rw [sum_filter, ← sum_neg_distrib]
    refine sum_congr rfl fun x _ => ?_
    simp only [Equiv.coe_addRight, hf, odd, dotProduct_add, hz, sign_flip, coins]
    split_ifs <;> ring
  linarith

theorem odd_fair {v : F → ZMod 2} (hv : v ≠ 0) : ∑ x, coins F x * odd v x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  have h1 : v i = 1 := by
    have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact this _ hi
  have h2 := look_misses (v := v) (z := Pi.single i 1) (f := fun _ => ()) (by simp [h1])
    (fun _ => rfl) ()
  simpa using h2

/-- All these questions are fair, and no two of them have anything to do with each other. -/
theorem odd_questions :
    Questions (coins F) (fun v : {v : F → ZMod 2 // v ≠ 0} => odd v.1) 1 where
  nonneg := coins_nonneg
  sum_one := coins_sum
  bounded v := odd_bounded v.1
  fair v := odd_fair v.2
  related v := by
    have h1 : ∀ w x, odd v.1 x * odd w x = odd (v.1 + w) x := fun w x => by
      rw [odd, odd, odd, add_dotProduct, sign_add]
    simp only [h1]
    rw [sum_eq_single v]
    · have h2 : v.1 + v.1 = 0 := by
        funext i
        exact CharTwo.add_self_eq_zero _
      simp [h2, odd, sign_zero, coins_sum]
    · intro w _ hw
      rw [odd_fair, abs_zero]
      intro h2
      refine hw (Subtype.ext ?_)
      have h3 : w.1 = -v.1 := (neg_eq_of_add_eq_zero_right h2).symm
      rw [h3]
      funext i
      exact CharTwo.neg_eq _
    · simp

/-- If a look shows the answer, then it tells all. -/
theorem leftover_known {X C : Type*} [Fintype X] [Finite C] [DecidableEq C]
    {r : X → ZMod 2 → ℝ} (hr : IsLaw r) (f : X → C) (a : C → ZMod 2)
    (h : ∀ x y, 0 < r x y → a (f x) = y) : leftover r f = 0 := by
  refine le_antisymm ((leftover_le hr f (q := fun c y => if a c = y then 1 else 0)
    (fun c y => by split_ifs <;> simp) (fun c => by simp) fun x y hxy => ?_).trans
      (le_of_eq ?_)) (leftover_nonneg hr f)
  · simp [h x y hxy]
  · refine sum_eq_zero fun x _ => sum_eq_zero fun y _ => ?_
    rcases (hr.nonneg x y).eq_or_lt with h1 | h1
    · rw [← h1, zero_mul]
    · simp [h x y h1]

open Classical in
/-- **A Look at Sums**: let each feature be a sum of coins. Then a look at some of them tells all
about the sums that one can make of them, and nothing about all other sums. -/
theorem look_at_sums (L : G → F → ZMod 2) (S : Finset G) (v : F → ZMod 2) :
    tells (coins F) (odd v) (fun x => glance S fun i => L i ⬝ᵥ x) =
      if v ∈ Submodule.span (ZMod 2) (L '' S) then Real.log 2 else 0 := by
  have hl := asks_law coins_nonneg coins_sum (odd_bounded v)
  split_ifs with h
  · obtain ⟨a, ha⟩ := (Submodule.mem_span_image_finset_iff_exists_fun (ZMod 2)).mp h
    rw [tells, leftover_known hl _ (fun c : G → Option (ZMod 2) => ∑ i : S, a i * (c i).getD 0),
      sub_zero]
    intro x y hxy
    have h1 : ∑ i : S, a i * (glance S (fun i => L i ⬝ᵥ x) i).getD 0 = v ⬝ᵥ x := by
      rw [← ha, sum_dotProduct]
      refine sum_congr rfl fun i _ => ?_
      simp [glance]
    rw [h1]
    by_contra h2
    refine hxy.ne' ?_
    have h3 : ∀ a b : ZMod 2, a ≠ b → 1 + sign b * sign a = 0 := by
      intro a b hab
      have h4 : a = b + 1 := by revert a b; decide
      rw [h4, sign_flip]
      rcases sign_cases b with h5 | h5 <;> rw [h5] <;> norm_num
    rw [asks, odd, h3 _ _ h2, zero_div, mul_zero]
  · obtain ⟨f, hf, hS⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨z, rfl⟩ := (dotProductEquiv (ZMod 2) F).surjective f
    have h1 : v ⬝ᵥ z = 1 := by
      have : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      refine this _ ?_
      rw [dotProduct_comm]
      exact hf
    have h2 : ∀ x, glance S (fun i => L i ⬝ᵥ (x + z)) = glance S fun i => L i ⬝ᵥ x := fun x => by
      funext i
      by_cases hi : i ∈ S
      · have h3 : L i ⬝ᵥ z = 0 := by
          rw [dotProduct_comm]
          exact hS (Submodule.subset_span (Set.mem_image_of_mem L hi))
        simp [glance, hi, dotProduct_add, h3]
      · simp [glance, hi]
    refine le_antisymm ((tells_le coins_nonneg coins_sum (odd_bounded v) _).trans ?_) ?_
    · simp only [look_misses (f := fun x => glance S fun i => L i ⬝ᵥ x) h1 h2]
      simp
    · have h3 := leftover_le_log hl fun x => glance S fun i => L i ⬝ᵥ x
      rw [ZMod.card] at h3
      exact sub_nonneg.mpr (by exact_mod_cast h3)

/-- One can answer the question `v` by a look at up to `l` of the features `L`. -/
def Within (l : ℕ) (L : G → F → ZMod 2) (v : F → ZMod 2) : Prop :=
  ∃ S : Finset G, S.card ≤ l ∧ v ∈ Submodule.span (ZMod 2) (L '' S)

/-- It is all or nothing: a look that tells anything about such a question answers it. -/
theorem within_iff {l : ℕ} {L : G → F → ZMod 2} {v : F → ZMod 2} {g : ℝ} (h0 : 0 < g)
    (h1 : g ≤ 1) : Within l L v ↔ ∃ S : Finset G, S.card ≤ l ∧
      g * Real.log 2 ≤ tells (coins F) (odd v) fun x => glance S fun i => L i ⬝ᵥ x := by
  have h2 := Real.log_pos one_lt_two
  refine exists_congr fun S => and_congr_right fun _ => ?_
  rw [look_at_sums]
  split_ifs with h
  · simp only [h, true_iff]
    exact mul_le_of_le_one_left h2.le h1
  · simp only [h, false_iff, not_le]
    positivity

/-- **The Bound Is Sharp**: a look at `l` independent sums answers exactly `2 ^ l - 1` questions,
each completely. So the look tells as many bits as `one_look_tells_little` allows. -/
theorem looks_sharp {L : G → F → ZMod 2} (hL : LinearIndependent (ZMod 2) L) (S : Finset G) :
    ∑ v : {v : F → ZMod 2 // v ≠ 0},
      tells (coins F) (odd v.1) (fun x => glance S fun i => L i ⬝ᵥ x) =
        (2 ^ S.card - 1) * Real.log 2 := by
  classical
  simp only [look_at_sums]
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  congr 1
  set W := Submodule.span (ZMod 2) (L '' (S : Set G))
  have h1 : Fintype.card W = 2 ^ S.card := by
    have h2 : Module.finrank (ZMod 2) W = S.card := by
      have h3 := finrank_span_eq_card (hL.comp (Subtype.val : S → G) Subtype.val_injective)
      have h4 : Set.range (L ∘ (Subtype.val : S → G)) = L '' (S : Set G) := by
        rw [Set.range_comp]
        simp
      rw [h4] at h3
      simpa using h3
    rw [Module.card_eq_pow_finrank (K := ZMod 2), h2, ZMod.card]
  have h5 : (univ.filter fun v : {v : F → ZMod 2 // v ≠ 0} => v.1 ∈ W).card =
      ((univ.filter fun v : F → ZMod 2 => v ∈ W).erase 0).card := by
    refine card_bij (fun v _ => v.1) (fun v hv => ?_) (fun v _ w _ h => Subtype.ext h)
      fun v hv => ?_
    · simpa [v.2] using hv
    · have hv := mem_erase.mp hv
      exact ⟨⟨v, hv.1⟩, by simpa using (mem_filter.mp hv.2).2, rfl⟩
  have h6 : (univ.filter fun v : F → ZMod 2 => v ∈ W).card = 2 ^ S.card := by
    rw [← h1, Fintype.card_subtype]
  rw [h5, card_erase_of_mem (by simp), h6, Nat.cast_sub Nat.one_le_two_pow]
  simp

/-! ### A list that is good for all sums -/

/-- The coins are divided into blocks. There is a feature for each sum of coins within one block. -/
def blockSums (B P : Type*) [DecidableEq B] (i : B × (P → ZMod 2)) (q : B × P) : ZMod 2 :=
  if q.1 = i.1 then i.2 q.2 else 0

/-- **The Bound on Lists Is Nearly Sharp**: with `l` blocks of `p` coins, these `l 2 ^ p` features
answer all questions about sums by looks at `l` of them. By `all_sums_need` one needs at least about
`2 ^ p / 2` features for this, however one invents them. -/
theorem blocks_suffice {B P : Type*} [Fintype B] [DecidableEq B] (v : B × P → ZMod 2) :
    Within (Fintype.card B) (blockSums B P) v := by
  classical
  refine ⟨univ.image fun b => (b, fun p => v (b, p)), card_image_le, ?_⟩
  have h1 : v = ∑ b : B, blockSums B P (b, fun p => v (b, p)) := by
    funext q
    simp [blockSums]
  have h2 : ∑ b : B, blockSums B P (b, fun p => v (b, p)) ∈ Submodule.span (ZMod 2)
      (blockSums B P '' (univ.image fun b => (b, fun p => v (b, p)) : Finset _)) :=
    Submodule.sum_mem _ fun b _ => Submodule.subset_span (Set.mem_image_of_mem _ (by simp))
  rwa [← h1] at h2

/-- If looks at `l` features with two values answer all questions about sums of `n` coins, then
there are at least about `2 ^ (n / l) / 2` features. Here the features need not be sums. -/
theorem all_sums_need {φ : G → (F → ZMod 2) → ZMod 2} {l : ℕ} (h : ∀ v : F → ZMod 2, v ≠ 0 →
    ∃ S : Finset G, S.card ≤ l ∧
      Real.log 2 ≤ tells (coins F) (odd v) (fun x => glance S fun i => φ i x)) :
    (2 : ℝ) ^ Fintype.card F - 1 ≤ (Fintype.card G + 1) ^ l * (2 ^ l - 1) := by
  have h1 := no_list_for_everything (g := 1) odd_questions one_pos φ (l := l) fun v => by
    obtain ⟨S, hS, h2⟩ := h v.1 v.2
    exact ⟨S, hS, by rwa [one_mul]⟩
  have h2 : (Fintype.card {v : F → ZMod 2 // v ≠ 0} : ℝ) = 2 ^ Fintype.card F - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fun, ZMod.card,
      Nat.cast_sub Nat.one_le_two_pow]
    simp
  rw [h2] at h1
  simpa using h1

/-! ## §4. Answers become features -/

/-- What one can look at after the first `n` questions have been answered: the coins themselves, and
all answers so far. -/
def learned (v : ℕ → F → ZMod 2) (n : ℕ) : F ⊕ Fin n → F → ZMod 2 :=
  Sum.elim (fun i => Pi.single i 1) fun j => v j

/-- **Answers Become Features**: if each question can be answered by a look at up to `l` coins and
earlier answers, then a search that tries all such looks answers all `n` questions, with at most
`n (N + n) ^ l` looks. -/
theorem answers_become_features {v : ℕ → F → ZMod 2} {l n : ℕ}
    (h : ∀ i < n, Within l (learned v i) (v i)) :
    ∃ 𝒮 : (i : ℕ) → Finset (Finset (F ⊕ Fin i)),
      (∀ i < n, ∃ S ∈ 𝒮 i,
        tells (coins F) (odd (v i)) (fun x => glance S fun j => learned v i j ⬝ᵥ x) = Real.log 2) ∧
      ∑ i ∈ range n, (𝒮 i).card ≤ n * (Fintype.card F + n) ^ l := by
  classical
  refine ⟨fun i => univ.filter fun S => S.card ≤ l, fun i hi => ?_, ?_⟩
  · obtain ⟨S, hS, h1⟩ := h i hi
    exact ⟨S, mem_filter.mpr ⟨mem_univ S, hS⟩, by rw [look_at_sums]; exact ite_eq_left h1⟩
  · refine (sum_le_card_nsmul _ _ ((Fintype.card F + n) ^ l) fun i hi => ?_).trans (by simp)
    refine (card_looks_le l).trans (Nat.pow_le_pow_left ?_ l)
    have := mem_range.mp hi
    simp only [Fintype.card_sum, Fintype.card_fin]
    lia

/-- The sum of the coins `u 0, …, u n`. -/
def firstCoins (u : ℕ → F) (n : ℕ) : F → ZMod 2 := ∑ j ∈ range (n + 1), Pi.single (u j) 1

omit [Fintype F] in
/-- Each question asks for one coin more than the last one. Then two features are enough each
time: the last answer, and the new coin. -/
theorem one_coin_more (u : ℕ → F) (n : ℕ) :
    Within 2 (learned (firstCoins u) n) (firstCoins u n) := by
  cases n with
  | zero =>
    refine ⟨{Sum.inl (u 0)}, by simp, Submodule.subset_span ?_⟩
    simp [learned, firstCoins]
  | succ n =>
    refine ⟨{Sum.inr (Fin.last n), Sum.inl (u (n + 1))}, card_le_two, ?_⟩
    rw [firstCoins, sum_range_succ]
    refine Submodule.add_mem _ (Submodule.subset_span ?_) (Submodule.subset_span ?_)
    · exact ⟨Sum.inr (Fin.last n), by simp, by simp [learned, firstCoins]⟩
    · exact ⟨Sum.inl (u (n + 1)), by simp, by simp [learned]⟩

/-- **Step by Step**: for every question about `k` of `N` coins there are `k` questions, the last of
which is this one, such that a search which keeps its answers finds all of them with at most
`k (N + k) ^ 2` looks at two features. -/
theorem step_by_step {K : Finset F} (hK : K.Nonempty) : ∃ v : ℕ → F → ZMod 2,
    v (K.card - 1) = (fun i => if i ∈ K then 1 else 0) ∧
    ∃ 𝒮 : (i : ℕ) → Finset (Finset (F ⊕ Fin i)),
      (∀ i < K.card, ∃ S ∈ 𝒮 i,
        tells (coins F) (odd (v i)) (fun x => glance S fun j => learned v i j ⬝ᵥ x) = Real.log 2) ∧
      ∑ i ∈ range K.card, (𝒮 i).card ≤ K.card * (Fintype.card F + K.card) ^ 2 := by
  obtain ⟨a, ha⟩ := hK
  let u : ℕ → F := fun j => if h : j < K.card then (K.equivFin.symm ⟨j, h⟩).1 else a
  refine ⟨firstCoins u, ?_, answers_become_features fun i _ => one_coin_more u i⟩
  have h1 : K.card - 1 + 1 = K.card := Nat.succ_pred_eq_of_pos (card_pos.mpr ⟨a, ha⟩)
  have h2 : ∑ j ∈ range K.card, (Pi.single (u j) 1 : F → ZMod 2) = ∑ i ∈ K, Pi.single i 1 := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => (Pi.single (u j) 1 : F → ZMod 2)),
      ← K.sum_coe_sort, ← K.equivFin.symm.sum_comp]
    exact sum_congr rfl fun j _ => by simp [u]
  rw [firstCoins, h1, h2]
  funext i
  simp [Pi.single_apply]

open Classical in
/-- **All at Once**: there are `N choose k` questions about `k` of `N` coins. Without the easier
questions, `T` looks that show `m` different things answer at most `T (m - 1)` of them. It does not
help to invent features. -/
theorem all_at_once {C T : Type*} [Fintype C] [DecidableEq C] [Fintype T] {k : ℕ} (hk : 0 < k)
    (look : T → (F → ZMod 2) → C) (g : ℝ) :
    ((univ.filter fun K : {K : Finset F // K.card = k} => ∃ t,
      g * Real.log 2 ≤ Real.log 2 - leftover (together K.1) (look t)).card : ℝ) * g ≤
        Fintype.card T * (Fintype.card C - 1) := by
  let e : {K : Finset F // K.card = k} → {v : F → ZMod 2 // v ≠ 0} := fun K =>
    ⟨fun i => if i ∈ K.1 then 1 else 0, fun h0 => by
      obtain ⟨i, hi⟩ := card_pos.mp (hk.trans_eq K.2.symm)
      simpa [hi] using congrFun h0 i⟩
  have he : Function.Injective e := fun K K' hKK => by
    refine Subtype.ext (Finset.ext fun i => ?_)
    have h1 := congrFun (congrArg Subtype.val hKK) i
    by_cases h2 : i ∈ K.1 <;> by_cases h3 : i ∈ K'.1 <;> simp_all [e]
  have h1 := looks_find ((odd_questions (F := F)).comp he) one_pos look g
  simpa only [tells, e, asks_odd, one_mul] using h1

omit [Fintype F] [DecidableEq F] [Fintype G] [DecidableEq G] in
/-- **One Answer Helps All Relatives**: let two questions share the part `c`, and differ by a few
features on each side. Once one of them has been answered, the other one needs only the features in
which they differ. Nobody has to find the common part itself. -/
theorem relatives_help {L : G → F → ZMod 2} {A B : Finset G} {c a b : F → ZMod 2} {i : G}
    (hi : L i = c + a) (ha : a ∈ Submodule.span (ZMod 2) (L '' A))
    (hb : b ∈ Submodule.span (ZMod 2) (L '' B)) : Within (A.card + B.card + 1) L (c + b) := by
  classical
  refine ⟨insert i (A ∪ B), (card_insert_le _ _).trans (Nat.add_le_add_right (card_union_le A B) 1),
    ?_⟩
  rw [show c + b = L i - a + b by rw [hi]; abel]
  have h1 : ∀ D : Finset G, D ⊆ insert i (A ∪ B) → Submodule.span (ZMod 2) (L '' D) ≤
      Submodule.span (ZMod 2) (L '' (insert i (A ∪ B) : Finset G)) := fun D hD =>
    Submodule.span_mono (Set.image_mono (by exact_mod_cast hD))
  refine Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.subset_span
    (Set.mem_image_of_mem L (by simp))) (h1 A ?_ ha)) (h1 B ?_ hb)
  · exact subset_union_left.trans (subset_insert _ _)
  · exact subset_union_right.trans (subset_insert _ _)

end Sums

end Rati.Market
