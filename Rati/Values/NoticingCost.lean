/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.BayesianTeam
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The Price of an Unknown Date

During a calm a yes has chance `p`. At an unknown round `s` the chance changes to `u`. What does it
cost to notice? Costs are expected squared errors, added up over the rounds. `CalmThenChange` shows
that no method avoids a cost that grows with the logarithm of `s`. This file finds the factor.

**The price**: `datePrice p u = (u - p) ^ 2 / info u p`. Until the change is known, an answer costs
`(u - p) ^ 2`, and it brings the information `info u p`, the relative entropy of the two chances.
About `log s` of information is needed, since a change could have come at any of `s` rounds.

* **`quick_or_quiet`**: for any method and any window of `D` rounds, the errors after a change at
  the start of the window, plus `K` times the errors without a change, are at least
  `datePrice p u * (log K - 2)`. Here `K` can be up to `exp (D * (u - p) ^ 2)`.
* **`noticing_costs_sharp`**: so a method with few errors during a long calm pays at least the price
  times the logarithm of the calm, up to smaller terms, for a change at some moment in it.
* **`notices_change`**: the method `alert` pays at most this price, up to smaller terms, for every
  `s`, and its errors during a calm stay bounded.
* **`isLeast_datePrice`**: so `datePrice p u` is the exact price.

**In numbers**: the price is at most `1 / 2`. It is close to that for small changes from `1 / 2`
(`half_near_datePrice`), which is `log 2 / 2`, about `0.35`, for each doubling of the calm. When
fair coin flips are followed by certainty the price is `1 / 4` for each doubling
(`certainty_costs`).

* **`isLeast_half`**: `1 / 2` is the exact price for a single method that has to notice every change
  between rational chances and is told neither of them.

## What is not covered

* The terms below the logarithm differ: the upper bounds have an additional doubly logarithmic term,
  and in the lower bounds the calm is longer than the number `n` of pieces by the factor `D`.
* `alert` is told `p` and `u`. Whether one method can pay only `datePrice p u` for all `p` and `u`
  is open here.
* The chances do not depend on the forecasts, and they stay constant after the change. For drifting
  values see `ChangingSpeeds`, whose factor is larger.
-/

namespace Rati.Values.NoticingCost

open scoped BigOperators
open Rati.LogicalInduction.BanditDefensiveLI Rati.Values.RareQuestions

/-! ## §1. The price -/

section Price

/-- What one natural unit of information costs a method that has to notice a change of the chance
of a yes from `p` to `u`: until it knows, each answer costs `(u - p) ^ 2` and brings
`info u p`. -/
noncomputable def datePrice (p u : ℝ) : ℝ := (u - p) ^ 2 / info u p

theorem info_pos {p u : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p) :
    0 < info u p := by
  have h := two_sq_le_info hu ⟨hp.1.le, hp.2.le⟩ (fun h => absurd h hp.1.ne')
    fun h => absurd h hp.2.ne
  have : 0 < (u - p) ^ 2 := by
    have := sub_ne_zero.mpr hne
    positivity
  linarith

theorem datePrice_pos {p u : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p) :
    0 < datePrice p u := by
  have := sub_ne_zero.mpr hne
  exact div_pos (by positivity) (info_pos hp hu hne)

/-- The price is never above `1 / 2`. -/
theorem datePrice_le_half {p u : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    datePrice p u ≤ 1 / 2 := by
  rcases eq_or_ne u p with rfl | hne
  · rw [datePrice, sub_self]
    norm_num
  · rw [datePrice, div_le_iff₀ (info_pos hp hu hne)]
    linarith [two_sq_le_info hu ⟨hp.1.le, hp.2.le⟩ (fun h => absurd h hp.1.ne')
      fun h => absurd h hp.2.ne]

/-- When certainty follows fair coin flips the price is `1 / 4` for each doubling. -/
theorem datePrice_half_one : datePrice (1 / 2) 1 = 1 / 4 / Real.log 2 := by
  rw [datePrice, info]
  norm_num

/-- Small changes from `1 / 2` have a price near `1 / 2`. -/
theorem half_near_datePrice {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) :
    1 / 2 - 4 * x ^ 2 ≤ datePrice (1 / 2) (1 / 2 + x) := by
  have hq : 0 < 1 - 4 * x ^ 2 := by nlinarith
  rw [datePrice, add_sub_cancel_left,
    le_div_iff₀ (info_pos (by norm_num) ⟨by linarith, by linarith⟩ (by linarith))]
  rcases le_total (1 / 2 - 4 * x ^ 2) 0 with h | h
  · have := info_pos (p := 1 / 2) (u := 1 / 2 + x) (by norm_num) ⟨by linarith, by linarith⟩
      (by linarith)
    nlinarith [sq_nonneg x]
  · refine (mul_le_mul_of_nonneg_left (info_half_le h0 h1) h).trans ?_
    rw [mul_div_assoc', mul_div_assoc', div_le_iff₀ hq]
    nlinarith [sq_nonneg x, mul_nonneg (sq_nonneg x) (sq_nonneg x),
      mul_nonneg (sq_nonneg x) (mul_nonneg (sq_nonneg x) (sq_nonneg x))]

end Price

/-! ## §2. No method pays less -/

section Lower

/-- Chances of a yes when `p` changes to `u` at round `s`. -/
def change (p u : ℚ) (s t : ℕ) (_ : Fin t → Bool) : ℚ := if t < s then p else u

theorem change_in_unit {p u : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (s t : ℕ)
    (h₀ : Fin t → Bool) : 0 ≤ change p u s t h₀ ∧ change p u s t h₀ ≤ 1 := by
  rw [change]
  split_ifs
  exacts [hp, hu]

private theorem law_change_before (p u : ℚ) {s t : ℕ} (ht : t ≤ s) (h : Fin t → Bool) :
    law (change p u s) t h = law (fun _ _ => p) t h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have hr : change p u s t (Fin.init h) = p := ite_eq_left (by omega)
    rw [law, law, ih (by omega), hr]

private theorem law_calm_pos {p : ℚ} (hp : 0 < p ∧ p < 1) (t : ℕ) (h : Fin t → Bool) :
    0 < law (fun _ _ => p) t h := by
  induction t with
  | zero => exact one_pos
  | succ t ih =>
    refine mul_pos (ih _) ?_
    split_ifs
    · exact hp.1
    · linarith [hp.2]

/-- The posterior chance that there was no change, when that has prior odds `K`. -/
private noncomputable def doubt (p u : ℚ) (K : ℝ) (s t : ℕ) (h : Fin t → Bool) : ℝ :=
  K * law (fun _ _ => p) t h / (K * law (fun _ _ => p) t h + law (change p u s) t h)

/-- How far a change at `s` is known, on a logarithmic scale: `K` times its posterior chance. -/
private noncomputable def known (p u : ℚ) (K : ℝ) (s t : ℕ) (h : Fin t → Bool) : ℝ :=
  Real.log (K * law (change p u s) t h /
    (K * law (fun _ _ => p) t h + law (change p u s) t h))

/-- No forecast is near `p` and near `u` at once. -/
private theorem both_errors {K P Q a Δ : ℝ} (hP : 0 < K * P) (hQ : 0 ≤ Q) :
    Δ ^ 2 * (Q * (K * P / (K * P + Q))) ≤ K * (P * a ^ 2) + Q * (a - Δ) ^ 2 := by
  have hs : 0 < K * P + Q := by linarith
  have h1 : K * (P * a ^ 2) + Q * (a - Δ) ^ 2 - Δ ^ 2 * (Q * (K * P / (K * P + Q))) =
      ((K * P + Q) * a - Q * Δ) ^ 2 / (K * P + Q) := by
    field_simp
    ring
  have h2 : 0 ≤ ((K * P + Q) * a - Q * Δ) ^ 2 / (K * P + Q) := by positivity
  linarith

/-- What one of the two answers adds to `known`. -/
private theorem learn_le {K P Q v q : ℝ} (hK : 0 < K) (hP : 0 < P) (hQ : 0 < Q) (hv : 0 ≤ v)
    (hq : 0 < q) :
    v * Real.log (K * (Q * v) / (K * (P * q) + Q * v)) ≤
      v * Real.log (K * Q / (K * P + Q)) + K * P / (K * P + Q) * (v * Real.log (v / q)) := by
  rcases hv.eq_or_lt with h | hv
  · rw [← h]
    simp
  have hs : 0 < K * P + Q := by positivity
  set w := K * P / (K * P + Q) with hw
  have hw0 : 0 ≤ w := by positivity
  have hw1 : 1 - w = Q / (K * P + Q) := by
    rw [hw]
    field_simp
    ring
  have hw2 : 0 ≤ 1 - w := by
    rw [hw1]
    positivity
  have hx : 0 < v / q := by positivity
  have h1 := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr one_pos) (Set.mem_Ioi.mpr hx)
    hw0 hw2 (by ring)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add, mul_one] at h1
  have hmix : 0 < w + (1 - w) * (v / q) := by
    rw [hw1]
    positivity
  have h2 : K * (Q * v) / (K * (P * q) + Q * v) * (w + (1 - w) * (v / q)) =
      K * Q / (K * P + Q) * (v / q) := by
    rw [hw1, hw]
    field_simp
  have h3 := congrArg Real.log h2
  rw [Real.log_mul (by positivity) hmix.ne', Real.log_mul (by positivity) hx.ne'] at h3
  nlinarith [mul_le_mul_of_nonneg_left h1 hv.le]

/-- **What an Answer Teaches**: after a change, one answer adds to `known` at most the information
it carries times the present doubt. -/
private theorem known_step {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) {K : ℝ} (hK : 0 < K)
    {s t : ℕ} (hst : s ≤ t) :
    ∑ h, (law (change p u s) (t + 1) h : ℝ) * known p u K s (t + 1) h ≤
      ∑ h, (law (change p u s) t h : ℝ) * known p u K s t h +
        info u p * ∑ h, (law (change p u s) t h : ℝ) * doubt p u K s t h := by
  rw [sum_law_succ_real, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun h₀ _ => ?_
  have hr : change p u s t h₀ = u := ite_eq_right (by omega)
  have hP : (0 : ℝ) < law (fun _ _ => p) t h₀ := by exact_mod_cast law_calm_pos hp t h₀
  have hQ : (0 : ℝ) ≤ law (change p u s) t h₀ := by
    exact_mod_cast law_nonneg (change_in_unit ⟨hp.1.le, hp.2.le⟩ hu s) t h₀
  simp only [known, doubt, law_snoc, hr, ↓reduceIte, Bool.false_eq_true]
  push_cast
  generalize (law (fun _ _ => p) t h₀ : ℝ) = P at *
  generalize (law (change p u s) t h₀ : ℝ) = Q at *
  rcases hQ.eq_or_lt with h | hQ
  · rw [← h]
    simp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.1
  have hp1 : (p : ℝ) < 1 := by exact_mod_cast hp.2
  have hu0 : (0 : ℝ) ≤ u := by exact_mod_cast hu.1
  have hu1 : (u : ℝ) ≤ 1 := by exact_mod_cast hu.2
  have h1 := learn_le hK hP hQ hu0 hp0
  have h2 := learn_le hK hP hQ (by linarith : (0 : ℝ) ≤ 1 - u) (by linarith : (0 : ℝ) < 1 - p)
  have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) hQ.le
  refine h3.trans (le_of_eq ?_)
  rw [info]
  ring

private theorem known_start {p u : ℚ} (hp : 0 < p ∧ p < 1) {K : ℝ} (hK : 0 < K) (s : ℕ) :
    ∑ h, (law (change p u s) s h : ℝ) * known p u K s s h ≤ 0 :=
  Finset.sum_nonpos fun h _ => by
    have hP : (0 : ℝ) < law (fun _ _ => p) s h := by exact_mod_cast law_calm_pos hp s h
    rw [known, law_change_before p u le_rfl]
    refine mul_nonpos_of_nonneg_of_nonpos hP.le (Real.log_nonpos (by positivity) ?_)
    rw [div_le_one (by positivity)]
    linarith

/-- How well calm answers can be mistaken for changed ones. -/
private theorem overlap {p u : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (s k : ℕ) :
    ∑ h, √(law (fun _ _ => p) (s + k) h : ℝ) * √(law (change p u s) (s + k) h : ℝ) =
      (√(p : ℝ) * √(u : ℝ) + √(1 - p : ℝ) * √(1 - u : ℝ)) ^ k := by
  have hcalm := fun t (h : Fin t → Bool) => law_nonneg (r := fun _ _ => p) (fun _ _ => hp) t h
  have hlaw := fun t (h : Fin t → Bool) => law_nonneg (change_in_unit hp hu s) t h
  induction k with
  | zero =>
    rw [pow_zero, add_zero, ← law_sum_one_real (fun _ _ => p) s]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [law_change_before p u le_rfl, Real.mul_self_sqrt (by exact_mod_cast hcalm s h)]
  | succ k ih =>
    rw [pow_succ, ← ih, Finset.sum_mul, ← add_assoc,
      ← (finSnocEquiv (s + k) Bool).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun h₀ _ => ?_
    have hr : change p u s (s + k) h₀ = u := ite_eq_right (by omega)
    have h1 : (0 : ℝ) ≤ law (fun _ _ => p) (s + k) h₀ := by exact_mod_cast hcalm (s + k) h₀
    have h2 : (0 : ℝ) ≤ law (change p u s) (s + k) h₀ := by exact_mod_cast hlaw (s + k) h₀
    simp only [finSnocEquiv, Equiv.coe_fn_mk, Fintype.sum_bool, law_snoc, ↓reduceIte,
      Bool.false_eq_true, hr]
    push_cast
    rw [Real.sqrt_mul h1, Real.sqrt_mul h1, Real.sqrt_mul h2, Real.sqrt_mul h2]
    ring

private theorem overlap_le {p u : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) :
    √p * √u + √(1 - p) * √(1 - u) ≤ Real.exp (-(u - p) ^ 2 / 2) := by
  have h1 := Real.sq_sqrt hp.1
  have h2 := Real.sq_sqrt hu.1
  have h3 := Real.sq_sqrt (by linarith [hp.2] : 0 ≤ 1 - p)
  have h4 := Real.sq_sqrt (by linarith [hu.2] : 0 ≤ 1 - u)
  have h5 : (√p * √u + √(1 - p) * √(1 - u)) ^ 2 ≤ 1 - (u - p) ^ 2 := by
    have h6 := two_mul_le_add_sq (√p * √(1 - p)) (√u * √(1 - u))
    have h7 : (√p * √(1 - p)) ^ 2 + (√u * √(1 - u)) ^ 2 = p * (1 - p) + u * (1 - u) := by
      rw [mul_pow, mul_pow, h1, h2, h3, h4]
    have h8 : (√p * √u + √(1 - p) * √(1 - u)) ^ 2 =
        p * u + (1 - p) * (1 - u) + 2 * (√p * √(1 - p)) * (√u * √(1 - u)) := by
      rw [add_sq, mul_pow, mul_pow, h1, h2, h3, h4]
      ring
    rw [h8]
    linarith
  have h9 := Real.add_one_le_exp (-(u - p) ^ 2 / 2)
  nlinarith [sq_nonneg (√p * √u + √(1 - p) * √(1 - u) - 1)]

private theorem known_end_point {K P Q : ℝ} (hK : 0 < K) (hP : 0 < P) (hQ : 0 ≤ Q) :
    Q * Real.log K - 2 * √K * (√P * √Q) ≤ Q * Real.log (K * Q / (K * P + Q)) := by
  rcases hQ.eq_or_lt with h | hQ
  · rw [← h]
    simp
  have hy : 0 ≤ √K * √P / √Q := by positivity
  have h1 : 1 + (√K * √P / √Q) ^ 2 ≤ Real.exp (2 * (√K * √P / √Q)) := by
    have h2 := Real.add_one_le_exp (√K * √P / √Q)
    have h3 : Real.exp (2 * (√K * √P / √Q)) = Real.exp (√K * √P / √Q) ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    nlinarith
  have h4 : 1 + (√K * √P / √Q) ^ 2 = (K * P + Q) / Q := by
    rw [div_pow, mul_pow, Real.sq_sqrt hK.le, Real.sq_sqrt hP.le, Real.sq_sqrt hQ.le]
    field_simp
    ring
  have h5 : Real.log ((K * P + Q) / Q) ≤ 2 * (√K * √P / √Q) := by
    rw [← h4]
    exact (Real.log_le_iff_le_exp (by positivity)).mpr h1
  have h6 : Real.log (K * Q / (K * P + Q)) = Real.log K - Real.log ((K * P + Q) / Q) := by
    rw [← Real.log_div hK.ne' (by positivity)]
    congr 1
    field_simp
  have h7 := mul_le_mul_of_nonneg_left h5 hQ.le
  have h8 : Q * (2 * (√K * √P / √Q)) = 2 * √K * (√P * √Q) := by
    have h9 : √Q ≠ 0 := by positivity
    field_simp
    rw [Real.sq_sqrt hQ.le]
  rw [h6]
  linarith

/-- After enough rounds the change is known almost surely. -/
private theorem known_end {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) {K : ℝ} (hK : 0 < K)
    {D : ℕ} (hD : Real.log K ≤ D * ((u : ℝ) - p) ^ 2) (s : ℕ) :
    Real.log K - 2 ≤ ∑ h, (law (change p u s) (s + D) h : ℝ) * known p u K s (s + D) h := by
  have hp' : (0 : ℝ) ≤ p ∧ (p : ℝ) ≤ 1 := by exact_mod_cast And.intro hp.1.le hp.2.le
  have hu' : (0 : ℝ) ≤ u ∧ (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have h1 := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => known_end_point hK
    (P := law (fun _ _ => p) (s + D) h) (Q := law (change p u s) (s + D) h)
    (by exact_mod_cast law_calm_pos hp (s + D) h)
    (by exact_mod_cast law_nonneg (change_in_unit ⟨hp.1.le, hp.2.le⟩ hu s) (s + D) h)
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul, law_sum_one_real, one_mul, ← Finset.mul_sum,
    overlap ⟨hp.1.le, hp.2.le⟩ hu] at h1
  refine le_trans ?_ h1
  have h2 := pow_le_pow_left₀ (by positivity) (overlap_le hp' hu') D
  rw [← Real.exp_nat_mul] at h2
  have h3 : √K = Real.exp (Real.log K / 2) := by rw [Real.exp_half, Real.exp_log hK]
  have h4 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg K)
  have h5 : √K * Real.exp (D * (-((u : ℝ) - p) ^ 2 / 2)) ≤ 1 := by
    rw [h3, ← Real.exp_add, Real.exp_le_one_iff]
    linarith
  linarith

/-- **Quick or Quiet**: any method `f`, any round `s`, a calm in which a yes has chance `p`, and a
change to `u` at round `s`. Over the next `D` rounds, the expected squared errors of `f` after the
change, plus `K` times those without a change, add up to at least
`datePrice p u * (log K - 2)`. Here `K` can be up to `exp (D * (u - p) ^ 2)`. -/
theorem quick_or_quiet {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p)
    (f : (t : ℕ) → (Fin t → Bool) → ℝ) {K : ℝ} (hK : 0 < K) {D : ℕ}
    (hD : Real.log K ≤ D * ((u : ℝ) - p) ^ 2) (s : ℕ) :
    datePrice p u * (Real.log K - 2) ≤ ∑ k ∈ Finset.range D, errorAt (change p u s) f (s + k) +
      K * ∑ k ∈ Finset.range D, errorAt (fun _ _ => p) f (s + k) := by
  have hp' : (0 : ℝ) < p ∧ (p : ℝ) < 1 := by exact_mod_cast hp
  have hu' : (0 : ℝ) ≤ u ∧ (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hne' : (u : ℝ) ≠ p := by exact_mod_cast hne
  have hinfo := info_pos hp' hu' hne'
  have hround : ∀ k, ((u : ℝ) - p) ^ 2 *
      ∑ h, (law (change p u s) (s + k) h : ℝ) * doubt p u K s (s + k) h ≤
        errorAt (change p u s) f (s + k) + K * errorAt (fun _ _ => p) f (s + k) := fun k => by
    rw [errorAt, errorAt, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun h _ => ?_
    have hP : (0 : ℝ) < law (fun _ _ => p) (s + k) h := by
      exact_mod_cast law_calm_pos hp (s + k) h
    have hQ : (0 : ℝ) ≤ law (change p u s) (s + k) h := by
      exact_mod_cast law_nonneg (change_in_unit ⟨hp.1.le, hp.2.le⟩ hu s) (s + k) h
    have hr : change p u s (s + k) h = u := ite_eq_right (by omega)
    have h1 := both_errors (a := f (s + k) h - p) (Δ := (u : ℝ) - p) (mul_pos hK hP) hQ
    rw [sub_sub_sub_cancel_right] at h1
    rw [doubt, hr]
    linarith
  have hsum : ∀ D, ∑ h, (law (change p u s) (s + D) h : ℝ) * known p u K s (s + D) h ≤
      info u p * ∑ k ∈ Finset.range D,
        ∑ h, (law (change p u s) (s + k) h : ℝ) * doubt p u K s (s + k) h := fun D => by
    induction D with
    | zero => simpa using known_start hp hK s
    | succ D ih =>
      rw [Finset.sum_range_succ, mul_add]
      exact (known_step hp hu hK (Nat.le_add_right s D)).trans (by linarith)
  have h1 := (known_end hp hu hK hD s).trans (hsum D)
  have h2 := Finset.sum_le_sum fun k (_ : k ∈ Finset.range D) => hround k
  rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum] at h2
  refine le_trans ?_ h2
  rw [datePrice, div_mul_eq_mul_div, div_le_iff₀ hinfo]
  nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg ((u : ℝ) - p))]

/-- **Noticing a Change Has Its Price, for Any Method**: cut `n * D` rounds of calm, starting at
round `m`, into `n` pieces of `D` rounds, with `D * (u - p) ^ 2` at least `log n`. Suppose the
expected squared errors of `f` over the calm add up to at most `B`. Then the chance of a yes can
change from `p` to `u` at the start of one of the pieces, such that the expected squared errors of
`f` during that piece add up to at least
`datePrice p u * (log (n / (1 + B)) - 2) - 1`. -/
theorem noticing_costs_sharp {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p)
    (f : (t : ℕ) → (Fin t → Bool) → ℝ) {n D : ℕ} (hn : 0 < n)
    (hD : Real.log n ≤ D * ((u : ℝ) - p) ^ 2) (m : ℕ) {B : ℝ}
    (hcalm : ∑ t ∈ Finset.range (n * D), errorAt (fun _ _ => p) f (m + t) ≤ B) :
    ∃ i < n, datePrice p u * (Real.log (n / (1 + B)) - 2) - 1 ≤
      ∑ k ∈ Finset.range D, errorAt (change p u (m + i * D)) f (m + i * D + k) := by
  have herr : ∀ t, 0 ≤ errorAt (fun _ _ => p) f t := fun t =>
    Finset.sum_nonneg fun h _ => mul_nonneg
      (by exact_mod_cast (law_calm_pos hp t h).le) (sq_nonneg _)
  have hB : 0 ≤ B := (Finset.sum_nonneg fun t _ => herr (m + t)).trans hcalm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hsplit : ∀ n : ℕ, ∑ t ∈ Finset.range (n * D), errorAt (fun _ _ => p) f (m + t) =
      ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range D, errorAt (fun _ _ => p) f (m + i * D + k) :=
    fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, Finset.sum_range_add, ih, Finset.sum_range_succ]
      simp only [add_assoc]
  rw [hsplit] at hcalm
  -- One of the pieces has at most its share of the errors during the calm.
  obtain ⟨i, hi, hle⟩ := Finset.exists_le_of_sum_le (s := Finset.range n) (g := fun _ => B / n)
    (f := fun i => ∑ k ∈ Finset.range D, errorAt (fun _ _ => p) f (m + i * D + k))
    ⟨0, Finset.mem_range.mpr hn⟩ (by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn0.ne']
      exact hcalm)
  refine ⟨i, Finset.mem_range.mp hi, ?_⟩
  have hK : 0 < (n : ℝ) / (1 + B) := by positivity
  have h1 := quick_or_quiet hp hu hne f hK (D := D)
    ((Real.log_le_log hK (div_le_self hn0.le (by linarith))).trans hD) (m + i * D)
  have h2 : (n : ℝ) / (1 + B) * (B / n) ≤ 1 := by
    rw [div_mul_div_comm, div_le_one (by positivity)]
    nlinarith
  linarith [mul_le_mul_of_nonneg_left hle hK.le]

/-- **A Long Calm, in Numbers**: during a calm of `3 * E * 2 ^ E` rounds the answers are fair coin
flips, and the expected squared errors of a method add up to at most `B`. Then there is a moment in
it at which all answers can become yes such that its errors in the next `3 * E` rounds add up to at
least a quarter of `E - logb 2 (1 + B)`, less `2`. So for large `E` each doubling of the calm costs
`1 / 4`, also if `B` grows like a power of `E`. `noticing_costs_log` in `CalmThenChange` has
`1 / 16` here. By `notices_change` the factor `1 / 4` cannot be raised. -/
theorem certainty_costs (f : (t : ℕ) → (Fin t → Bool) → ℝ) (E : ℕ) {B : ℝ}
    (hcalm : ∑ t ∈ Finset.range (2 ^ E * (3 * E)), errorAt (fun _ _ => 1 / 2) f t ≤ B) :
    ∃ s, s + 3 * E ≤ 2 ^ E * (3 * E) ∧ (E - Real.logb 2 (1 + B)) / 4 - 2 ≤
      ∑ k ∈ Finset.range (3 * E), errorAt (change (1 / 2) 1 s) f (s + k) := by
  have hlog := Real.log_two_gt_d9
  have hlog' := Real.log_two_lt_d9
  have hE : (0 : ℝ) ≤ E := Nat.cast_nonneg E
  have hB : 0 ≤ B := (Finset.sum_nonneg fun t _ => Finset.sum_nonneg fun h _ => mul_nonneg
    (by exact_mod_cast (law_calm_pos (by norm_num) t h).le) (sq_nonneg _)).trans hcalm
  obtain ⟨i, hi, h⟩ := noticing_costs_sharp (p := 1 / 2) (u := 1) (by norm_num) (by norm_num)
    (by norm_num) f (n := 2 ^ E) (D := 3 * E) (by positivity) (by
      push_cast
      rw [Real.log_pow]
      nlinarith) 0 (B := B) (by simpa using hcalm)
  refine ⟨i * (3 * E), ?_, ?_⟩
  · calc i * (3 * E) + 3 * E = (i + 1) * (3 * E) := by ring
      _ ≤ _ := Nat.mul_le_mul_right _ hi
  · simp only [zero_add] at h
    refine le_trans ?_ h
    have h1 : ((1 / 2 : ℚ) : ℝ) = 1 / 2 := by norm_num
    rw [h1, Rat.cast_one, datePrice_half_one, Real.log_div (by positivity) (by positivity)]
    push_cast
    rw [Real.log_pow, Real.logb]
    have h2 : 1 / 4 / Real.log 2 * (E * Real.log 2 - Real.log (1 + B) - 2) =
        (E - Real.log (1 + B) / Real.log 2) / 4 - 1 / (2 * Real.log 2) := by
      field_simp
      ring
    have h3 : 1 / (2 * Real.log 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith
    linarith

end Lower

/-! ## §3. A method that pays exactly this -/

section Upper

/-- A team of two: one member always forecasts `p`, the other `u`. -/
def duo {p u : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) : Team Bool where
  method b _ _ := if b then u else p
  method_in_unit b _ _ := by
    cases b
    exacts [hp, hu]
  weight _ := 1 / 2
  weight_pos _ := by norm_num
  members _ := Finset.univ
  members_mono _ _ _ := le_rfl
  weight_sum_le _ := by norm_num
  late := slowly
  late_zero := slowly_zero
  late_anti := slowly_anti
  late_nonneg := slowly_nonneg

/-- The forecast `p`, moved towards `u` in proportion to the weight that the team `duo` gives to
`u`, but `1 / (2 * p * (1 - p))` times as far, and at most up to `u`. So a moderate suspicion is
enough to forecast `u`. -/
def alert {p u : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (t : ℕ) (h : Fin t → Bool) : ℚ :=
  p + (u - p) * min 1 (((duo hp hu).blend t h - p) / (u - p) / (2 * p * (1 - p)))

private theorem duo_between {p u : ℚ} (hp : 0 ≤ p ∧ p ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (t : ℕ)
    (h : Fin t → Bool) :
    ∃ w : ℚ, (0 < w ∧ w < 1) ∧ (duo hp hu).blend t h = p + (u - p) * w := by
  have h1 := (duo hp hu).wealth_pos (j := true) (t := t) (Finset.mem_univ _) h
  have h0 := (duo hp hu).wealth_pos (j := false) (t := t) (Finset.mem_univ _) h
  refine ⟨(duo hp hu).wealth t h true /
    ((duo hp hu).wealth t h true + (duo hp hu).wealth t h false),
    ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith)⟩, ?_⟩
  have h2 : (duo hp hu).blend t h =
      ((duo hp hu).wealth t h true * u + (duo hp hu).wealth t h false * p) /
        ((duo hp hu).wealth t h true + (duo hp hu).wealth t h false) := by
    have h3 : (duo hp hu).members t = Finset.univ := rfl
    rw [Team.blend, h3, Fintype.sum_bool, Fintype.sum_bool]
    rfl
  rw [h2]
  field_simp
  ring

private theorem mix_strict {p u w : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hw : 0 < w ∧ w < 1) : 0 < p + (u - p) * w ∧ p + (u - p) * w < 1 := by
  have h1 : 0 < 1 - w := by linarith [hw.2]
  constructor <;> nlinarith [mul_pos hp.1 h1, mul_nonneg hu.1 hw.1.le,
    mul_pos (sub_pos.mpr hp.2) h1, mul_nonneg (sub_nonneg.mpr hu.2) hw.1.le]

/-- While the change is not known, each unit of squared error buys information. -/
private theorem alert_changed {p u w : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p)
    (hw : 0 < w ∧ w < 1) : (p + (u - p) * min 1 (w / (2 * p * (1 - p))) - u) ^ 2 ≤
      datePrice p u * info u (p + (u - p) * w) := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hinfo := info_pos hp hu hne
  have hb := mix_strict hp hu hw
  have hinfo' : 0 ≤ info u (p + (u - p) * w) := (by positivity : (0 : ℝ) ≤ _).trans
    (two_sq_le_info hu ⟨hb.1.le, hb.2.le⟩ (fun h => absurd h hb.1.ne') fun h => absurd h hb.2.ne)
  have hprice := (datePrice_pos hp hu hne).le
  set y := w / (2 * p * (1 - p)) with hy
  have hy0 : 0 < y := div_pos hw.1 (by positivity)
  rcases le_total 1 y with h | h
  · rw [min_eq_left h, mul_one, add_sub_cancel, sub_self]
    simpa using mul_nonneg hprice hinfo'
  · rw [min_eq_right h]
    have h1 := info_tangent hu hb hp
    have h2 : (u - p) * (p + (u - p) * w - p) / (p * (1 - p)) = 2 * (u - p) ^ 2 * y := by
      rw [hy]
      field_simp
      ring
    have h3 := two_sq_le_info hu ⟨hp.1.le, hp.2.le⟩ (fun h => absurd h hp.1.ne')
      fun h => absurd h hp.2.ne
    rw [h2] at h1
    have h4 : info u p * (1 - y) ≤ info u (p + (u - p) * w) := by
      nlinarith [mul_le_mul_of_nonneg_right h3 hy0.le]
    calc _ = (u - p) ^ 2 * (1 - y) ^ 2 := by ring
      _ ≤ (u - p) ^ 2 * (1 - y) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (sq_nonneg _)
      _ = datePrice p u * (info u p * (1 - y)) := by
          rw [datePrice]
          field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h4 hprice

private theorem alert_calm {p u w : ℝ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1)
    (hw : 0 < w ∧ w < 1) : (p + (u - p) * min 1 (w / (2 * p * (1 - p))) - p) ^ 2 ≤
      1 / (8 * p ^ 2 * (1 - p) ^ 2) * info p (p + (u - p) * w) := by
  have hp0 := hp.1
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have hb := mix_strict hp hu hw
  have h1 := two_sq_le_info ⟨hp.1.le, hp.2.le⟩ ⟨hb.1.le, hb.2.le⟩ (fun h => absurd h hb.1.ne')
    fun h => absurd h hb.2.ne
  have hy0 : 0 < w / (2 * p * (1 - p)) := div_pos hw.1 (by positivity)
  have h2 : min 1 (w / (2 * p * (1 - p))) ^ 2 ≤ (w / (2 * p * (1 - p))) ^ 2 :=
    pow_le_pow_left₀ (le_min zero_le_one hy0.le) (min_le_right _ _) 2
  calc _ = (u - p) ^ 2 * min 1 (w / (2 * p * (1 - p))) ^ 2 := by ring
    _ ≤ (u - p) ^ 2 * (w / (2 * p * (1 - p))) ^ 2 :=
        mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
    _ = 1 / (8 * p ^ 2 * (1 - p) ^ 2) * (2 * (p - (p + (u - p) * w)) ^ 2) := by
        field_simp
        ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)

/-- **The Price Can Be Met**: `alert` makes few errors during a calm, however long, and after a
change at round `s` its expected squared errors add up to at most `datePrice p u` times the
`dateCost` of `s` and a constant. By `noticing_costs_sharp` no method has a smaller factor. -/
theorem notices_change {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p) :
    let f := alert ⟨hp.1.le, hp.2.le⟩ hu
    (∀ T, ∑ t ∈ Finset.range T, errorAt (fun _ _ => p) (fun t h => f t h) t ≤
      Real.log 2 / (4 * p ^ 2 * (1 - p) ^ 2)) ∧
    ∀ s D, ∑ k ∈ Finset.range D, errorAt (change p u s) (fun t h => f t h) (s + k) ≤
      datePrice p u * (dateCost s + Real.log 2) := by
  intro f
  have hp' : (0 : ℝ) < p ∧ (p : ℝ) < 1 := by exact_mod_cast hp
  have hu' : (0 : ℝ) ≤ u ∧ (u : ℝ) ≤ 1 := by exact_mod_cast hu
  have hne' : (u : ℝ) ≠ p := by exact_mod_cast hne
  have hp0 : 0 ≤ p ∧ p ≤ 1 := ⟨hp.1.le, hp.2.le⟩
  set A := duo hp0 hu with hA
  have hform : ∀ t h, ∃ w : ℝ, (0 < w ∧ w < 1) ∧ (A.blend t h : ℝ) = p + (u - p) * w ∧
      (f t h : ℝ) = p + (u - p) * min 1 (w / (2 * p * (1 - p))) := fun t h => by
    obtain ⟨w, hw, hb⟩ := duo_between hp0 hu t h
    refine ⟨w, by exact_mod_cast hw, by rw [hA, hb]; push_cast; ring, ?_⟩
    simp only [f, alert]
    rw [hb, add_sub_cancel_left, mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
    push_cast
    ring
  constructor
  · intro T
    have h1 := info_blend_le_right A (r := fun _ _ => p) (fun _ _ => hp0) (j := false) (m := 0)
      (Finset.mem_univ _) (Nat.zero_le T) fun _ _ _ _ => rfl
    have h2 : Real.log (1 / ((A.weight false : ℝ) * A.start 0)) = 2 * Real.log 2 := by
      have h3 : A.start 0 = 1 / 2 := by
        change slowly 0 - slowly 1 = 1 / 2
        norm_num [slowly, harmonic]
      have h4 : A.weight false = 1 / 2 := rfl
      rw [h3, h4, ← Real.log_rpow two_pos]
      norm_num
    rw [h2, ← Finset.range_eq_Ico] at h1
    have h5 := mul_le_mul_of_nonneg_left h1
      (by have := hp'.2; positivity : (0 : ℝ) ≤ 1 / (8 * p ^ 2 * (1 - p) ^ 2))
    refine le_trans ?_ (h5.trans (le_of_eq (by
      have : (1 : ℝ) - p ≠ 0 := by linarith [hp'.2]
      field_simp
      ring)))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    rw [errorAt, infoAt, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    obtain ⟨w, hw, hb, hf⟩ := hform t h
    rw [mul_left_comm, hb, hf]
    exact mul_le_mul_of_nonneg_left (alert_calm hp' hu' hw)
      (by exact_mod_cast (law_calm_pos hp t h).le)
  · intro s D
    have hr := change_in_unit hp0 hu s
    have hafter : ∀ t, s ≤ t → ∀ h₀, change p u s t h₀ = u := fun t ht h₀ =>
      ite_eq_right (by omega)
    have h1 := info_blend_le_right A hr (j := true) (m := s) (Finset.mem_univ _)
      (Nat.le_add_right s D) fun t h₀ ht _ => hafter t ht h₀
    rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] at h1
    have h2 : Real.log (1 / ((A.weight true : ℝ) * A.start s)) ≤ dateCost s + Real.log 2 := by
      have h3 : (0 : ℝ) < A.start s := by exact_mod_cast A.start_pos s
      have h4 : A.weight true = 1 / 2 := rfl
      have h5 : (1 : ℝ) / (((1 / 2 : ℚ) : ℝ) * A.start s) = 1 / A.start s * 2 := by
        push_cast
        field_simp
      have h6 := log_slowly_le s
      rw [h4, h5, Real.log_mul (by positivity) two_ne_zero]
      have h7 : (A.start s : ℝ) = (slowly s : ℝ) - slowly (s + 1) := by
        rw [Team.start]
        exact Rat.cast_sub _ _
      rw [h7]
      linarith
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h1.trans h2) (datePrice_pos hp' hu' hne').le)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [errorAt, infoAt, Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    obtain ⟨w, hw, hb, hf⟩ := hform (s + k) h
    rw [mul_left_comm, hb, hf, hafter _ (Nat.le_add_right s k) h]
    exact mul_le_mul_of_nonneg_left (alert_changed hp' hu' hne' hw)
      (by exact_mod_cast law_nonneg hr (s + k) h)

end Upper

/-! ## §4. The exact price -/

section Exact

/-- The method `f` notices a change from `p` to `u` at the price `c`: its expected squared errors
stay bounded during a calm, however long, and after a change at round `s` they add up to at most
`(c + ε) * log (s + 1)` plus a constant, for every `ε > 0` and over any number of rounds. -/
def Notices (f : (t : ℕ) → (Fin t → Bool) → ℝ) (p u : ℚ) (c : ℝ) : Prop :=
  (∃ B, ∀ T, ∑ t ∈ Finset.range T, errorAt (fun _ _ => p) f t ≤ B) ∧
    ∀ ε > 0, ∃ C, ∀ s D : ℕ, ∑ k ∈ Finset.range D, errorAt (change p u s) f (s + k) ≤
      (c + ε) * Real.log (s + 1) + C

/-- No method notices a change below its price. -/
theorem datePrice_le {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p)
    {f : (t : ℕ) → (Fin t → Bool) → ℝ} {c : ℝ} (hf : Notices f p u c) : datePrice p u ≤ c := by
  obtain ⟨⟨B, hB⟩, hchange⟩ := hf
  have hP := datePrice_pos (p := p) (u := u) (by exact_mod_cast hp) (by exact_mod_cast hu)
    (by exact_mod_cast hne)
  have hP1 := datePrice_le_half (p := p) (u := u) (by exact_mod_cast hp) (by exact_mod_cast hu)
  set P := datePrice p u
  by_contra hlt
  push Not at hlt
  have hB0 : 0 ≤ B := by simpa using hB 0
  have hΔ : 0 < ((u : ℝ) - p) ^ 2 := by
    have : (u : ℝ) - p ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hne)
    positivity
  set Δ := ((u : ℝ) - p) ^ 2
  set c' := max c 0
  have hc0 : 0 ≤ c' := le_max_right _ _
  have hcP : c' < P := max_lt hlt hP
  obtain ⟨ε, hε⟩ : ∃ ε, ε = (P - c') / 6 := ⟨_, rfl⟩
  have hε0 : 0 < ε := by linarith
  obtain ⟨C, hC⟩ := hchange ε hε0
  -- Among the first `n` pieces of `D` rounds one is expensive, and `D` is small compared with `n`.
  have key : ∀ n : ℕ, 0 < n → (P - c') / 2 * Real.log n ≤
      P * (Real.log (1 + B) + 2) + 1 + C +
        (c' + ε) * |2 * (ε * Δ) - 1 - Real.log (ε * Δ)| := fun n hn => by
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hL : 0 ≤ Real.log n := Real.log_nonneg hn1
    set L := Real.log n
    set D := ⌈L / Δ⌉₊
    have hD : L ≤ D * Δ := (div_le_iff₀ hΔ).mp (Nat.le_ceil _)
    have hD' : (D : ℝ) ≤ L / Δ + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    obtain ⟨i, hi, h1⟩ := noticing_costs_sharp hp hu hne f hn hD 0 (B := B)
      (by simpa using hB (n * D))
    have h2 := h1.trans (hC (0 + i * D) D)
    have hs : (((0 + i * D : ℕ) : ℝ) + 1) ≤ n * (L / Δ + 2) := by
      have h3 : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
      have h4 : (i : ℝ) * D ≤ n * D :=
        mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg D)
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left hD' (by linarith : (0 : ℝ) ≤ n)]
    have hy : 0 < L / Δ + 2 := by positivity
    have h5 : Real.log ((0 + i * D : ℕ) + 1) ≤ L + Real.log (L / Δ + 2) := by
      rw [← Real.log_mul (by positivity) hy.ne']
      exact Real.log_le_log (by positivity) hs
    have h6 : Real.log (L / Δ + 2) ≤ ε * L + |2 * (ε * Δ) - 1 - Real.log (ε * Δ)| := by
      have h7 := Real.log_le_sub_one_of_pos (by positivity : 0 < ε * Δ * (L / Δ + 2))
      rw [Real.log_mul (by positivity) hy.ne'] at h7
      have h8 : ε * Δ * (L / Δ + 2) = ε * L + 2 * (ε * Δ) := by field_simp
      linarith [le_abs_self (2 * (ε * Δ) - 1 - Real.log (ε * Δ))]
    have h9 : 0 ≤ Real.log (((0 + i * D : ℕ) : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(0 + i * D : ℕ).cast_nonneg (α := ℝ)])
    have h10 := (mul_le_mul_of_nonneg_right (add_le_add_left (le_max_left c 0) ε) h9).trans
      (mul_le_mul_of_nonneg_left (h5.trans (add_le_add_right h6 L)) (by linarith : 0 ≤ c' + ε))
    rw [Real.log_div (by positivity) (by positivity)] at h2
    have h11 : (c' + ε) * (1 + ε) ≤ (P + c') / 2 := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_right h11 hL]
  set R := P * (Real.log (1 + B) + 2) + 1 + C +
    (c' + ε) * |2 * (ε * Δ) - 1 - Real.log (ε * Δ)|
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp (2 * R / (P - c')))
  have hn0 : (0 : ℝ) < n := (Real.exp_pos _).trans hn
  have h1 := key n (by exact_mod_cast hn0)
  have h2 := (Real.lt_log_iff_exp_lt hn0).mpr hn
  rw [div_lt_iff₀ (by linarith)] at h2
  linarith

/-- **The Exact Price of Noticing a Change**: the least factor of the logarithm of the calm at which
a change from `p` to `u` can be noticed is `(u - p) ^ 2 / info u p`. Some method attains it, and
none goes below. -/
theorem isLeast_datePrice {p u : ℚ} (hp : 0 < p ∧ p < 1) (hu : 0 ≤ u ∧ u ≤ 1) (hne : u ≠ p) :
    IsLeast {c : ℝ | ∃ f, Notices f p u c} (datePrice p u) := by
  refine ⟨⟨fun t h => alert ⟨hp.1.le, hp.2.le⟩ hu t h, ?_⟩, fun c ⟨f, hf⟩ =>
    datePrice_le hp hu hne hf⟩
  obtain ⟨hcalm, hchange⟩ := notices_change hp hu hne
  refine ⟨⟨_, hcalm⟩, fun ε hε => ?_⟩
  have hP := datePrice_pos (p := p) (u := u) (by exact_mod_cast hp) (by exact_mod_cast hu)
    (by exact_mod_cast hne)
  obtain ⟨C, hC⟩ := dateCost_le (div_pos hε hP)
  refine ⟨datePrice p u * (C + Real.log 2), fun s D => (hchange s D).trans ?_⟩
  have h1 := mul_le_mul_of_nonneg_left (hC s) hP.le
  have h2 : datePrice p u * ((1 + ε / datePrice p u) * Real.log (s + 1) + C) =
      (datePrice p u + ε) * Real.log (s + 1) + datePrice p u * C := by
    field_simp
  linarith

/-- **One Method for All Changes Pays Half a Logarithm**: `1 / 2` is the least factor `c` for which
a single method notices, at the price `c`, every change between two rational chances, without being
told either of them. The team `everyone` of all constant forecasts attains it. -/
theorem isLeast_half : IsLeast {c : ℝ | ∃ f, ∀ p u : ℚ, 0 ≤ p ∧ p ≤ 1 → 0 ≤ u ∧ u ≤ 1 →
    Notices f p u c} (1 / 2) := by
  constructor
  · obtain ⟨e, he⟩ : ∃ e : ℕ → Set.Icc (0 : ℚ) 1, Function.Surjective e :=
      exists_surjective_nat _
    let x : ℕ → (t : ℕ) → (Fin t → Bool) → ℚ := fun j _ _ => e j
    have hx : ∀ j t h₀, 0 ≤ x j t h₀ ∧ x j t h₀ ≤ 1 := fun j _ _ => (e j).2
    refine ⟨fun t h => (everyone x hx).blend t h, fun p u hp hu => ⟨?_, fun ε hε => ?_⟩⟩
    · obtain ⟨i, hi⟩ := he ⟨p, hp⟩
      refine ⟨1 / 2 * dateCost 0 + (dateCost i + i), fun T => ?_⟩
      rw [Finset.range_eq_Ico]
      exact everyone_error_le x hx (r := fun _ _ => p) (fun _ _ => hp) i fun t h₀ _ _ => by
        simp only [x, hi]
    · obtain ⟨j, hj⟩ := he ⟨u, hu⟩
      obtain ⟨C, hC⟩ := dateCost_le (by positivity : 0 < 2 * ε)
      refine ⟨1 / 2 * C + (dateCost j + j), fun s D => ?_⟩
      have h1 := everyone_error_le x hx (change_in_unit hp hu s) j (m := s) (T := s + D)
        fun t h₀ ht _ => by
          simp only [x, hj]
          exact ite_eq_right (by omega)
      rw [Finset.sum_Ico_eq_sum_range, add_tsub_cancel_left] at h1
      linarith [hC s]
  · rintro c ⟨f, hf⟩
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨x, hx0, hx⟩ := exists_rat_btwn (lt_min (by norm_num : (0 : ℝ) < 1 / 4) hε)
    have hx1 := hx.trans_le (min_le_left _ _)
    have hx2 := hx.trans_le (min_le_right _ _)
    have hq0 : 0 < x := by exact_mod_cast hx0
    have hq1 : x < 1 / 4 := by exact_mod_cast (by simpa using hx1 : (x : ℝ) < ((1 / 4 : ℚ) : ℝ))
    have h1 := datePrice_le (p := 1 / 2) (u := 1 / 2 + x) (by norm_num)
      ⟨by linarith, by linarith⟩ (by linarith)
        (hf (1 / 2) (1 / 2 + x) (by norm_num) ⟨by linarith, by linarith⟩)
    have h2 := half_near_datePrice hx0 (by linarith)
    push_cast at h1
    nlinarith

end Exact

end Rati.Values.NoticingCost
