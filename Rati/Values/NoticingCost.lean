/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.SharpNoise
import Rati.Learning.Minimax
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Price of an Unknown Date
-/

namespace Rati.Values.NoticingCost

open scoped BigOperators
open Rati.LogicalInduction.BanditDefensiveLI Rati.Values.RareQuestions

/-! ## §1. Information in one answer -/

section Information

/-- The information that one answer carries against the chance `b` when a yes has chance `a`, in
natural units: the relative entropy of the two chances. -/
noncomputable def info (a b : ℝ) : ℝ :=
  a * Real.log (a / b) + (1 - a) * Real.log ((1 - a) / (1 - b))

theorem info_self (a : ℝ) : info a a = 0 := by
  have h : ∀ x : ℝ, x * Real.log (x / x) = 0 := fun x => by
    rcases eq_or_ne x 0 with h | h
    · rw [h, zero_mul]
    · rw [div_self h, Real.log_one, mul_zero]
  rw [info, h, h, add_zero]

/-- Pinsker's inequality: an answer carries at least twice the squared difference. -/
theorem two_sq_le_info {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1)
    (h0 : b = 0 → a = 0) (h1 : b = 1 → a = 1) : 2 * (a - b) ^ 2 ≤ info a b :=
  Rati.Learning.binary_pinsker_ineq ha.1 ha.2 hb.1 hb.2 (fun h h' => h (h0 h'))
    fun h h' => h (by linarith [h1 (by linarith)])

private theorem mul_log_div_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 < b) :
    a * Real.log (a / b) ≤ a * (a / b - 1) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hb)) ha

/-- An answer carries at most the squared difference over the variance. -/
theorem info_le {a b : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 < b ∧ b < 1) :
    info a b ≤ (a - b) ^ 2 / (b * (1 - b)) := by
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have h1 := mul_log_div_le ha.1 hb.1
  have h2 := mul_log_div_le (by linarith [ha.2] : 0 ≤ 1 - a) hb1
  have h3 : a * (a / b - 1) + (1 - a) * ((1 - a) / (1 - b) - 1) =
      (a - b) ^ 2 / (b * (1 - b)) := by
    have := hb.1.ne'
    have := hb1.ne'
    field_simp
    ring
  rw [info]
  linarith

private theorem mul_log_shift {a b p : ℝ} (ha : 0 ≤ a) (hb : 0 < b) (hp : 0 < p) :
    a * Real.log (a / p) - a * (b / p - 1) ≤ a * Real.log (a / b) := by
  rcases ha.eq_or_lt with h | h
  · rw [← h]
    simp
  · have h1 : Real.log (a / p) = Real.log (a / b) + Real.log (b / p) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1
      field_simp
    have h2 := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hb hp)) ha
    rw [h1]
    linarith

/-- The information is convex in the second chance, so it lies above its tangent at `p`. -/
private theorem info_tangent {a b p : ℝ} (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 < b ∧ b < 1)
    (hp : 0 < p ∧ p < 1) : info a p - (a - p) * (b - p) / (p * (1 - p)) ≤ info a b := by
  have hb1 : 0 < 1 - b := by linarith [hb.2]
  have hp1 : 0 < 1 - p := by linarith [hp.2]
  have h1 := mul_log_shift ha.1 hb.1 hp.1
  have h2 := mul_log_shift (by linarith [ha.2] : 0 ≤ 1 - a) hb1 hp1
  have h3 : a * (b / p - 1) + (1 - a) * ((1 - b) / (1 - p) - 1) =
      (a - p) * (b - p) / (p * (1 - p)) := by
    have := hp.1.ne'
    have := hp1.ne'
    field_simp
    ring
  rw [info, info]
  linarith

/-- Around `1 / 2` the bound of `two_sq_le_info` is nearly exact. -/
private theorem info_half_le {x : ℝ} (h0 : 0 < x) (h1 : x < 1 / 2) :
    info (1 / 2 + x) (1 / 2) ≤ 2 * x ^ 2 * ((1 + 4 * x ^ 2) / (1 - 4 * x ^ 2)) := by
  have hm : 0 < 1 - 2 * x := by linarith
  have hq : 0 < 1 - 4 * x ^ 2 := by nlinarith
  have h2 : info (1 / 2 + x) (1 / 2) =
      (Real.log (1 - 4 * x ^ 2) + 2 * x * Real.log ((1 + 2 * x) / (1 - 2 * x))) / 2 := by
    rw [info, show (1 / 2 + x) / (1 / 2) = 1 + 2 * x by ring,
      show (1 - (1 / 2 + x)) / (1 - 1 / 2) = 1 - 2 * x by ring,
      show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring,
      Real.log_mul (by positivity) hm.ne', Real.log_div (by positivity) hm.ne']
    ring
  have h3 : Real.log (1 - 4 * x ^ 2) ≤ -(4 * x ^ 2) := by
    linarith [Real.log_le_sub_one_of_pos hq]
  have h4 : Real.log ((1 + 2 * x) / (1 - 2 * x)) ≤ 4 * x / (1 - 4 * x ^ 2) := by
    have hz : 0 < (1 + 2 * x) / (1 - 2 * x) := by positivity
    have hz1 : 1 ≤ (1 + 2 * x) / (1 - 2 * x) := (one_le_div hm).mpr (by linarith)
    have h := Real.self_le_sinh_iff.mpr (Real.log_nonneg hz1)
    rw [Real.sinh_log hz] at h
    refine h.trans (le_of_eq ?_)
    rw [show 1 - 4 * x ^ 2 = (1 + 2 * x) * (1 - 2 * x) by ring]
    field_simp
    ring
  have h5 := mul_le_mul_of_nonneg_left h4 (by linarith : 0 ≤ 2 * x)
  rw [h2]
  have h6 : (-(4 * x ^ 2) + 2 * x * (4 * x / (1 - 4 * x ^ 2))) / 2 =
      2 * x ^ 2 * ((1 + 4 * x ^ 2) / (1 - 4 * x ^ 2)) := by
    field_simp
    ring
  linarith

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

end Information

/-! ## §2. No method pays less -/

section Lower

/-- Chances of a yes when `p` changes to `u` at round `s`. -/
def change (p u : ℚ) (s t : ℕ) (_ : Fin t → Bool) : ℚ := if t < s then p else u

/-- Expected squared error of the forecast `f` at round `t`, when `r` gives the chances. -/
noncomputable def errorAt (r : (t : ℕ) → (Fin t → Bool) → ℚ) (f : (t : ℕ) → (Fin t → Bool) → ℝ)
    (t : ℕ) : ℝ :=
  ∑ h, (law r t h : ℝ) * (f t h - r t h) ^ 2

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

end Lower

end Rati.Values.NoticingCost
