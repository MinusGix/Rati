/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Coverage

/-! # Six-way reuse and the cost of covering inputs

See docs/PARITY_REUSE.md. The finite score argument uses a sum of nested
level indicators. It needs no independence between the actual decisions.
-/

noncomputable section
namespace Rati.Condensation.Reuse
open Real Finset

/-- A tier wins if every candidate misses earlier tiers but at least
one hits this tier. The geometric sum removes one distinguished trial. -/
theorem tier_probability (n : ℕ) (x y : ℝ) :
    x ^ n - y ^ n = (x - y) * ∑ i ∈ range n, x ^ i * y ^ (n - 1 - i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_sub_cancel, Nat.sub_self, pow_zero, mul_one]
    have h : (∑ i ∈ range n, x ^ i * y ^ (n - i)) =
        (∑ i ∈ range n, x ^ i * y ^ (n - 1 - i)) * y := by
      rw [Finset.sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [mul_assoc, ← pow_succ, show n - 1 - i + 1 = n - i by
        have := mem_range.mp hi
        omega]
    rw [h, mul_add, ← mul_assoc, ← ih]
    ring

/-- First and second moments of the endpoint density under the
planted law. The vanishing variance gives the rule's own score. -/
theorem planted_variance {V : Type} [Fintype V]
    (w f : V → ℝ) (mass : ∑ i, w i = 1) (a : ℝ) :
    ∑ i, w i * (f i - a) ^ 2 =
      (∑ i, w i * f i ^ 2) - 2 * a * (∑ i, w i * f i) + a ^ 2 := by
  calc
    _ = ∑ i, (w i * f i ^ 2 - 2 * a * (w i * f i) + w i * a ^ 2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul, mass, one_mul]

/-- Core mass and conditional pair acceptance suffice for both the
list cutoff and a six-way probability above 1.18 percent. -/
theorem core_six {r h : ℝ} (hr : 5576 / 10000 ≤ r) (hh : 94 / 100 ≤ h) :
    2 < 8 * r ^ 2 ∧ 118 / 10000 < r ^ 6 * h ^ 15 := by
  constructor
  · nlinarith
  · have a := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5576 / 10000) hr 6
    have b := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 94 / 100) hh 15
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul a b (by norm_num) (by positivity))

/-- Independent tiny tests. The error comes from replacing a product
of miss probabilities by an exponential. -/
theorem independent_misses {V : Type} (s : Finset V) (p : V → ℝ)
    {d : ℝ} (hd : d < 1) (hp : ∀ i ∈ s, 0 ≤ p i) (le : ∀ i ∈ s, p i ≤ d) :
    exp (-(∑ i ∈ s, p i) / (1 - d)) ≤ ∏ i ∈ s, (1 - p i) := by
  rw [← sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => (exp_pos _).le) fun i hi => ?_
  have h := hp i hi
  have l := le i hi
  have u : 0 < 1 - p i := by linarith
  rw [← le_log_iff_exp_le u]
  have t := log_le_sub_one_of_pos (inv_pos.mpr u)
  rw [log_inv] at t
  apply le_trans _ (show 1 - (1 - p i)⁻¹ ≤ log (1 - p i) by linarith)
  have pos : 0 < 1 - d := by linarith
  field_simp
  nlinarith

/-- Approximate coverage gives a cumulative bound on the volume
needed to reach chosen mass s. Above the breakpoint r the cost per
additional unit is 1 / (1 + e - s). -/
theorem rank_volume {s v r e : ℝ}
    (hit : s ≤ 1 + e - exp (-v)) (start : 1 + e - r ≤ exp (-r)) (hr : r ≤ s) :
    r + log (1 + e - r) - log (1 + e - s) ≤ v := by
  have pos : 0 < 1 + e - s := by linarith [exp_pos (-v)]
  have a := log_le_log (show 0 < 1 + e - r by linarith) start
  have b := log_le_log (exp_pos (-v)) (show exp (-v) ≤ 1 + e - s by linarith)
  rw [log_exp] at a b
  linarith

/-- A score is a nonnegative linear combination of threshold indicators.
A bound at every threshold therefore controls its weighted integral. -/
theorem layer_bound {I J : Type} [Fintype I] [Fintype J]
    (w v : I → ℝ) (step : J → I → ℝ) (gap : J → ℝ)
    (pos : ∀ j, 0 ≤ gap j)
    (tail : ∀ j, (∑ i, w i * step j i) ≤ ∑ i, v i * step j i) :
    (∑ i, w i * ∑ j, gap j * step j i) ≤ ∑ i, v i * ∑ j, gap j * step j i := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset I))]
  apply sum_le_sum
  intro j _
  simpa only [Finset.mul_sum, mul_left_comm (gap j)] using
    mul_le_mul_of_nonneg_left (tail j) (pos j)

/-- The product budget bounds the weighted geometric mean. Here w is
the rank cost and y is twice the product score. -/
theorem rank_penalty {V : Type} [Fintype V] (p w y : V → ℝ)
    {b a : ℝ} (ha : 0 < a) (mass : ∑ i, p i = b)
    (hp : ∀ i, 0 ≤ p i) (hw : ∀ i, 0 < w i) (hy : ∀ i, 0 < y i)
    (budget : (∑ i, p i * (w i * y i)) ≤ b * a) :
    (∑ i, p i * log (y i)) + (∑ i, p i * log (w i)) ≤ b * log a := by
  have point (i : V) :
      p i * log (y i) + p i * log (w i) ≤
        p i * (w i * y i) / a - p i + p i * log a := by
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos
      (div_pos (mul_pos (hw i) (hy i)) ha)) (hp i)
    rw [log_div (mul_pos (hw i) (hy i)).ne' ha.ne',
      log_mul (hw i).ne' (hy i).ne', mul_sub (p i) (_ / a), ← mul_div_assoc] at t
    linarith
  have t := sum_le_sum (s := univ) fun i _ => point i
  rw [sum_add_distrib, sum_add_distrib, sum_sub_distrib, ← sum_div, ← sum_mul, mass] at t
  linarith only [t, (div_le_iff₀ ha).mpr budget]

/-- At half a nat, a deviation of at most 1/4 from independent coverage
leaves an information penalty the split branch cannot pay. -/
theorem quarter_gap {b s j err : ℝ}
    (hb : 95 / 100 ≤ b) (bs : b ≤ s) (cap : s ≤ 1)
    (gain : s / 2 ≤ b * log (2 * b) + (1 - b) * log (1 - b) - j + err)
    (small : err ≤ 64 / 10000)
    (cost : 204 / 1000 + (1 - b) * log (1 / 4) ≤ j)
    (hi : log 2 ≤ 6932 / 10000) : False := by
  have p : 0 < b := by linarith
  have l := log_le_log (show 0 < 2 * b by positivity) (show 2 * b ≤ 2 by linarith)
  have low : (1 - b) * log (1 - b) ≤ (1 - b) * log (1 / 4) := by
    rcases lt_or_eq_of_le (bs.trans cap) with h | h
    · exact mul_le_mul_of_nonneg_left (log_le_log (by linarith) (by linarith)) (by linarith)
    simp [h]
  linarith only [gain, small, cost, low, bs, cap, mul_le_mul_of_nonneg_left (l.trans hi) p.le]

end Rati.Condensation.Reuse
