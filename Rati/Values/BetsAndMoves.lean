/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# The Inequality Behind One Round of the Tracker Market

Let `p` be the forecast, `p + d` the estimate of a tracker and `p + A` the value. An answer `b` is a
yes with chance `p + κ * A / g`, where `g` is the gain and `κ` lies between `1` and `2 * g`. The
tracker bets `s * d * (b - p)` and moves its estimate. `bets_and_moves` shows that the logarithm of
what the bet leaves, times `2 * g / s`, and the fall of the tracker's squared error, times `g / a`
for its step `a`, together pay for `A ^ 2`, the squared error of the forecast. They also pay for
`4 / 5` of the tracker's own squared error, up to noise.

The stake `s` is `7 / 5` up to `g = 2`, and `14 / (5 * g)` from there on. The proof treats a tracker
that is above the forecast. The other case is its mirror image. What is left over is concave as a
function of `κ`, so the ends `1` and `2 * g` suffice.
-/

namespace Rati.Values.TrackerMarket

section Core

/-- The setting of one round: the forecast is `p`, the tracker is `d` above it, the gain is `g` and
the stake is `s`. -/
private structure Bet (g s p q d : ℝ) : Prop where
  gain : 1 ≤ g
  stake : 0 ≤ s ∧ s ≤ 7 / 5
  gain_stake : g * s ≤ 14 / 5
  p_nonneg : 0 ≤ p
  q_nonneg : 0 ≤ q
  add : p + q = 1
  d_nonneg : 0 ≤ d
  d_le : d ≤ q

/-- A bound for how far the logarithm of a won bet `s * d * q` falls short of the bet, in units of
`s * d ^ 2 / 2`. -/
private noncomputable def winDrag (s q d : ℝ) : ℝ := s * q ^ 2 * (2 / (2 + s * (d * q)))

/-- A bound for how much a lost bet `s * d * p` costs beyond the bet on a logarithmic scale, in
units of `s * d ^ 2 / 2`. -/
private noncomputable def loseDrag (s p d : ℝ) : ℝ := s * p ^ 2 * (1 + 20 / 13 * (s * (d * p)))

variable {g s p q d : ℝ}

/-! ### Polynomial inequalities -/

private theorem poly_mix {y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) : p * q + 28 / 13 * (q * p ^ 3 * (q * y)) ≤ 1 / 4 + 3 / 40 * y := by
  obtain rfl : q = 1 - p := by linarith
  have h1 : 28 / 13 * ((1 - p) * p ^ 3 * (1 - p)) ≤ 1 / 4 - p * (1 - p) + 3 / 40 := by
    nlinarith [sq_nonneg (p - 1 / 2), sq_nonneg (p * (p - 1 / 2)),
      sq_nonneg (p ^ 2 - p * (9 / 8) + 1 / 4), sq_nonneg (p ^ 2 - 3 / 5 * p), mul_nonneg hp hq,
      sq_nonneg (p ^ 2 - p)]
  nlinarith [sq_nonneg (p - 1 / 2)]

private theorem poly_shift {y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) :
    0 ≤ p * (7 / 5 * (1 + q) - 7 / 5 * q ^ 2 * (1 + 7 / 10 * y) -
      29 / 10 * q * p * (1 + 7 / 10 * (q ^ 2 * y)) * (1 + 7 / 10 * y)) + y ^ 2 / 15 := by
  obtain rfl : p = 1 - q := by linarith
  have hy' := sub_nonneg.mpr hy1
  -- The values at the ends `y = 0` and `y = 1`, without the last term.
  set C := (1 - q) * (7 / 5 * (1 + q) - 7 / 5 * q ^ 2 - 29 / 10 * q * (1 - q)) with hC
  set E := (1 - q) * (7 / 5 * (1 + q) - 7 / 5 * q ^ 2 * (17 / 10) -
    29 / 10 * q * (1 - q) * (1 + 7 / 10 * q ^ 2) * (17 / 10)) with hE
  have hC0 : 0 ≤ C := mul_nonneg hp (by nlinarith [sq_nonneg (q - 1 / 2)])
  have h1 : -(3 / 50) ≤ E := by
    rw [hE]
    nlinarith [mul_nonneg hp hq, mul_nonneg hp (sq_nonneg (q - 7 / 10)),
      mul_nonneg hq (sq_nonneg (q - 7 / 10)), mul_nonneg (mul_nonneg hp hq)
        (sq_nonneg (q - 7 / 10)), mul_nonneg hq (sq_nonneg (q * (q - 7 / 10))),
      mul_nonneg hp (sq_nonneg (q * (q - 7 / 10)))]
  have h2 : 0 ≤ C + 3 * E := by
    have h3 : 0 ≤ 4 * (7 / 5 * (1 + q) - 7 / 5 * q ^ 2 - 29 / 10 * q * (1 - q)) -
        3 * (49 / 50 * q ^ 2 + 29 / 10 * q * (1 - q) * (7 / 10 + 119 / 100 * q ^ 2)) := by
      nlinarith [mul_nonneg hp hq, sq_nonneg (q - 7 / 10), sq_nonneg (q * (q - 7 / 10)),
        mul_nonneg hq (sq_nonneg (q - 7 / 10))]
    rw [hC, hE]
    linarith [mul_nonneg hp h3]
  have h3 : 0 ≤ (1 - q) * (q * (1 - q)) * (q ^ 2 * (y * (1 - y))) := by positivity
  have h4 : 0 ≤ (1 - y) * C + y * E + y ^ 2 / 15 := by
    rcases le_total 0 E with h | h
    · positivity
    · rcases le_total y (3 / 4) with h5 | h5
      · linarith [mul_nonneg hy' h2, mul_nonneg (neg_nonneg.mpr h) (sub_nonneg.mpr h5), sq_nonneg y]
      · nlinarith [mul_nonneg hy' h2, mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h5)]
  rw [hC, hE] at h4
  linarith

private theorem poly_near {y z : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ (1 + 7 / 10 * y) * (3 / 40 * (y - z) ^ 2 + y ^ 2 * ((1 - z) * (3 / 10 - 21 / 100 * y))) +
      y ^ 2 * z * ((1 + 7 / 10 * y) * (1 - y ^ 2 / 15) - 7 / 5) := by
  nlinarith [mul_nonneg hy hz, mul_nonneg hy (sub_nonneg.mpr hz1),
    mul_nonneg (sub_nonneg.mpr hy1) (sub_nonneg.mpr hz1), sq_nonneg (y - z),
    sq_nonneg (y - 1 / 2 * z), sq_nonneg (y * (y - 1 / 2)), mul_nonneg hz (sq_nonneg (y - 1 / 2)),
    mul_nonneg hy (sq_nonneg (y - 1 / 2 * z))]

private theorem poly_shift_tail {y : ℝ} (hp : 0 ≤ p) (h : p + q = 1) (hy : 0 ≤ y)
    (hy1 : y ≤ 1) :
    (14 / 5 * p + 28 / 27 * q) * q ^ 2 * (1 - 41 / 100 * (q ^ 2 * y)) + 29 / 10 * (q * p ^ 2) +
      1 / 22 * (y * q ^ 4) ≤ 26 / 25 - y / 5 := by
  obtain rfl : p = 1 - q := by linarith
  have h0 : (14 / 5 * (1 - q) + 28 / 27 * q) * q ^ 2 + 29 / 10 * (q * (1 - q) ^ 2) ≤ 26 / 25 := by
    nlinarith [mul_nonneg hp (sq_nonneg (q - 1 / 2)), sq_nonneg (q - 1)]
  have h1 : (14 / 5 * (1 - q) + 28 / 27 * q) * q ^ 2 * (1 - 41 / 100 * q ^ 2) +
      29 / 10 * (q * (1 - q) ^ 2) + 1 / 22 * q ^ 4 ≤ 21 / 25 := by
    nlinarith [sq_nonneg (q - 3 / 5), sq_nonneg (q * (q - 3 / 5)),
      mul_nonneg hp (sq_nonneg (q - 3 / 5)), mul_nonneg hp (sq_nonneg (q * (q - 3 / 5)))]
  linarith [mul_le_mul_of_nonneg_left h1 hy, mul_le_mul_of_nonneg_left h0 (sub_nonneg.mpr hy1)]

private theorem poly_near_tail {y z : ℝ} (hy : 0 ≤ y) (hy1 : y ≤ 1) (hz : 0 ≤ z) (hz1 : z ≤ 1) :
    0 ≤ 2 / 85 * (y - z) ^ 2 - z ^ 2 / 108 +
      y ^ 2 * ((1 - z) * (29 / 100 - 13 / 50 * y) + z * (y / 5 - 1 / 20)) := by
  have hz' := sub_nonneg.mpr hz1
  have hy' := sub_nonneg.mpr hy1
  nlinarith [mul_nonneg hz hz', mul_nonneg (mul_nonneg hz hz') (sq_nonneg y),
    mul_nonneg hz (sq_nonneg (y - 1 / 3)), mul_nonneg hz (mul_nonneg hy (sq_nonneg (y - 1 / 3))),
    sq_nonneg (z - 3 * y), sq_nonneg (z - 2 * y), mul_nonneg (mul_nonneg hz hz') hy,
    mul_nonneg (sq_nonneg y) (mul_nonneg hy' hz'), mul_nonneg hz' hy',
    sq_nonneg (y * z - 1 / 3 * z)]

private theorem poly_far_side (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    0 ≤ 3 / 10 * p + q * (1 - 14 / 5 * (p * q + 28 / 13 * (p ^ 3 * q ^ 2)) -
        7 / 5 * p ^ 3 * (1 + 28 / 13 * (q * p))) ∧
      0 ≤ 4 / 85 * p + q * (87 / 85 - 7 / 5 * (p * q + 28 / 13 * (p ^ 3 * q ^ 2)) -
        1 / 22 * q ^ 4 - 1 / 150 - 28 / 27 * p ^ 3 * (1 + 28 / 13 * (q * p))) ∧
      0 ≤ 19 / 85 * p + q * (189 / 170 - 14 / 5 * (p * q + 28 / 13 * (p ^ 3 * q ^ 2)) -
        1 / 22 * q ^ 4 - 1 / 150 - 28 / 27 * p ^ 3 * (1 + 28 / 13 * (q * p))) := by
  obtain rfl : q = 1 - p := by linarith
  have h1 := mul_nonneg hp hq
  have h2 := sq_nonneg (p - 3 / 5)
  have h3 := sq_nonneg (p * (p - 3 / 5))
  refine ⟨?_, ?_, ?_⟩ <;>
    nlinarith [sq_nonneg (p ^ 2 * (p - 3 / 5)), mul_nonneg hq h2, mul_nonneg hq h3,
      mul_nonneg hp h3, mul_nonneg h1 h3, mul_nonneg h1 h2]

private theorem poly_far (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) :
    17 / 18 * q ^ 4 + 14 / 5 * (p * q + 28 / 13 * (p ^ 3 * q ^ 2)) + 1 / 22 * q ^ 4 + 1 / 150 ≤
      6 / 5 - 3 / 17 := by
  obtain rfl : p = 1 - q := by linarith
  have h1 := sq_nonneg (q - 1 / 2)
  have h2 := sq_nonneg (q * (q - 1 / 2))
  nlinarith [mul_nonneg hp hq, mul_nonneg hp h2, mul_nonneg hq h2, mul_nonneg hp h1,
    mul_nonneg hp (sq_nonneg (q ^ 2))]

/-! ### Bounds on the second order -/

namespace Bet

private theorem winDrag_nonneg (h : Bet g s p q d) : 0 ≤ winDrag s q d := by
  have h1 := mul_nonneg h.stake.1 (mul_nonneg h.d_nonneg h.q_nonneg)
  exact mul_nonneg (mul_nonneg h.stake.1 (sq_nonneg q)) (div_nonneg two_pos.le (by linarith))

private theorem loseDrag_nonneg (h : Bet g s p q d) : 0 ≤ loseDrag s p d := by
  have h1 := mul_nonneg h.stake.1 (mul_nonneg h.d_nonneg h.p_nonneg)
  exact mul_nonneg (mul_nonneg h.stake.1 (sq_nonneg p)) (by linarith)

private theorem loseDrag_le (h : Bet g s p q d) :
    loseDrag s p d ≤ s * p ^ 2 * (1 + 28 / 13 * (d * p)) := by
  have h1 := mul_le_mul_of_nonneg_right h.stake.2 (mul_nonneg h.d_nonneg h.p_nonneg)
  exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg h.stake.1 (sq_nonneg p))

/-- The mean of the second order for `κ = 0`, times the gain. -/
private theorem mix_le (h : Bet g s p q d) {c : ℝ} (hc : g * s ≤ c) :
    g * (p * winDrag s q d + q * loseDrag s p d) ≤ c * (p * q + 28 / 13 * (q * p ^ 3 * d)) := by
  have hs := h.stake.1
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hg : 0 ≤ g := zero_le_one.trans h.gain
  have h1 : winDrag s q d ≤ s * q ^ 2 := mul_le_of_le_one_right (by positivity)
    ((div_le_one (by positivity)).mpr (by linarith [mul_nonneg hs (mul_nonneg hd hq)]))
  have h2 := mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left h1 hp)
    (mul_le_mul_of_nonneg_left h.loseDrag_le hq)) hg
  refine h2.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right hc (by positivity)))
  linear_combination g * s * p * q * h.add

private theorem mix_le' (h : Bet g s p q d) {c : ℝ} (hc : g * s ≤ c) :
    g * (p * winDrag s q d + q * loseDrag s p d) ≤ c * (p * q + 28 / 13 * (p ^ 3 * q ^ 2)) := by
  have h1 := mul_nonneg (zero_le_one.trans h.gain) h.stake.1
  have h2 := mul_le_mul_of_nonneg_left h.d_le (mul_nonneg h.q_nonneg (pow_nonneg h.p_nonneg 3))
  exact (h.mix_le hc).trans (mul_le_mul_of_nonneg_left (by linarith) (h1.trans hc))

private theorem winDrag_sq_le (h : Bet g s p q d) :
    d ^ 2 * winDrag s q d ^ 2 ≤ s * (q ^ 3 * d) / 2 := by
  have hs := h.stake.1
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have h1 : 2 * (s * (d * q)) * (2 / (2 + s * (d * q))) ^ 2 ≤ 1 := by
    rw [div_pow, ← mul_div_assoc, div_le_one (by positivity)]
    linarith [sq_nonneg (s * (d * q) - 2)]
  have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ s * (q ^ 3 * d) / 2)
  rw [winDrag]
  linarith

private theorem mul_loseDrag_le (h : Bet g s p q d) : d * loseDrag s p d ≤ 9 / 40 * s := by
  have hs := h.stake.1
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have h2 : d * (p ^ 2 * (1 + 28 / 13 * (d * p))) ≤ q * (p ^ 2 * (1 + 28 / 13 * (q * p))) := by
    have := h.d_le
    gcongr
  have h3 : q * (p ^ 2 * (1 + 28 / 13 * (q * p))) ≤ 9 / 40 := by
    obtain rfl : q = 1 - p := by linarith [h.add]
    nlinarith [mul_nonneg hp hq, sq_nonneg (p - 5 / 8), sq_nonneg (p * (p - 5 / 8)),
      mul_nonneg hp (sq_nonneg (p - 5 / 8)), mul_nonneg hq (sq_nonneg (p - 5 / 8))]
  have h4 := mul_le_mul_of_nonneg_left h.loseDrag_le hd
  have h5 := mul_le_mul_of_nonneg_left (h2.trans h3) hs
  linarith

private theorem diff_sq_le (h : Bet g s p q d) :
    7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2) ≤ 1 / 22 * (q ^ 3 * d) + 1 / 150 := by
  have h1 := h.winDrag_sq_le
  have h2 : d * loseDrag s p d ≤ 63 / 200 := h.mul_loseDrag_le.trans (by linarith [h.stake.2])
  have h3 := pow_le_pow_left₀ (mul_nonneg h.d_nonneg h.loseDrag_nonneg) h2 2
  have h4 : 0 ≤ q ^ 3 * d := mul_nonneg (pow_nonneg h.q_nonneg 3) h.d_nonneg
  have h5 := mul_le_mul_of_nonneg_right h.stake.2 h4
  have h6 := mul_nonneg (sq_nonneg d) (mul_nonneg h.winDrag_nonneg h.loseDrag_nonneg)
  linarith

private theorem diff_sq_le' (h : Bet g s p q d) :
    7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2) ≤ 1 / 22 * q ^ 4 + 1 / 150 := by
  linarith [h.diff_sq_le, mul_le_mul_of_nonneg_left h.d_le (pow_nonneg h.q_nonneg 3)]

/-- The mean of the second order for `κ = r`, times the gain, for a value of `1`. Stakes below
`7 / 5` give nothing worse. -/
private theorem shifted_le (h : Bet g s p q d) {r : ℝ} (hr : 20 / 27 ≤ r ∧ r ≤ 1) :
    (g * p + r * q) * winDrag s q d + (g - r) * (q * loseDrag s p d) ≤
      (14 / 5 * p + 7 / 5 * r * q) * q ^ 2 / (1 + 7 / 10 * (d * q)) + 29 / 10 * (q * p ^ 2) := by
  have hs := h.stake.1
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hdp : d * p ≤ 1 / 4 := by
    linarith [mul_le_mul_of_nonneg_right h.d_le hp, sq_nonneg (p - q), congrArg (· ^ 2) h.add]
  have hdp0 : 0 ≤ d * p := mul_nonneg hd hp
  have h1 : (g * p + r * q) * winDrag s q d ≤
      (14 / 5 * p + 7 / 5 * r * q) * q ^ 2 / (1 + 7 / 10 * (d * q)) := by
    have h2 : (g * p + r * q) * winDrag s q d =
        2 * (g * s * p + s * r * q) * q ^ 2 / (2 + s * (d * q)) := by
      rw [winDrag]
      ring
    rw [h2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h3 : 0 ≤ 2 * r * q - 14 / 5 * (d * p) * q := by
      linarith [mul_le_mul_of_nonneg_right hdp hq, mul_le_mul_of_nonneg_right hr.1 hq]
    have h4 := mul_nonneg (sub_nonneg.mpr h.stake.2) h3
    have h5 := mul_nonneg (mul_nonneg hp (sub_nonneg.mpr h.gain_stake))
      (by positivity : 0 ≤ 1 + 7 / 10 * (d * q))
    have h6 := mul_nonneg (add_nonneg h4 h5) (sq_nonneg q)
    linarith [mul_nonneg h5 (sq_nonneg q)]
  have h2 : (g - r) * s * (1 + 20 / 13 * (s * (d * p))) ≤ 29 / 10 := by
    have h3 : (g - r) * s ≤ 14 / 5 - 20 / 27 * s := by
      linarith [mul_le_mul_of_nonneg_right hr.1 hs, h.gain_stake]
    have h4 : 1 + 20 / 13 * (s * (d * p)) ≤ 1 + 5 / 13 * s := by
      linarith [mul_le_mul_of_nonneg_left hdp hs]
    refine (mul_le_mul h3 h4 (by positivity) (by linarith [h.stake.2])).trans ?_
    linarith [sq_nonneg (s - 59 / 100)]
  have h3 := mul_le_mul_of_nonneg_right h2 (mul_nonneg hq (sq_nonneg p))
  rw [loseDrag]
  linarith

/-! ### The ends of the range of `κ`

In these lemmas the value is `p + A` or `p - a`, with `A` and `a` not negative. -/

private theorem near_pos_mean (h : Bet g s p q d) {y z : ℝ} (hdy : d = q * y)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ 3 / 40 * (y - z) ^ 2 + y ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d) -
      z * (q * (winDrag s q d - loseDrag s p d))) := by
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hy0 := hy.1
  have hX := (h.mix_le h.gain_stake).trans (mul_le_mul_of_nonneg_left
    (hdy ▸ poly_mix hp hq h.add hy.1 hy.2) (by norm_num))
  have hD : 0 < 1 + 7 / 10 * y := by linarith
  have hE : 0 < 1 + 7 / 10 * (d * q) := by positivity
  have h1 := h.shifted_le (r := 1) ⟨by norm_num, le_rfl⟩
  have h2 := poly_shift hp hq h.add hy.1 hy.2
  have h3 : (14 / 5 * p + 7 / 5 * 1 * q) * q ^ 2 / (1 + 7 / 10 * (d * q)) +
      29 / 10 * (q * p ^ 2) ≤ 7 / 5 / (1 + 7 / 10 * y) + y ^ 2 / 15 := by
    rw [div_add' _ _ _ hE.ne', div_add' _ _ _ hD.ne', div_le_div_iff₀ hE hD]
    have h4 : 0 ≤ y ^ 2 / 15 * ((1 + 7 / 10 * y) * (1 + 7 / 10 * (q ^ 2 * y)) - 1) := by
      have h5 : 0 ≤ q ^ 2 * y := by positivity
      exact mul_nonneg (by positivity) (by linarith [mul_nonneg hy.1 h5])
    obtain rfl : p = 1 - q := by linarith [h.add]
    rw [hdy]
    linarith
  set X := g * (p * winDrag s q d + q * loseDrag s p d) with hXdef
  set Δ := winDrag s q d - loseDrag s p d with hΔ
  have h5 : X + q * Δ ≤ 7 / 5 / (1 + 7 / 10 * y) + y ^ 2 / 15 := by
    rw [hXdef, hΔ]
    linarith
  have h6 : (1 + 7 / 10 * y) * (X + q * Δ) ≤ 7 / 5 + (1 + 7 / 10 * y) * (y ^ 2 / 15) := by
    have := mul_le_mul_of_nonneg_left h5 hD.le
    rwa [mul_add, mul_add _ (7 / 5 / _), mul_div_cancel₀ _ hD.ne', ← mul_add] at this
  refine nonneg_of_mul_nonneg_right ((poly_near hy.1 hy.2 hz.1 hz.2).trans ?_) hD
  have h8 := mul_le_mul_of_nonneg_left h6 (mul_nonneg (sq_nonneg y) hz.1)
  have h9 := mul_le_mul_of_nonneg_left hX
    (mul_nonneg (mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hz.2)) hD.le)
  linarith

private theorem near_pos_tail (h : Bet g s p q d) {y z : ℝ} (hdy : d = q * y)
    (hy : 0 ≤ y ∧ y ≤ 1) (hz : 0 ≤ z ∧ z ≤ 1) :
    0 ≤ 2 / 85 * (y - z) ^ 2 - z ^ 2 / 108 +
      y ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d) -
        20 / 27 * z * (q * (winDrag s q d - loseDrag s p d)) -
          7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2)) := by
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hy0 := hy.1
  have hq1 : q ≤ 1 := by linarith [h.add]
  have hX := (h.mix_le h.gain_stake).trans (mul_le_mul_of_nonneg_left
    (hdy ▸ poly_mix hp hq h.add hy.1 hy.2) (by norm_num))
  have hE : 0 < 1 + 7 / 10 * (d * q) := by positivity
  have h1 := h.shifted_le (r := 20 / 27) ⟨le_rfl, by norm_num⟩
  have h2 := poly_shift_tail hp h.add hy.1 hy.2
  have h3 : (14 / 5 * p + 7 / 5 * (20 / 27) * q) * q ^ 2 / (1 + 7 / 10 * (d * q)) ≤
      (14 / 5 * p + 28 / 27 * q) * q ^ 2 * (1 - 41 / 100 * (q ^ 2 * y)) := by
    rw [div_le_iff₀ hE]
    have h4 : 1 ≤ (1 - 41 / 100 * (q ^ 2 * y)) * (1 + 7 / 10 * (d * q)) := by
      have h5 : q ^ 2 * y ≤ 1 := (mul_le_of_le_one_left hy.1 (pow_le_one₀ hq hq1)).trans hy.2
      rw [hdy]
      linarith [mul_nonneg (mul_nonneg (sq_nonneg q) hy.1) (sub_nonneg.mpr h5),
        mul_nonneg (sq_nonneg q) hy.1]
    have h6 : 0 ≤ (14 / 5 * p + 28 / 27 * q) * q ^ 2 := by positivity
    linarith [mul_le_mul_of_nonneg_left h4 h6]
  have h5 := h.diff_sq_le
  set X := g * (p * winDrag s q d + q * loseDrag s p d) with hXdef
  set Δ := winDrag s q d - loseDrag s p d with hΔ
  have h6 : X + 20 / 27 * (q * Δ) ≤ 26 / 25 - y / 5 - 1 / 22 * (y * q ^ 4) := by
    rw [hXdef, hΔ]
    linarith
  have h7 : q ^ 3 * d = y * q ^ 4 := by
    rw [hdy]
    ring
  rw [h7] at h5
  have h8 : y * q ^ 4 ≤ y := mul_le_of_le_one_right hy.1 (pow_le_one₀ hq hq1)
  refine (poly_near_tail hy.1 hy.2 hz.1 hz.2).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sq_nonneg y)) _)
  have hz' := sub_nonneg.mpr hz.2
  linarith [mul_le_mul_of_nonneg_left h6 hz.1, mul_le_mul_of_nonneg_left hX hz',
    mul_le_mul_of_nonneg_left h8 hz', mul_nonneg hy.1 hz']

/-- An inequality of this shape holds for all `a ≤ p` and `d ≤ q` once it holds at `p` and `q`. -/
private theorem ends_suffice {a c m L Y : ℝ} (ha : 0 ≤ a ∧ a ≤ p) (hd : 0 ≤ d ∧ d ≤ q) (hc : 0 ≤ c)
    (hY : 0 ≤ Y) (hend : 0 ≤ c * p + q * (Y - m * (p * L))) :
    0 ≤ c * (a * d) + d ^ 2 * Y - m * (a * d ^ 2 * L) := by
  have h1 : 0 ≤ c * p + d * (Y - m * (p * L)) := by
    rcases le_total 0 (Y - m * (p * L)) with h | h
    · exact add_nonneg (mul_nonneg hc (ha.1.trans ha.2)) (mul_nonneg hd.1 h)
    · linarith [mul_le_mul_of_nonpos_right hd.2 h]
  have h2 : 0 ≤ c * a + d * Y - m * (a * d * L) := by
    rcases (ha.1.trans ha.2).eq_or_lt with h0 | hp0
    · obtain rfl : a = 0 := by linarith [ha.1, ha.2]
      simpa using mul_nonneg hd.1 hY
    · refine nonneg_of_mul_nonneg_right (a := p) ?_ hp0
      linarith [mul_nonneg ha.1 h1, mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.2) hd.1) hY]
  linarith [mul_nonneg hd.1 h2]

private theorem mul_loseDrag_le' (h : Bet g s p q d) :
    q * p * loseDrag s p d ≤ q * (7 / 5 * p ^ 3 * (1 + 28 / 13 * (q * p))) := by
  have hp := h.p_nonneg
  have h1 : loseDrag s p d ≤ 7 / 5 * p ^ 2 * (1 + 28 / 13 * (q * p)) := by
    refine h.loseDrag_le.trans ?_
    have h2 := h.d_nonneg
    have h3 := h.d_le
    have h4 := h.stake
    gcongr
    exact h4.2
  linarith [mul_le_mul_of_nonneg_left h1 (mul_nonneg h.q_nonneg hp)]

private theorem near_neg_mean (h : Bet g s p q d) {a : ℝ} (ha : 0 ≤ a ∧ a ≤ p) :
    0 ≤ 3 / 40 * (d + a) ^ 2 + d ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d)) +
      a * d ^ 2 * (winDrag s q d - loseDrag s p d) := by
  have hX := h.mix_le' h.gain_stake
  have h1 := ends_suffice (c := 3 / 10) (m := 1) (L := loseDrag s p d)
    (Y := 1 - g * (p * winDrag s q d + q * loseDrag s p d)) ha ⟨h.d_nonneg, h.d_le⟩ (by norm_num)
    (by linarith [poly_mix h.p_nonneg h.q_nonneg h.add zero_le_one le_rfl])
    (by linarith [(poly_far_side h.p_nonneg h.q_nonneg h.add).1, h.mul_loseDrag_le',
      mul_le_mul_of_nonneg_left hX h.q_nonneg])
  linarith [mul_nonneg (mul_nonneg ha.1 (sq_nonneg d)) h.winDrag_nonneg, sq_nonneg (d - a)]

private theorem near_neg_tail (h : Bet g s p q d) {a e t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hgs : g * s ≤ 7 / 5 * (1 + t)) (he : 2 / 85 + 3 / 34 * t ≤ e) (ha : 0 ≤ a ∧ a ≤ p) :
    0 ≤ e * (d + a) ^ 2 - a ^ 2 / 108 +
      d ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d)) +
        20 / 27 * (a * d ^ 2 * (winDrag s q d - loseDrag s p d)) -
          7 / 108 * (d ^ 2 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2)) := by
  have hp := h.p_nonneg
  have hq := h.q_nonneg
  have ht0 := ht.1
  have hX := h.mix_le' hgs
  have hR := h.diff_sq_le'
  obtain ⟨-, h2, h3⟩ := poly_far_side hp hq h.add
  set X := g * (p * winDrag s q d + q * loseDrag s p d)
  set R := 7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2) with hRdef
  have h1 := ends_suffice (c := 2 * e) (m := 20 / 27) (L := loseDrag s p d) (Y := 1 + e - X - R) ha
    ⟨h.d_nonneg, h.d_le⟩ (by linarith) (by
      have h4 : p * q + 28 / 13 * (p ^ 3 * q ^ 2) ≤ 13 / 40 := by
        linarith [poly_mix hp hq h.add zero_le_one le_rfl]
      have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 7 / 5 * (1 + t))
      have h6 : q ^ 4 ≤ 1 := pow_le_one₀ hq (by linarith [h.add])
      linarith [ht.2])
    (by linarith [h.mul_loseDrag_le', mul_le_mul_of_nonneg_left hX hq,
      mul_le_mul_of_nonneg_left hR hq, mul_le_mul_of_nonneg_left he hq,
      mul_le_mul_of_nonneg_left he hp, mul_nonneg (sub_nonneg.mpr ht.2) h2, mul_nonneg ht.1 h3])
  have h4 : 7 / 108 * (d ^ 2 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2)) = d ^ 2 * R := by
    rw [hRdef]
    ring
  linarith [mul_nonneg (mul_nonneg ha.1 (sq_nonneg d)) h.winDrag_nonneg,
    mul_nonneg (by linarith : 0 ≤ e - 1 / 108) (sq_nonneg a)]

private theorem quad_nonneg {a b c x y : ℝ} (ha : 0 < a) (h : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * x ^ 2 - b * x * y + c * y ^ 2 := by
  refine nonneg_of_mul_nonneg_right (a := 4 * a) ?_ (by positivity)
  linarith [sq_nonneg (2 * a * x - b * y), mul_nonneg (sub_nonneg.mpr h) (sq_nonneg y)]

private theorem far_pos (h : Bet g s p q d) {A i : ℝ} (hi : i ≤ 1) (hA : 0 ≤ A) :
    0 ≤ 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d)) +
      2 * (2 * g - 1) * A ^ 2 - 2 * g * (A * d ^ 2 * winDrag s q d) -
        3 / 17 * (4 * g * A ^ 2 - 4 * (A * d) + d ^ 2 * i) -
          7 / 108 * (d ^ 2 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2)) - A ^ 2 / 108 := by
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hg : 0 < g := one_pos.trans_le h.gain
  have h1 : 17 / 18 * q ^ 4 ≤ 6 / 5 - 3 / 17 -
      g * (p * winDrag s q d + q * loseDrag s p d) -
        7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2) := by
    linarith [h.mix_le' h.gain_stake, h.diff_sq_le', poly_far h.p_nonneg hq h.add]
  have h2 : (2 * g * (d * winDrag s q d)) ^ 2 ≤ 4 * (371 / 250 * g) * (17 / 18 * q ^ 4) := by
    have h3 : 0 ≤ q ^ 3 * d := by positivity
    have h4 : g * s * (q ^ 3 * d) ≤ 14 / 5 * q ^ 4 := by
      linarith [mul_le_mul_of_nonneg_left h.d_le (pow_nonneg hq 3),
        mul_le_mul_of_nonneg_right h.gain_stake h3]
    have h7 : 0 ≤ g * q ^ 4 := by positivity
    linarith [mul_le_mul_of_nonneg_left h.winDrag_sq_le (by positivity : 0 ≤ 4 * g ^ 2),
      mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ 2 * g)]
  linarith [quad_nonneg (x := A) (y := d) (by positivity : 0 < 371 / 250 * g) h2,
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg d), mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg d),
    mul_nonneg hA hd, mul_nonneg (sub_nonneg.mpr h.gain) (sq_nonneg A), sq_nonneg A]

private theorem far_neg (h : Bet g s p q d) {a i t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hgs : g * s ≤ 7 / 5 * (1 + t)) (hg : 1 + t ≤ g) (hi : i ≤ 1 - t / 2) (ha : 0 ≤ a) :
    0 ≤ 1 / 5 * (d + a) ^ 2 + d ^ 2 * (1 - g * (p * winDrag s q d + q * loseDrag s p d)) +
      2 * (2 * g - 1) * a ^ 2 - 2 * g * (a * d ^ 2 * loseDrag s p d) -
        3 / 17 * (4 * g * a ^ 2 + 4 * (a * d) + d ^ 2 * i) -
          7 / 108 * (d ^ 2 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2)) - a ^ 2 / 108 := by
  have hq := h.q_nonneg
  have ht0 := ht.1
  have h1 : 103 / 200 - 37 / 100 * t ≤ 6 / 5 - 3 / 17 * (1 - t / 2) -
      g * (p * winDrag s q d + q * loseDrag s p d) -
        7 / 108 * (d ^ 2 * (winDrag s q d - loseDrag s p d) ^ 2) := by
    have h2 : p * q + 28 / 13 * (p ^ 3 * q ^ 2) ≤ 13 / 40 := by
      linarith [poly_mix h.p_nonneg hq h.add zero_le_one le_rfl]
    have h3 : q ^ 4 ≤ 1 := pow_le_one₀ hq (by linarith [h.add, h.p_nonneg])
    linarith [h.mix_le' hgs, h.diff_sq_le',
      mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 7 / 5 * (1 + t))]
  have h2 : 2 * g * (d * loseDrag s p d) ≤ 63 / 100 * (1 + t) := by
    linarith [mul_le_mul_of_nonneg_left h.mul_loseDrag_le (by linarith : 0 ≤ 2 * g)]
  linarith [quad_nonneg (a := 37 / 25 + 82 / 25 * t) (b := 47 / 50 + 63 / 100 * t)
      (c := 103 / 200 - 37 / 100 * t) (x := a) (y := d) (by positivity) (by
        nlinarith [mul_nonneg ht0 (sub_nonneg.mpr ht.2)]),
    mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg d), mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg d),
    mul_nonneg ha h.d_nonneg, mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg a), sq_nonneg a,
    mul_nonneg (sub_nonneg.mpr h2) (mul_nonneg ha h.d_nonneg), mul_nonneg ht0 (sq_nonneg a)]

end Bet

/-! ### All of the range of `κ` -/

/-- A concave quadratic that is not negative at `1` and at `v` is not negative between them. -/
private theorem concave_between {a b c x v : ℝ} (ha : 0 ≤ a) (h1 : 0 ≤ b - a + c)
    (hv : 0 ≤ b * v - a * v ^ 2 + c) (hx : 1 ≤ x ∧ x ≤ v) : 0 ≤ b * x - a * x ^ 2 + c := by
  rcases (hx.1.trans hx.2).eq_or_lt with h0 | h0
  · obtain rfl : x = 1 := by linarith [hx.1, hx.2]
    linarith
  · refine nonneg_of_mul_nonneg_right (a := v - 1) ?_ (by linarith)
    linarith [mul_nonneg (sub_nonneg.mpr hx.2) h1, mul_nonneg (sub_nonneg.mpr hx.1) hv,
      mul_nonneg ha (mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2))
        (sub_nonneg.mpr h0.le))]

/-- The stakes in use, seen from the gain: `t` is `g - 1`, but at most `1`. -/
private theorem stake_bounds (hs0 : 0 ≤ s) (hcase : g ≤ 2 ∧ s = 7 / 5 ∨ 2 ≤ g ∧ g * s = 14 / 5)
    (hg : 1 ≤ g) {i : ℝ} (hi : g * i = 1) (hi0 : 0 < i) :
    s ≤ 7 / 5 ∧ ∃ t, (0 ≤ t ∧ t ≤ 1) ∧ g * s ≤ 7 / 5 * (1 + t) ∧ 1 + t ≤ g ∧ i ≤ 1 - t / 2 := by
  rcases hcase with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨h2.le, g - 1, ⟨by linarith, by linarith⟩, by rw [h2]; linarith, by linarith, ?_⟩
    linarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr hg) (sub_nonneg.mpr h1)) hi0.le,
      congrArg (g * ·) hi]
  · exact ⟨by linarith [mul_le_mul_of_nonneg_right h1 hs0], 1, ⟨by norm_num, le_rfl⟩, by linarith,
      by linarith, by linarith [mul_le_mul_of_nonneg_right h1 hi0.le]⟩

/-- What is left of one round when the squared errors are paid for, without the noise. The first
part is for the average. The second also pays for the spread between the two answers. -/
private theorem left_over (h : Bet g s p q d) {A i κ t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hgs : g * s ≤ 7 / 5 * (1 + t)) (hgt : 1 + t ≤ g) (hit : i ≤ 1 - t / 2) (hi : g * i = 1)
    (hi0 : 0 < i) (hA : -p ≤ A ∧ A ≤ q) (hκ : 1 ≤ κ ∧ κ ≤ 2 * g) :
    let X := g * (p * winDrag s q d + q * loseDrag s p d)
    let Δ := winDrag s q d - loseDrag s p d
    0 ≤ 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - X) + 2 * (κ - 1) * A ^ 2 - κ * (A * d ^ 2 * Δ) -
        1 / 8 * ((κ * A - d) ^ 2 * i) ∧
      0 ≤ 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - X) + 2 * (κ - 1) * A ^ 2 - κ * (A * d ^ 2 * Δ) -
        3 / 17 * ((κ * A - d) ^ 2 * i) + 7 / 27 * (A * d ^ 2 * Δ) -
          7 / 108 * (d ^ 2 * (d ^ 2 * Δ ^ 2)) - A ^ 2 / 108 := by
  intro X Δ
  have hg0 : 0 < g := one_pos.trans_le h.gain
  have hq := h.q_nonneg
  have hd := h.d_nonneg
  have hi1 : i ≤ 1 := by linarith [ht.1]
  have hsq : 0 ≤ (d - A) ^ 2 * (1 - i) := mul_nonneg (sq_nonneg _) (by linarith)
  have hfar : (2 * g * A - d) ^ 2 * i = 4 * g * A ^ 2 - 4 * (A * d) + d ^ 2 * i := by
    linear_combination (4 * g * A ^ 2 - 4 * A * d) * hi
  have hfar0 : 0 ≤ (2 * g * A - d) ^ 2 * i := by positivity
  have hΔ2 : 0 ≤ d ^ 2 * (d ^ 2 * Δ ^ 2) := by positivity
  -- At `κ = 1`.
  have hnear : 0 ≤ 3 / 40 * (d - A) ^ 2 + d ^ 2 * (1 - X) - A * d ^ 2 * Δ ∧
      0 ≤ (1 / 5 - 3 / 17 * i) * (d - A) ^ 2 - A ^ 2 / 108 + d ^ 2 * (1 - X) -
        20 / 27 * (A * d ^ 2 * Δ) - 7 / 108 * (d ^ 2 * (d ^ 2 * Δ ^ 2)) := by
    rcases le_total 0 A with hA0 | hA0
    · rcases hq.eq_or_lt with h0 | hq0
      · obtain rfl : d = 0 := by linarith [h.d_le]
        obtain rfl : A = 0 := by linarith [hA.2]
        norm_num
      have hy : 0 ≤ d / q ∧ d / q ≤ 1 := ⟨by positivity, (div_le_one hq0).mpr h.d_le⟩
      have hz : 0 ≤ A / q ∧ A / q ≤ 1 := ⟨by positivity, (div_le_one hq0).mpr hA.2⟩
      have h1 := mul_nonneg (sq_nonneg q)
        (h.near_pos_mean (mul_div_cancel₀ d hq0.ne').symm hy hz)
      have h2 := mul_nonneg (sq_nonneg q)
        (h.near_pos_tail (mul_div_cancel₀ d hq0.ne').symm hy hz)
      constructor
      · refine h1.trans (le_of_eq ?_)
        simp only [X, Δ]
        field_simp
        ring
      · have h3 : q ^ 2 * (2 / 85 * (d / q - A / q) ^ 2 - (A / q) ^ 2 / 108 + (d / q) ^ 2 * (1 - X -
            20 / 27 * (A / q) * (q * Δ) - 7 / 108 * (d ^ 2 * Δ ^ 2))) = 2 / 85 * (d - A) ^ 2 -
              A ^ 2 / 108 + d ^ 2 * (1 - X) - 20 / 27 * (A * d ^ 2 * Δ) -
                7 / 108 * (d ^ 2 * (d ^ 2 * Δ ^ 2)) := by
          field_simp
          ring
        linarith [h2.trans h3.le]
    · have ha : 0 ≤ -A ∧ -A ≤ p := ⟨by linarith, by linarith [hA.1]⟩
      have h1 := h.near_neg_mean ha
      have h2 := h.near_neg_tail (e := 1 / 5 - 3 / 17 * i) ht hgs (by linarith) ha
      simp only [X, Δ]
      constructor <;> linarith
  -- At `κ = 2 * g`.
  have hend : 0 ≤ 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - X) + 2 * (2 * g - 1) * A ^ 2 -
      2 * g * max 0 (A * d ^ 2 * Δ) - 3 / 17 * ((2 * g * A - d) ^ 2 * i) -
        7 / 108 * (d ^ 2 * (d ^ 2 * Δ ^ 2)) - A ^ 2 / 108 := by
    rw [hfar]
    have hW := h.winDrag_nonneg
    have hL := h.loseDrag_nonneg
    rcases le_total 0 A with hA0 | hA0
    · have h1 : max 0 (A * d ^ 2 * Δ) ≤ A * d ^ 2 * winDrag s q d := max_le (by positivity)
        (mul_le_mul_of_nonneg_left (by simp only [Δ]; linarith) (by positivity))
      linarith [h.far_pos hi1 hA0, mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * g)]
    · have h3 : 0 ≤ -A * d ^ 2 := mul_nonneg (by linarith) (sq_nonneg d)
      have h1 : max 0 (A * d ^ 2 * Δ) ≤ -A * d ^ 2 * loseDrag s p d := max_le (by positivity) (by
        simp only [Δ]
        linarith [mul_nonneg h3 hW])
      linarith [h.far_neg ht hgs hgt hit (by linarith : 0 ≤ -A),
        mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * g)]
  have hm0 := le_max_left 0 (A * d ^ 2 * Δ)
  have hm1 := mul_le_mul_of_nonneg_left (le_max_right 0 (A * d ^ 2 * Δ)) (by positivity : 0 ≤ 2 * g)
  have hm2 := mul_le_mul_of_nonneg_left (le_max_right 0 (A * d ^ 2 * Δ))
    (by linarith [h.gain] : 0 ≤ 2 * g - 7 / 27)
  have hA2 := sq_nonneg A
  constructor
  · linarith [concave_between (a := 1 / 8 * (A ^ 2 * i)) (x := κ) (v := 2 * g)
      (b := 2 * A ^ 2 - A * d ^ 2 * Δ + 1 / 4 * (A * d * i))
      (c := 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - X) - 2 * A ^ 2 - 1 / 8 * (d ^ 2 * i))
      (by positivity) (by linarith [hnear.1]) (by linarith) hκ]
  · linarith [concave_between (a := 3 / 17 * (A ^ 2 * i)) (x := κ) (v := 2 * g)
      (b := 2 * A ^ 2 - A * d ^ 2 * Δ + 6 / 17 * (A * d * i))
      (c := 1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - X) - 2 * A ^ 2 - 3 / 17 * (d ^ 2 * i) +
        7 / 27 * (A * d ^ 2 * Δ) - 7 / 108 * (d ^ 2 * (d ^ 2 * Δ ^ 2)) - A ^ 2 / 108)
      (by positivity) (by linarith [hnear.2]) (by linarith) hκ]

/-! ### One round -/

/-- One round for a tracker above the forecast. Here `v₁` and `v₀` are what the two answers bring,
with the logarithms replaced by their second order. -/
private theorem drift (h : Bet g s p q d) {a i κ A B ρ v₁ v₀ t : ℝ} (ht : 0 ≤ t ∧ t ≤ 1)
    (hgs : g * s ≤ 7 / 5 * (1 + t)) (hgt : 1 + t ≤ g) (hit : i ≤ 1 - t / 2) (hi : g * i = 1)
    (hi0 : 0 < i) (ha : 0 < a ∧ a ≤ 1 / 8) (hdef : d = A + B) (hA : -p ≤ A ∧ A ≤ q)
    (hκ : 1 ≤ κ ∧ κ ≤ 2 * g) (hρ : ρ = p + κ * A * i)
    (hv₁ : v₁ = 2 * g * A * q + 2 * B * d - g * d ^ 2 * winDrag s q d - a * g * (q - d * i) ^ 2)
    (hv₀ : v₀ = -(2 * g * A * p) + 2 * B * d - g * d ^ 2 * loseDrag s p d -
      a * g * (p + d * i) ^ 2) :
    A ^ 2 + 4 / 5 * B ^ 2 - a * g / 4 ≤ ρ * v₁ + (1 - ρ) * v₀ ∧
      3 / 4 * A ^ 2 + 4 / 5 * B ^ 2 - a * g / 4 ≤
        ρ * v₁ + (1 - ρ) * v₀ - 7 / 120 * (i * (v₁ - v₀)) ^ 2 := by
  have hg0 : 0 < g := one_pos.trans_le h.gain
  obtain ⟨h1, h2⟩ := left_over h ht hgs hgt hit hi hi0 hA hκ
  have hq := h.add
  set W := winDrag s q d
  set L := loseDrag s p d
  obtain rfl : B = d - A := by linarith
  obtain rfl : q = 1 - p := by linarith
  set v := (κ * A - d) * i with hv
  set n := 1 / 2 - ρ with hn
  have hvi : (κ * A - d) ^ 2 * i = g * v ^ 2 := by
    rw [hv]
    linear_combination (-((κ * A - d) ^ 2 * i)) * hi
  have hmean : ρ * v₁ + (1 - ρ) * v₀ - A ^ 2 - 4 / 5 * (d - A) ^ 2 + a * g / 4 =
      1 / 5 * (d - A) ^ 2 + d ^ 2 * (1 - g * (p * W + (1 - p) * L)) + 2 * (κ - 1) * A ^ 2 -
        κ * (A * d ^ 2 * (W - L)) + a * g * (n ^ 2 - v ^ 2) := by
    rw [hv₁, hv₀, hn, hv, hρ]
    linear_combination (2 * κ * A ^ 2 - κ * A * d ^ 2 * (W - L)) * hi
  have hdiff : i * (v₁ - v₀) = 2 * A - d ^ 2 * (W - L) - 2 * a * (n + v) := by
    rw [hv₁, hv₀, hn, hv, hρ]
    linear_combination (2 * A - d ^ 2 * (W - L) - a * (1 - 2 * p - 2 * d * i)) * hi
  rw [hvi] at h1 h2
  have hgv := mul_nonneg (sub_nonneg.mpr ha.2) (by positivity : 0 ≤ g * v ^ 2)
  constructor
  · linarith [mul_nonneg ha.1.le (by positivity : 0 ≤ g * n ^ 2)]
  · have h3 : ∀ x y : ℝ, (x - y) ^ 2 ≤ 10 / 9 * x ^ 2 + 10 * y ^ 2 := fun x y => by
      linarith [sq_nonneg (x + 9 * y)]
    have h4 : a ^ 2 * (n + v) ^ 2 ≤ 1 / 8 * a * g * (n + v) ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      linarith [mul_le_mul_of_nonneg_left ha.2 ha.1.le, mul_le_mul_of_nonneg_left h.gain ha.1.le]
    have h5 : 0 ≤ a * (g * (17 / 24 * (n - 7 / 17 * v) ^ 2)) := by
      have := ha.1
      positivity
    rw [hdiff]
    linarith [h3 (2 * A - d ^ 2 * (W - L)) (2 * a * (n + v))]

private theorem win_log (hs0 : 0 < s) (hg : 0 ≤ g) (hq : 0 ≤ q) (hd0 : 0 ≤ d) :
    2 * g * (d * q) - g * d ^ 2 * winDrag s q d ≤ 2 * g / s * Real.log (1 + s * (d * q)) := by
  have ht : 0 ≤ s * (d * q) := by positivity
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left (Real.le_log_one_add_of_nonneg ht)
    (by positivity : 0 ≤ 2 * g / s))
  have : 2 + s * (d * q) ≠ 0 := by positivity
  have : s * (d * q) + 2 ≠ 0 := by positivity
  unfold winDrag
  field_simp
  ring

private theorem lose_log (hs : 0 < s ∧ s ≤ 7 / 5) (hg : 0 ≤ g) (hp : 0 ≤ p) (hd0 : 0 ≤ d)
    (hdp : d * p ≤ 1 / 4) :
    -(2 * g * (d * p)) - g * d ^ 2 * loseDrag s p d ≤ 2 * g / s * Real.log (1 - s * (d * p)) := by
  have hs0 := hs.1
  set y := s * (d * p) with hy
  have hy0 : 0 ≤ y := by positivity
  have hy1 : y ≤ 7 / 20 := by
    linarith [mul_le_mul hs.2 hdp (by positivity) (by norm_num)]
  have hpos : 0 < 1 - y := by linarith
  have h1 : -y - y ^ 2 / 2 * (1 + 20 / 13 * y) ≤ Real.log (1 - y) := by
    have h2 := Real.self_le_sinh_iff.mpr (neg_nonneg.mpr (Real.log_nonpos hpos.le (by linarith)))
    rw [Real.sinh_neg, Real.sinh_log hpos] at h2
    have h3 : (1 - y - (1 - y)⁻¹) / 2 = -y - y ^ 2 / (2 * (1 - y)) := by
      field_simp
      ring
    have h4 : y ^ 2 / (2 * (1 - y)) ≤ y ^ 2 / 2 * (1 + 20 / 13 * y) := by
      rw [div_le_iff₀ (by linarith)]
      linarith [mul_nonneg (mul_nonneg (sq_nonneg y) hy0) (sub_nonneg.mpr hy1)]
    linarith
  refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * g / s))
  unfold loseDrag
  rw [← hy, hy]
  field_simp

/-- **Bets and Moves Pay for Errors**: one round, for a forecast `p`, a tracker at `x`, a value `u`
and a chance `ρ` of a yes. For each answer `b`, `v₁` or `v₀` is a lower bound for the logarithm of
what the bet leaves, times `2 * g / s`, plus the fall of the squared error of the tracker, times
`g / a`. Their mean covers the squared error of the forecast and `4 / 5` of that of the tracker, up
to the noise `a * g / 4`. If only `3 / 4` of the forecast's squared error is to be covered, enough
is left for the spread between the answers. -/
theorem bets_and_moves {a κ p x u ρ : ℝ} (hs0 : 0 < s)
    (hcase : g ≤ 2 ∧ s = 7 / 5 ∨ 2 ≤ g ∧ g * s = 14 / 5) (hg : 1 ≤ g) (ha : 0 < a ∧ a ≤ 1 / 8)
    (hp : 0 ≤ p ∧ p ≤ 1) (hx : 0 ≤ x ∧ x ≤ 1) (hu : 0 ≤ u ∧ u ≤ 1) (hκ : 1 ≤ κ ∧ κ ≤ 2 * g)
    (hρ : ρ - p = κ * (u - p) / g) :
    ∃ v₁ v₀ : ℝ, v₁ ≤ 2 * g / s * Real.log (1 + s * ((x - p) * (1 - p))) -
        2 * g * (x - u) * (1 - p - (x - p) / g) - a * g * (1 - p - (x - p) / g) ^ 2 ∧
      v₀ ≤ 2 * g / s * Real.log (1 + s * ((x - p) * (0 - p))) -
        2 * g * (x - u) * (0 - p - (x - p) / g) - a * g * (0 - p - (x - p) / g) ^ 2 ∧
      (u - p) ^ 2 + 4 / 5 * (x - u) ^ 2 - a * g / 4 ≤ ρ * v₁ + (1 - ρ) * v₀ ∧
      3 / 4 * (u - p) ^ 2 + 4 / 5 * (x - u) ^ 2 - a * g / 4 ≤
        ρ * v₁ + (1 - ρ) * v₀ - 7 / 120 * (1 / g * (v₁ - v₀)) ^ 2 := by
  have hg0 : 0 < g := one_pos.trans_le hg
  have hi : g * (1 / g) = 1 := mul_one_div_cancel hg0.ne'
  have hi0 : 0 < 1 / g := one_div_pos.mpr hg0
  have hq : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  obtain ⟨hs, t, ht, hgs, hgt, hit⟩ := stake_bounds hs0.le hcase hg hi hi0
  have hgs' : g * s ≤ 14 / 5 := by linarith [ht.2]
  rcases le_total p x with h | h
  · have hd0 : 0 ≤ x - p := sub_nonneg.mpr h
    obtain ⟨h1, h2⟩ := drift (d := x - p) (q := 1 - p) (A := u - p) (B := x - u)
      ⟨hg, ⟨hs0.le, hs⟩, hgs', hp.1, hq, by ring, hd0, by linarith [hx.2]⟩ ht hgs hgt hit hi hi0
      ha (by ring) ⟨by linarith [hu.1], by linarith [hu.2]⟩ hκ (ρ := ρ)
      (by linear_combination hρ) rfl rfl
    refine ⟨_, _, ?_, ?_, h1, h2⟩
    · linear_combination win_log (g := g) (q := 1 - p) hs0 hg0.le hq hd0 -
        2 * (x - u) * (x - p) * hi
    · have h3 := lose_log (g := g) ⟨hs0, hs⟩ hg0.le hp.1 hd0 (by
        linarith [sq_nonneg (2 * p - 1), mul_le_mul_of_nonneg_right hx.2 hp.1])
      rw [show 1 + s * ((x - p) * (0 - p)) = 1 - s * ((x - p) * p) by ring]
      linear_combination h3 - 2 * (x - u) * (x - p) * hi
  · -- The mirror image: `1 - p`, `1 - x`, `1 - u` and `1 - ρ`.
    have hd0 : 0 ≤ p - x := sub_nonneg.mpr h
    obtain ⟨v₀, hv₀⟩ : ∃ v, v = 2 * g * (p - u) * p + 2 * (u - x) * (p - x) -
      g * (p - x) ^ 2 * winDrag s p (p - x) - a * g * (p - (p - x) * (1 / g)) ^ 2 := ⟨_, rfl⟩
    obtain ⟨v₁, hv₁⟩ : ∃ v, v = -(2 * g * (p - u) * (1 - p)) + 2 * (u - x) * (p - x) -
      g * (p - x) ^ 2 * loseDrag s (1 - p) (p - x) - a * g * (1 - p + (p - x) * (1 / g)) ^ 2 :=
      ⟨_, rfl⟩
    obtain ⟨h1, h2⟩ := drift (d := p - x) (p := 1 - p) (q := p) (A := p - u) (B := u - x)
      ⟨hg, ⟨hs0.le, hs⟩, hgs', hq, hp.1, by ring, hd0, by linarith [hx.1]⟩ ht hgs hgt hit hi hi0
      ha (by ring) ⟨by linarith [hu.2], by linarith [hu.1]⟩ hκ (ρ := 1 - ρ)
      (by linear_combination -hρ) hv₀ hv₁
    refine ⟨v₁, v₀, ?_, ?_, by linarith, by linarith⟩
    · have h3 := lose_log (g := g) (p := 1 - p) ⟨hs0, hs⟩ hg0.le hq hd0 (by
        linarith [sq_nonneg (2 * p - 1), mul_nonneg hx.1 hq])
      rw [show 1 + s * ((x - p) * (1 - p)) = 1 - s * ((p - x) * (1 - p)) by ring, hv₁]
      linear_combination h3 - 2 * (x - u) * (x - p) * hi
    · have h3 := win_log (g := g) (q := p) hs0 hg0.le hp.1 hd0
      rw [show 1 + s * ((x - p) * (0 - p)) = 1 + s * ((p - x) * p) by ring, hv₀]
      linear_combination h3 - 2 * (x - u) * (x - p) * hi

end Core

end Rati.Values.TrackerMarket
