/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOptimum

/-!
# Scalar bounds for the unrestricted noisy-parity converse

We use four times the event probability and four times the score budget.
The logarithm comparisons below are exact. After clearing the rational
coefficients, monotonicity reduces each one to a comparison of rational powers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Converse
open Real

/-- Contribution from the complement of an event of probability x. -/
def F (x : ℝ) := negMulLog (1 - x)

/-- Lower bound on a side's entropy when each entry is at most (t + K)/2. -/
def middle (K t : ℝ) := binEntropy ((t + K) / 2) + binEntropy ((t - K) / 2)

/-- Four times the rare-label gain bound, with w = min t K. -/
def gain (K t w : ℝ) := t * log (4 * K) + 4 * F (t / 4) - F t - F w - F (t - w)

def slack (n : Noise) := log 2 - binEntropy n.p - n.target

theorem budget (n : Noise) : 4 * n.target ≤ 4 * log 2 / 3 := by
  unfold Noise.target
  linarith only [min_le_left (binEntropy n.p / 2) (log 2 - binEntropy n.p),
    min_le_right (binEntropy n.p / 2) (log 2 - binEntropy n.p)]

theorem budget_noise (n : Noise) : 4 * n.target ≤ 2 * binEntropy n.p := by
  have h : n.target ≤ binEntropy n.p / 2 := min_le_left _ _
  linarith

theorem slack_nonneg (n : Noise) : 0 ≤ slack n :=
  sub_nonneg.mpr (min_le_right _ _)

/-- An entry cap K and a threshold d for a given noise level. -/
structure Bounds (n : Noise) where
  K : ℝ
  d : ℝ
  cap : (1 - n.p) / 2 ≤ K
  kd : K ≤ d
  twice : d ≤ 2 * K
  small : d ≤ 0.6
  middle_lt : 4 * n.target < middle K d
  gain_K : gain K K K < 4 * slack n
  gain_d : gain K d K < 4 * slack n

theorem Bounds.pos {n : Noise} (b : Bounds n) : 0 < b.K := by
  linarith [b.cap, n.small]

private theorem certify {a b : ℝ} (x y m : ℝ) (hx : 0 < x) (ht : x < y)
    (hm : 0 < m) (he : log x - log y = m * (a - b)) : a < b := by
  have h := sub_neg.mpr (log_lt_log hx ht)
  rw [he] at h
  exact sub_neg.mp (neg_of_mul_neg_right h hm.le)

local macro "check_logs" : tactic =>
  `(tactic| (case hx => positivity
             case ht =>
               simp only [div_pow, ← mul_div_assoc, div_mul_eq_mul_div, div_div]
               repeat rw [div_lt_iff₀ (by positivity)]
               repeat rw [lt_div_iff₀ (by positivity)]
               norm_num
             case hm => norm_num
             case he =>
               conv_lhs => simp (disch := positivity) only [log_mul, log_pow]
               norm_num [middle, gain, F, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
               ring))

set_option exponentiation.threshold 2000

theorem entropy_cut : 2 * log 2 / 3 < binEntropy 0.18 := by
  apply certify (2 ^ 100 * (9 / 50) ^ 27 * (41 / 50) ^ 123) 1 150
  check_logs

theorem entropy_tail : 4 * log 2 / 3 < binEntropy (1 / 8) + binEntropy (1 / 4) := by
  apply certify (2 ^ 32 * (1 / 8) ^ 3 * (7 / 8) ^ 21 * (1 / 4) ^ 6 * (3 / 4) ^ 18) 1 24
  check_logs

private theorem low_middle : 2 * binEntropy 0.15 < middle 0.5 0.6 := by
  apply certify ((11 / 20) ^ 11 * (9 / 20) ^ 9 * (1 / 20) * (19 / 20) ^ 19)
    ((3 / 20) ^ 6 * (17 / 20) ^ 34) 20
  check_logs

private theorem low_K : gain 0.5 0.5 0.5 < 4 * (log 2 - 1.5 * binEntropy 0.15) := by
  apply certify ((1 / 2) ^ 10) (2 ^ 35 * (7 / 8) ^ 35 * (3 / 20) ^ 9 * (17 / 20) ^ 51) 10
  check_logs

private theorem low_d : gain 0.5 0.6 0.5 < 4 * (log 2 - 1.5 * binEntropy 0.15) := by
  apply certify ((2 / 5) ^ 4 * (1 / 2) ^ 5 * (9 / 10) ^ 9)
    (2 ^ 34 * (17 / 20) ^ 85 * (3 / 20) ^ 9) 10
  check_logs

private theorem mid_middle : 4 * log 2 / 3 < middle 0.425 0.6 := by
  apply certify (2 ^ 320 * (41 / 80) ^ 123 * (39 / 80) ^ 117 * (7 / 80) ^ 21 * (73 / 80) ^ 219)
    1 240
  check_logs

private theorem mid_K : gain 0.425 0.425 0.425 < 4 * (log 2 - 1.5 * binEntropy 0.17) := by
  apply certify ((17 / 10) ^ 85 * (23 / 40) ^ 230)
    ((143 / 160) ^ 715 * 2 ^ 800 * (17 / 100) ^ 204 * (83 / 100) ^ 996) 200
  check_logs

private theorem mid_d : gain 0.425 0.6 0.425 < 4 * (log 2 - 1.5 * binEntropy 0.17) := by
  apply certify ((17 / 10) ^ 120 * (2 / 5) ^ 80 * (23 / 40) ^ 115 * (33 / 40) ^ 165)
    ((17 / 20) ^ 680 * 2 ^ 800 * (17 / 100) ^ 204 * (83 / 100) ^ 996) 200
  check_logs

private theorem high_middle : 4 * log 2 / 3 < middle 0.415 0.55 := by
  apply certify (2 ^ 1600 * (193 / 400) ^ 579 * (207 / 400) ^ 621 *
    (27 / 400) ^ 81 * (373 / 400) ^ 1119)
    1 1200
  check_logs

private theorem high_K : gain 0.415 0.415 0.415 < 0 := by
  apply certify ((83 / 50) ^ 83 * (117 / 200) ^ 234) ((717 / 800) ^ 717) 200
  check_logs

private theorem high_d : gain 0.415 0.55 0.415 < 0 := by
  apply certify ((83 / 50) ^ 110 * (9 / 20) ^ 90 * (117 / 200) ^ 117 * (173 / 200) ^ 173)
    ((69 / 80) ^ 690) 200
  check_logs

theorem bounds (n : Noise) : Nonempty (Bounds n) := by
  have hp := budget_noise n
  by_cases lo : n.p < 0.15
  · have mono := binEntropy_strictMonoOn ⟨n.pos.le, by linarith⟩
      ⟨by norm_num, by norm_num⟩ lo
    refine ⟨⟨0.5, 0.6, by linarith [n.pos], by norm_num, by norm_num, le_rfl,
      by linarith [low_middle], ?_, ?_⟩⟩
    · unfold slack
      linarith [low_K]
    · unfold slack
      linarith [low_d]
  by_cases mid : n.p < 0.17
  · have mono := binEntropy_strictMonoOn ⟨n.pos.le, by linarith⟩
      ⟨by norm_num, by norm_num⟩ mid
    refine ⟨⟨0.425, 0.6, by linarith, by norm_num, by norm_num, le_rfl,
      (budget n).trans_lt mid_middle, ?_, ?_⟩⟩
    · unfold slack
      linarith [mid_K]
    · unfold slack
      linarith [mid_d]
  exact ⟨⟨0.415, 0.55, by linarith, by norm_num, by norm_num, by norm_num,
    (budget n).trans_lt high_middle, by linarith [high_K, slack_nonneg n],
    by linarith [high_d, slack_nonneg n]⟩⟩

end Rati.Condensation.NoisyParity.Converse

namespace Rati.Condensation.NoisyParity
open Real

/-- Seven terms of the logarithm series suffice after rescaling p by 8.
This estimate is only needed to locate the switch numerically. -/
private theorem enclose {y l u : ℝ} (x : ℝ) (hx : |x| < 1) (eq : (1 + x) / (1 - x) = y)
    (lo : l ≤ 2 * ((∑ i ∈ Finset.range 7, x ^ (2 * i + 1) / (2 * i + 1)) -
      |x| ^ 15 / (1 - x ^ 2)))
    (hi : 2 * ((∑ i ∈ Finset.range 7, x ^ (2 * i + 1) / (2 * i + 1)) +
      |x| ^ 15 / (1 - x ^ 2)) ≤ u) :
    l ≤ log y ∧ log y ≤ u := by
  have h := abs_le.mp (sum_range_sub_log_div_le hx 7)
  rw [eq] at h
  constructor <;> linarith

private theorem rescale {p : ℝ} (hp : 0 < p) :
    binEntropy p = p * (3 * log 2 - log (8 * p)) - (1 - p) * log (1 - p) := by
  rw [log_mul (by norm_num) hp.ne', show (8 : ℝ) = 2 ^ 3 by norm_num, log_pow,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog, negMulLog]
  norm_num
  ring

theorem crossover_bounds :
    binEntropy 0.17395 < 2 * log 2 / 3 ∧ 2 * log 2 / 3 < binEntropy 0.17396 := by
  have two : 0.693147 ≤ log 2 ∧ log 2 ≤ 0.693148 := by
    apply enclose (1 / 3) <;> norm_num [Finset.sum_range_succ]
  constructor
  · have a : 0.330454 ≤ log (8 * 0.17395) ∧ log (8 * 0.17395) ≤ 0.330455 := by
      apply enclose (979 / 5979) <;> norm_num [Finset.sum_range_succ]
    have b : -0.191100 ≤ log (1 - 0.17395) ∧ log (1 - 0.17395) ≤ -0.191099 := by
      apply enclose (-3479 / 36521) <;> norm_num [Finset.sum_range_succ]
    rw [rescale (by norm_num)]
    linarith
  · have a : 0.330511 ≤ log (8 * 0.17396) ∧ log (8 * 0.17396) ≤ 0.330512 := by
      apply enclose (612 / 3737) <;> norm_num [Finset.sum_range_succ]
    have b : -0.191113 ≤ log (1 - 0.17396) ∧ log (1 - 0.17396) ≤ -0.191112 := by
      apply enclose (-4349 / 45651) <;> norm_num [Finset.sum_range_succ]
    rw [rescale (by norm_num)]
    linarith

/-- The unique crossover in the physical noise range, with a rational enclosure. -/
theorem crossover :
    ∃ p ∈ Set.Ioo (0.17395 : ℝ) 0.17396, binEntropy p = 2 * log 2 / 3 ∧
      ∀ q ∈ Set.Icc (0 : ℝ) (1 / 2), binEntropy q = 2 * log 2 / 3 → q = p := by
  obtain ⟨p, hp, eq⟩ := intermediate_value_Ioo (by norm_num : (0.17395 : ℝ) ≤ 0.17396)
    binEntropy_continuous.continuousOn (show 2 * log 2 / 3 ∈ Set.Ioo _ _ from crossover_bounds)
  refine ⟨p, hp, eq, fun q hq h => binEntropy_strictMonoOn.injOn ?_ ?_ (h.trans eq.symm)⟩
  · simpa [one_div] using hq
  · exact ⟨by linarith [hp.1], by linarith [hp.2]⟩

end Rati.Condensation.NoisyParity
