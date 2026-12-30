/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Probability.Distributions.Beta
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The odds between two points come from the record

Two points of a dial have probability zero. A record that closes in on them compares the
probabilities of small cells around each.

* `cell_odds`: the limiting odds are the ratio of the prior densities times the limiting ratio of
  the cell widths.
* `any_odds`: so any positive odds can be reached.
* `toss_clock`, `head_clock`, `head_clock_odds`: with a uniform prior on the bias of a coin,
  counting heads in a fixed number of tosses gives `1/3` and `2/3` equal odds, and counting tosses
  until a fixed number of heads gives odds tending to `1/4`.
* `clock_speed_odds`: a clock that every toss moves forward, by an amount that depends on the
  result, gives odds proportional to its speed.

See `docs/threads/PROBABILITY_ZERO.md`.
-/

namespace Rati.Math.NullRecords

open Filter Topology MeasureTheory

/-- The average of a continuous density over shrinking cells around `p` tends to its value. -/
theorem average_tendsto {f : ℝ → ℝ} (hf : Continuous f) {p : ℝ} {l w : ℕ → ℝ}
    (hw : ∀ k, 0 < w k) (hw0 : Tendsto w atTop (𝓝 0)) (hl : ∀ k, l k ≤ p)
    (hr : ∀ k, p ≤ l k + w k) :
    Tendsto (fun k => (∫ x in l k..l k + w k, f x) / w k) atTop (𝓝 (f p)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hfδ⟩ := Metric.continuousAt_iff.mp hf.continuousAt (ε / 2) (half_pos hε)
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hw0) δ hδ
  refine ⟨K, fun k hk => ?_⟩
  have hwk := hw k
  have hd : w k < δ := by simpa [Real.dist_eq, abs_of_pos hwk] using hK k hk
  have hb : ‖∫ x in l k..l k + w k, (f x - f p)‖ ≤ ε / 2 * |l k + w k - l k| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => ?_
    rw [Set.uIoc_of_le (by linarith)] at hx
    have : dist x p < δ := by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hx.1, hx.2, hl k, hr k]
    exact (hfδ this).le
  rw [intervalIntegral.integral_sub (hf.intervalIntegrable _ _) (by simp),
    intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, abs_of_pos hwk,
    Real.norm_eq_abs] at hb
  rw [Real.dist_eq]
  have : (∫ x in l k..l k + w k, f x) / w k - f p =
      ((∫ x in l k..l k + w k, f x) - w k * f p) / w k := by field_simp
  rw [this, abs_div, abs_of_pos hwk, div_lt_iff₀ hwk]
  nlinarith

/-- **The record supplies the ruler.** Cells of widths `v k` and `w k` close in on `p` and `q`. If
the ratio of the widths tends to `r`, the odds of `p` against `q` tend to `r` times the ratio of
the prior densities. -/
theorem cell_odds {f : ℝ → ℝ} (hf : Continuous f) {p q r : ℝ} (hq : f q ≠ 0) {l v m w : ℕ → ℝ}
    (hv : ∀ k, 0 < v k) (hv0 : Tendsto v atTop (𝓝 0)) (hl : ∀ k, l k ≤ p ∧ p ≤ l k + v k)
    (hw : ∀ k, 0 < w k) (hw0 : Tendsto w atTop (𝓝 0)) (hm : ∀ k, m k ≤ q ∧ q ≤ m k + w k)
    (hr : Tendsto (fun k => v k / w k) atTop (𝓝 r)) :
    Tendsto (fun k => (∫ x in l k..l k + v k, f x) / ∫ x in m k..m k + w k, f x) atTop
      (𝓝 (r * (f p / f q))) := by
  have hp' := average_tendsto hf hv hv0 (fun k => (hl k).1) fun k => (hl k).2
  have hq' := average_tendsto hf hw hw0 (fun k => (hm k).1) fun k => (hm k).2
  refine (hr.mul (hp'.div hq' hq)).congr fun k => ?_
  have := (hv k).ne'
  have := (hw k).ne'
  simp only [Pi.div_apply]
  field_simp

/-- Cells around two points of a dial can be chosen to give any positive odds. -/
theorem any_odds {f : ℝ → ℝ} (hf : Continuous f) {p q : ℝ} (hp : 0 < f p) (hq : 0 < f q) {c : ℝ}
    (hc : 0 < c) : ∃ v w : ℕ → ℝ, (∀ k, 0 < v k) ∧ (∀ k, 0 < w k) ∧ Tendsto v atTop (𝓝 0) ∧
      Tendsto w atTop (𝓝 0) ∧
      Tendsto (fun k => (∫ x in p..p + v k, f x) / ∫ x in q..q + w k, f x) atTop (𝓝 c) := by
  have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have hc' : 0 < c * (f q / f p) := by positivity
  have hv0 : Tendsto (fun k : ℕ => c * (f q / f p) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
    simpa using h0.const_mul (c * (f q / f p))
  refine ⟨_, _, fun k => by positivity, fun k => by positivity, hv0, h0, ?_⟩
  have := cell_odds hf hq.ne' (p := p) (q := q) (l := fun _ => p) (m := fun _ => q)
    (r := c * (f q / f p)) (fun k => by positivity) hv0 (fun k => ⟨le_rfl, by
      have : 0 < c * (f q / f p) * (1 / ((k : ℝ) + 1)) := by positivity
      linarith⟩) (fun k => by positivity) h0 (fun k => ⟨le_rfl, by
      have : 0 < 1 / ((k : ℝ) + 1) := by positivity
      linarith⟩) (tendsto_const_nhds.congr fun k => by field_simp)
  convert this using 2
  field_simp

/-! ### Two clocks for the same coin -/

/-- The moments of a uniformly distributed bias. -/
theorem uniform_moment (h t : ℕ) :
    ((h + t).choose h : ℝ) * ∫ p in (0 : ℝ)..1, p ^ h * (1 - p) ^ t = 1 / ((h : ℝ) + t + 1) := by
  induction t generalizing h with
  | zero => simp [integral_pow]
  | succ t ih =>
    have ibp : ((h : ℝ) + 1) * ∫ p in (0 : ℝ)..1, p ^ h * (1 - p) ^ (t + 1) =
        ((t : ℝ) + 1) * ∫ p in (0 : ℝ)..1, p ^ (h + 1) * (1 - p) ^ t := by
      have hd : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun p : ℝ => p ^ (h + 1) * (1 - p) ^ (t + 1))
          (((h : ℝ) + 1) * (x ^ h * (1 - x) ^ (t + 1)) -
            ((t : ℝ) + 1) * (x ^ (h + 1) * (1 - x) ^ t)) x := by
        intro x _
        have h2 : HasDerivAt (fun p : ℝ => 1 - p) (-1) x := (hasDerivAt_id x).const_sub 1
        have h1 : HasDerivAt (fun p : ℝ => p ^ (h + 1) * (1 - p) ^ (t + 1)) _ x :=
          (hasDerivAt_pow (h + 1) x).mul (h2.pow (t + 1))
        refine h1.congr_deriv ?_
        simp
        ring
      have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) _ _)
      rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul] at this
      simp at this
      linarith
    have hc : ((h + (t + 1)).choose h : ℝ) * (t + 1) = ((h + 1 + t).choose (h + 1) : ℝ) * (h + 1) := by
      have := Nat.choose_succ_right_eq (h + (t + 1)) h
      rw [show h + (t + 1) - h = t + 1 by omega] at this
      rw [show h + 1 + t = h + (t + 1) by omega]
      exact_mod_cast this.symm
    have := ih (h + 1)
    have hh : (h : ℝ) + 1 ≠ 0 := by positivity
    have e : ∫ p in (0 : ℝ)..1, p ^ h * (1 - p) ^ (t + 1) =
        ((t : ℝ) + 1) / (h + 1) * ∫ p in (0 : ℝ)..1, p ^ (h + 1) * (1 - p) ^ t := by
      field_simp; linarith
    rw [e, ← mul_assoc, mul_div_assoc', hc, mul_div_cancel_right₀ _ hh, this]
    push_cast
    ring

/-- The probability of seeing `h` heads in `n` tosses, for a uniformly distributed bias. -/
noncomputable def tossClock (n h : ℕ) : ℝ :=
  ∫ p in (0 : ℝ)..1, (n.choose h : ℝ) * (p ^ h * (1 - p) ^ (n - h))

/-- The probability that head number `h` arrives at toss `n`, for a uniformly distributed bias. The
earlier `h - 1` heads can fall anywhere in the first `n - 1` tosses. -/
noncomputable def headClock (n h : ℕ) : ℝ :=
  ∫ p in (0 : ℝ)..1, ((n - 1).choose (h - 1) : ℝ) * (p ^ h * (1 - p) ^ (n - h))

theorem toss_clock {n h : ℕ} (hn : h ≤ n) : tossClock n h = 1 / ((n : ℝ) + 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [tossClock, intervalIntegral.integral_const_mul, Nat.add_sub_cancel_left, uniform_moment]
  push_cast; ring

theorem head_clock {n h : ℕ} (h0 : 0 < h) (hn : h ≤ n) :
    headClock n h = (h : ℝ) / (n * (n + 1)) := by
  have hc : ((n - 1).choose (h - 1) : ℝ) = h / n * n.choose h := by
    have := Nat.add_one_mul_choose_eq (n - 1) (h - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_add_cancel (by omega : 1 ≤ h)] at this
    have h' : (n : ℝ) * (n - 1).choose (h - 1) = n.choose h * h := by exact_mod_cast this
    have : (n : ℝ) ≠ 0 := by have : 0 < n := by omega
                             positivity
    field_simp
    linarith
  have := toss_clock hn
  rw [tossClock, intervalIntegral.integral_const_mul] at this
  rw [headClock, intervalIntegral.integral_const_mul, hc, mul_assoc, this, div_mul_div_comm, mul_one]

/-- Counting heads in `3 m` tosses: frequency `1/3` and frequency `2/3` have equal odds. -/
theorem toss_clock_odds (m : ℕ) : tossClock (3 * m) m / tossClock (3 * m) (2 * m) = 1 := by
  rw [toss_clock (by omega), toss_clock (by omega)]
  have : ((3 * m : ℕ) : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-- **Odds follow the speed of the clock.** Suppose heads and tails both move a clock forward, by
different amounts. It reaches a given time after `a * m` tosses along one frequency, and after
`b * m` tosses along another. As `m` grows, the odds tend to `b / a`, the ratio of the speeds. -/
theorem clock_speed_odds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {h h' : ℕ → ℕ}
    (hh : ∀ m, h m ≤ a * m) (hh' : ∀ m, h' m ≤ b * m) :
    Tendsto (fun m : ℕ => tossClock (a * m) (h m) / tossClock (b * m) (h' m)) atTop
      (𝓝 ((b : ℝ) / a)) := by
  have ha' : (0 : ℝ) < a := by exact_mod_cast ha
  have h0 : Tendsto (fun m : ℕ => 1 / (m : ℝ)) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h1 := (h0.const_add (b : ℝ)).div (h0.const_add (a : ℝ)) (by simpa using ha'.ne')
  simp only [add_zero] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [toss_clock (hh m), toss_clock (hh' m), Pi.div_apply]
  push_cast
  field_simp

/-- **The same two frequencies, with a different clock.** Counting tosses until head `2 m`: the
odds of frequency `1/3` against `2/3` tend to `1/4`. -/
theorem head_clock_odds :
    Tendsto (fun m : ℕ => headClock (6 * m) (2 * m) / headClock (3 * m) (2 * m)) atTop
      (𝓝 (1 / 4)) := by
  have h1 : Tendsto (fun m : ℕ => 1 / 4 * (1 + 1 / 6 * (1 / ((m : ℝ) + 1 / 6)))) atTop
      (𝓝 (1 / 4 * (1 + 1 / 6 * 0))) := by
    refine Tendsto.const_mul _ (tendsto_const_nhds.add (Tendsto.const_mul _ ?_))
    exact tendsto_const_nhds.div_atTop
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  rw [mul_zero, add_zero, mul_one] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [head_clock (by omega) (by omega), head_clock (by omega) (by omega)]
  have : (0 : ℝ) < m := by exact_mod_cast hm
  push_cast
  field_simp
  ring

end Rati.Math.NullRecords
