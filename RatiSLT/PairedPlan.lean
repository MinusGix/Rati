/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PairedPanels
import RatiSLT.DilutedSigns

/-! # Choosing strictly decreasing scales in the presence of old data

At each block, decrease the central mismatch until the earlier
sample size and the requested comparison factor fit the error
bound. A count of order the inverse tenth power resolves the
two-scale estimate to order the fourth power.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open TwoReports Real
variable {d : ℝ} {N : ℕ → ℕ} {D : ℕ → ℝ}
variable {a b : ℕ → ℝ}
variable {L : ℕ → ℝ}

structure PairedPlan (L : ℕ → ℝ) (N : ℕ → ℕ) (D : ℕ → ℝ) : Prop where
  positive : ∀ n, 0 < D n
  small : ∀ n, D n ≤ 1 / 4
  decrease : ∀ n, 4 * D (n + 1) < D n
  balance : ∀ n, 14336 * (|L n| + 1) * D n ^ 2 < noiseScale (10 * census N n)
  counts : ∀ n, (N n : ℝ) * D n ^ 10 ∈ Icc (2 : ℝ) 3

def scaleCount (d : ℝ) := ⌈2 / d ^ 10⌉₊

theorem scaleCount_mem (hd : 0 < d) (hu : d ≤ 1) :
    (scaleCount d : ℝ) * d ^ 10 ∈ Icc (2 : ℝ) 3 := by
  have hs := pow_pos hd 10
  refine ⟨(div_le_iff₀ hs).mp (Nat.le_ceil _), ?_⟩
  have h := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one
    (by positivity : 0 ≤ 2 / d ^ 10)).le hs.le
  rw [add_mul, div_mul_cancel₀ _ hs.ne', one_mul] at h
  exact h.trans (by linarith only [pow_le_one₀ hd.le hu (n := 10)])

theorem paired_plan_exists (L : ℕ → ℝ) : ∃ N D, PairedPlan L N D := by
  let A := Ioi (0 : ℝ)
  have h (n k : ℕ) (v : A) : ∃ d : A, d.val ≤ 1 / 4 ∧ 4 * d.val < v.val ∧
      14336 * (|L n| + 1) * d.val ^ 2 < noiseScale (10 * k) := by
    have hv : 0 < v.val := v.property
    have he : 0 < noiseScale (10 * k) := noiseScale_pos (by positivity)
    obtain ⟨d, hd, hu⟩ := exists_between (show 0 < min (1 / 4 : ℝ)
      (min (v.val / 4) (noiseScale (10 * k) / (14336 * (|L n| + 1)))) by positivity)
    obtain ⟨h₁, h₂⟩ := lt_min_iff.mp hu
    obtain ⟨h₃, h₄⟩ := lt_min_iff.mp h₂
    refine ⟨⟨d, hd⟩, h₁.le, show 4 * d < v.val by linarith only [h₃], ?_⟩
    have hh : d ^ 2 ≤ d := pow_le_of_le_one hd.le (by linarith only [h₁]) (by decide)
    have ht := (lt_div_iff₀ (by positivity : 0 < 14336 * (|L n| + 1))).mp h₄
    rw [mul_comm d] at ht
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans_lt ht
  choose nextD hnext using h
  let state : ℕ → ℕ × A := Nat.rec (0, ⟨1, show (0 : ℝ) < 1 by norm_num⟩) fun n s =>
    let d := nextD n s.1 s.2
    (s.1 + scaleCount d.val, d)
  let D (n) := (nextD n (state n).1 (state n).2).val
  let N (n) := scaleCount (D n)
  have he (i) : census N i = (state i).1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [census_succ, ih]
  have hp (n) : 0 < D n := (nextD n (state n).1 (state n).2).property
  have hu (n) : D n ≤ 1 / 4 := (hnext n (state n).1 (state n).2).1
  refine ⟨N, D, hp, hu, fun n => ?_, fun n => ?_, fun n => ?_⟩
  · exact (hnext (n + 1) (state (n + 1)).1 (state (n + 1)).2).2.1
  · rw [he n]
    exact (hnext n (state n).1 (state n).2).2.2
  exact scaleCount_mem (hp n) (by linarith only [hu n])

theorem PairedPlan.people (h : PairedPlan L N D) (n : ℕ) : 0 < N n := by
  by_contra! hh
  have hl := (h.counts n).1
  rw [Nat.eq_zero_of_le_zero hh, Nat.cast_zero, zero_mul] at hl
  norm_num at hl

theorem PairedPlan.limit (h : PairedPlan L N D) : Tendsto D atTop (𝓝 0) := by
  refine squeeze_zero (fun i => (h.positive i).le) (fun i => ?_) halving_limit
  induction i with
  | zero =>
    rw [repeatedHalving, pow_zero]
    linarith only [h.small 0]
  | succ i ih =>
    rw [repeatedHalving, pow_succ, ← repeatedHalving]
    linarith only [h.decrease i, h.positive (i + 1), ih]

end Rati.SLT.DiscountProbe.FreshPanel
