/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TimeUniform
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-! # Simultaneous score bounds on refining finite grids

For any sequence of grids of quadratic size, the price for a
time-uniform estimate on every sufficiently fine grid grows only
logarithmically in the grid index.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
  {S T U : ℕ → Ω → ℝ} {M : ℕ → ℕ → ℕ → Ω → ℝ}

namespace HasLineBound

theorem larger_clock (h : HasLineBound P S U) (ht : ∀ n ω, U n ω ≤ T n ω) :
    HasLineBound P S T := by
  intro θ b
  refine le_trans (measureReal_mono ?_ (measure_ne_top _ _)) (h θ b)
  rintro ω ⟨n, hn⟩
  exact ⟨n, hn.trans (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (ht n ω) (sq_nonneg _)) zero_le_two) _)⟩

def gridPenalty (k : ℕ) (t : ℝ) :=
  2 * 2 * (4 * Real.log ((k : ℝ) + 1) + 2 * (overhead 2 + Real.log (Real.log t)))

theorem ae_grid (h : ∀ k m, HasLineBound P (M k m) T) (ht : ∀ n ω, 2 ≤ T n ω) :
    ∀ᵐ ω ∂P, ∀ᶠ k in atTop, ∀ m < (k + 1) ^ 2, ∀ n,
      M k m n ω ^ 2 ≤ T n ω * gridPenalty k (T n ω) := by
  let E (k m : ℕ) := {ω | ∃ n, T n ω * gridPenalty k (T n ω) ≤ M k m n ω ^ 2}
  let A (k : ℕ) := ⋃ m ∈ Finset.range ((k + 1) ^ 2), E k m
  have hs : Summable fun k => P.real (A k) := by
    refine ((series_summable one_lt_two).mul_left (2 * series 2)).of_norm_bounded ?_
    intro k
    rw [Real.norm_of_nonneg measureReal_nonneg]
    have hl : 0 ≤ Real.log ((k : ℝ) + 1) :=
      Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
    refine (measureReal_biUnion_finset_le _ _).trans ((Finset.sum_le_sum fun m _ =>
      (h k m).time_uniform ht one_lt_two one_lt_two
        (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hl)).trans ?_)
    have he : Real.exp (-(4 * Real.log ((k : ℝ) + 1))) = (((k : ℝ) + 1) ^ 4)⁻¹ := by
      rw [Real.exp_neg, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.exp_nat_mul,
        Real.exp_log (by positivity)]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_pow, Nat.cast_add,
      Nat.cast_one, he, Real.rpow_two]
    exact le_of_eq (by field_simp)
  have he := ENNReal.ofReal_tsum_of_nonneg (fun k => measureReal_nonneg (μ := P) (s := A k)) hs
  simp only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)] at he
  have hm := ae_eventually_notMem (μ := P) (s := A) (by rw [← he]; exact ENNReal.ofReal_ne_top)
  filter_upwards [hm] with ω hω
  filter_upwards [hω] with k hk m hm n
  exact le_of_not_gt fun hh => hk (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hm, n, hh.le⟩)

end HasLineBound

end Rati.Learning
