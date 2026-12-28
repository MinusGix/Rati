/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.NormalMoments
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! # The law of an observation sampled along one path

The sampling measure lives on indices. It can be reused for every
report on the same record. Its choice before any weight has been
accumulated is immaterial to the limits.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}
open ProbabilityTheory MeasureTheory
open scoped ENNReal NNReal

open Classical in
def sample (w : ℕ → ℝ) (n : ℕ) : Measure ℕ :=
  if (∀ i, 0 ≤ w i) ∧ 0 < mass w n then
    ∑ i ∈ range n, ENNReal.ofReal (w i / mass w n) • Measure.dirac i
  else Measure.dirac 0

instance (w : ℕ → ℝ) (n : ℕ) : IsProbabilityMeasure (sample w n) := by
  unfold sample
  split
  · next h =>
    constructor
    rw [sum_apply]
    simp only [smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => div_nonneg (h.1 i) h.2.le),
      ← sum_div, ← mass, div_self h.2.ne', ENNReal.ofReal_one]
  infer_instance

theorem sample_integrable (w f : ℕ → ℝ) (n : ℕ) : Integrable f (sample w n) := by
  rw [sample]
  split
  · exact integrable_finsetSum_measure.mpr fun _ _ =>
      (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  exact integrable_dirac eNorm_lt_top

theorem sample_integral (hw : Weights w) (hn : 0 < mass w n) (f : ℕ → ℝ) :
    (∫ i, f i ∂sample w n) = mean w f n := by
  have he := sample_integrable w f n
  rw [sample, ite_eq_left ⟨hw.nonneg, hn⟩] at he ⊢
  rw [integral_finsetSum_measure (integrable_finsetSum_measure.mp he), mean, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal
    (div_nonneg (hw.nonneg i) hn.le), smul_eq_mul, div_mul_eq_mul_div]

theorem sample_fraction (hw : Weights w) (hn : 0 < mass w n) (p : ℕ → Prop) :
    (sample w n).real {i | p i} = fraction w p n := by
  classical
  rw [← integral_indicator_one (Set.to_countable _).measurableSet,
    sample_integral hw hn, fraction]
  congr 1

theorem HasNormalMoments.distribution (h : HasNormalMoments w z) (hw : Weights w) :
    TendstoInDistribution (fun _ => z) atTop id (sample w) (gaussianReal 0 1) := by
  refine normal_of_moments (fun _ => Measurable.of_discrete)
    (fun n _ => sample_integrable _ _ n) fun k => (h k).congr' ?_
  filter_upwards [hw.positive] with n hn
  exact (sample_integral hw hn _).symm

end Rati.Learning.Occupation
