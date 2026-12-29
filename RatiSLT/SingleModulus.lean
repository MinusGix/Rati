/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReflectedModulus
import RatiSLT.OneActionLaw
import RatiSLT.TwoReportGates
import Rati.Learning.TriangularScore

/-! # Finite comparison by the mean response of one person

With one action per person, a close pair has small squared
discrepancy of its tanh transforms. The second moment remains
completely unresolved at every horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {m k : ℕ} {d : ℝ}
open BinaryEvidence
open TwoReports
variable {N : ℕ → ℕ} {D : ℕ → ℝ}

theorem record_eq_of_linked (h : linkedMoment d 1 μ = linkedMoment d 1 ν) :
    (records 1 d).population μ = (records 1 d).population ν := by
  let p := (records 1 d).population μ
  let q := (records 1 d).population ν
  have he : (fair 1).referenceDistance p q = 0 := by
    rw [single_distance, h, sub_self]
    norm_num
  have hh := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
    (f := fun a => (p a - q a) ^ 2 / fair 1 a)
    (fun a _ => div_nonneg (sq_nonneg _) (fair_pos 1 a).le)).mp he
  ext a
  have hz : (p a - q a) ^ 2 = 0 := (div_eq_zero_iff.mp (hh a (Finset.mem_univ a))).resolve_right
    (fair_pos _ _).ne'
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hz)

theorem linked_le_triangular (μ ν : Population) (d : ℝ) :
    (linkedMoment d 1 μ - linkedMoment d 1 ν) ^ 2 ≤ 2 *
      ((records 1 d).population μ).triangular ((records 1 d).population ν) := by
  have h := ProbDist.triangular_bounded ((records 1 d).population μ)
    ((records 1 d).population ν) (z := fun w => sign (w 0)) (fun w => by
      cases hw : w 0 <;> norm_num [sign, hw])
  simpa only [single_average, linkedMoment, pow_one] using h

theorem triangular_le_linked (μ ν : Population) (hd : |d| ≤ 1 / 2) :
    ((records 1 d).population μ).triangular ((records 1 d).population ν) ≤
      (linkedMoment d 1 μ - linkedMoment d 1 ν) ^ 2 := by
  rw [← single_distance]
  refine Finset.sum_le_sum fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) (fair_pos 1 a) ?_
  linarith only [single_floor hd μ a, single_floor hd ν a]

theorem single_close (h : (oneSign N D).contrast n μ ν ≤ 1) :
    (∑ i : Fin n, (N i : ℝ) * (linkedMoment (D i) 1 μ - linkedMoment (D i) 1 ν) ^ 2) ≤ 2 := by
  have ht := mul_le_mul_of_nonneg_left h zero_le_two
  rw [Schedule.contrast_eq, Finset.mul_sum, mul_one] at ht
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) ht
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (linked_le_triangular μ ν _) (Nat.cast_nonneg _)

theorem moment_two_mem (μ : Population) : moment 2 μ ∈ Icc (0 : ℝ) 1 := by
  refine ⟨integral_nonneg fun x => sq_nonneg x.val, ?_⟩
  have h := integral_mono (power_integrable 2 μ) (integrable_const 1) (fun x =>
    show power 2 x ≤ 1 by
      rw [power, ← sq_abs]
      exact pow_le_one₀ (abs_nonneg _) (signal_bound x))
  simpa [moment, populationMean] using h

theorem single_second (hm : ∀ i, S.m i = 1) (n : ℕ) : S.modulus n (moment 2) = 1 := by
  have he (z) : (records 1 z).population extremes = (records 1 z).population neutral := by
    refine record_eq_of_linked ?_
    rw [extremes_linked]
    simp [linkedMoment, neutral, zeroSignal]
  apply le_antisymm
  · refine (S.modulus_le_iff n (continuous_moment _)).mpr fun μ ν _ => ?_
    have hm₁ := moment_two_mem μ
    have hm₂ := moment_two_mem ν
    exact abs_le.mpr ⟨by linarith [hm₁.1, hm₂.2], by linarith [hm₂.1, hm₁.2]⟩
  have hc : S.contrast n extremes neutral ≤ 1 := by
    have ha (i) : (records (S.m i) (S.d i)).population extremes =
        (records (S.m i) (S.d i)).population neutral := by rw [hm, he]
    simp [Schedule.contrast_eq, ha, ProbDist.triangular, Rati.Math.Triangular.term_self]
  have hb := S.modulus_bound n (continuous_moment 2) hc
  rw [extremes_second] at hb
  simpa [moment, populationMean, neutral, zeroSignal, power] using hb

end Rati.SLT.DiscountProbe.FreshPanel
