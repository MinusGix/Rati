/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FirstPassage
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Moments of first passage in discrete time

The nonnegative integral counts never stopping as an infinite wait.
For every positive real order, the exact tail formula holds under
arbitrary laws on streams.
-/

noncomputable section
namespace Rati.Learning.Classification.PrefixEvent

open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {E : Type*} {p : ℝ}

/-- Elapsed time, including the possible value ∞. -/
def elapsed : WithTop ℕ → ℝ≥0∞ :=
  WithTop.recTopCoe ∞ (fun n => (n : ℝ≥0∞))

def step (p : ℝ) (n : ℕ) := (↑(n + 1) : ℝ) ^ p - (n : ℝ) ^ p

theorem step_nonneg (hp : 0 < p) (n : ℕ) : 0 ≤ step p n :=
  sub_nonneg.mpr (Real.rpow_le_rpow (by positivity) (by norm_cast; omega) hp.le)

theorem step_sum (hp : 0 < p) (n : ℕ) :
    (∑ i ∈ Finset.range n, ENNReal.ofReal (step p i)) = ENNReal.ofReal ((n : ℝ) ^ p) := by
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => step_nonneg hp i)]
  unfold step
  rw [Finset.sum_range_sub (fun i : ℕ => (i : ℝ) ^ p)]
  simp [Real.zero_rpow hp.ne']

theorem elapsed_pow (hp : 0 < p) (t : WithTop ℕ) :
    elapsed t ^ p = ∑' i : ℕ, Set.indicator {s : WithTop ℕ | (i : WithTop ℕ) < s}
      (fun _ => ENNReal.ofReal (step p i)) t := by
  induction t using WithTop.recTopCoe with
  | top =>
    change (∞ : ℝ≥0∞) ^ p = _
    have hstep (i : ℕ) :
        {s : WithTop ℕ | (i : WithTop ℕ) < s}.indicator
          (fun _ => ENNReal.ofReal (step p i)) ⊤ = ENNReal.ofReal (step p i) :=
      Set.indicator_of_mem (show (⊤ : WithTop ℕ) ∈ {s : WithTop ℕ | (i : WithTop ℕ) < s}
        from WithTop.coe_lt_top i) _
    simp only [ENNReal.top_rpow_of_pos hp, hstep]
    rw [ENNReal.tsum_eq_iSup_nat]
    simp_rw [step_sum hp]
    refine le_antisymm ?_ le_top
    have ht := ENNReal.tendsto_ofReal_atTop.comp ((tendsto_rpow_atTop hp).comp
      (tendsto_natCast_atTop_atTop (R := ℝ)))
    exact le_of_tendsto ht (Eventually.of_forall fun n => le_iSup
      (fun n : ℕ => ENNReal.ofReal ((n : ℝ)^p)) n)
  | coe n =>
    change (n : ℝ≥0∞) ^ p = _
    rw [tsum_eq_sum (s := Finset.range n), ← ENNReal.ofReal_natCast n,
      ENNReal.ofReal_rpow_of_nonneg (by positivity) hp.le, ← step_sum hp]
    · refine Finset.sum_congr rfl fun i hi => ?_
      simp [Set.indicator, Finset.mem_range.mp hi]
    intro i hi
    simp [Set.indicator, mt Finset.mem_range.mpr hi]

variable [MeasurableSpace E] [MeasurableSingletonClass E] [Countable E]

def moment (A : PrefixEvent E) (P : Measure (ℕ → E)) (p : ℝ) :=
  ∫⁻ s, elapsed (A.first s) ^ p ∂P

theorem tail_measurable (A : PrefixEvent E) (n : ℕ) :
    MeasurableSet {s | (n : WithTop ℕ) < A.first s} := by
  have he : {s | (n : WithTop ℕ) < A.first s} =
      (ProbDist.samplePrefix n ⁻¹' {a | A.byTime n a})ᶜ := by
    ext s
    exact not_le.symm.trans (not_congr (A.first_le s n))
  rw [he]
  exact ((ProbDist.measurable_prefix n) MeasurableSet.of_discrete).compl

theorem moment_eq (A : PrefixEvent E) (P : Measure (ℕ → E)) (hp : 0 < p) :
    A.moment P p = ∑' n : ℕ, ENNReal.ofReal (step p n) * P {s | (n : WithTop ℕ) < A.first s} := by
  let f (n : ℕ) := {s | (n : WithTop ℕ) < A.first s}.indicator
    (fun _ => ENNReal.ofReal (step p n))
  have he (s : ℕ → E) : elapsed (A.first s) ^ p = ∑' n, f n s := by
    rw [elapsed_pow hp]
    exact tsum_congr fun i => by
      by_cases h : (i : WithTop ℕ) < A.first s <;> simp [Set.indicator, f, h]
  rw [moment]
  simp_rw [he]
  rw [lintegral_tsum (f := f) (fun n =>
    (measurable_const.indicator (A.tail_measurable n)).aemeasurable)]
  exact tsum_congr fun n => lintegral_indicator_const (A.tail_measurable n) _

theorem moment_finite_iff_step (A : PrefixEvent E) (P : Measure (ℕ → E))
    [IsFiniteMeasure P] (hp : 0 < p) :
    A.moment P p ≠ ∞ ↔ Summable (fun n : ℕ =>
      step p n * P.real {s | (n : WithTop ℕ) < A.first s}) := by
  let f := fun n : ℕ => step p n * P.real {s | (n : WithTop ℕ) < A.first s}
  have hf n : 0 ≤ f n := mul_nonneg (step_nonneg hp n) measureReal_nonneg
  have he : A.moment P p = ∑' n, ENNReal.ofReal (f n) := by
    rw [moment_eq A P hp]
    refine tsum_congr fun n => ?_
    unfold f
    rw [ENNReal.ofReal_mul (step_nonneg hp n), ofReal_measureReal]
  rw [he]
  constructor
  · intro h
    have ht := ENNReal.summable_toReal h
    simp_rw [ENNReal.toReal_ofReal (hf _)] at ht
    exact ht
  intro h
  rw [← ENNReal.ofReal_tsum_of_nonneg hf h]
  exact ENNReal.ofReal_ne_top

end Rati.Learning.Classification.PrefixEvent
