/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PanelReportNoise

/-!
# From only constants to the entire population

Use n actions at mismatch 1/n. Let A = nⁿ. Each of n A² people sends
one bit of reliability 1/A. Marking the unusable outputs suffices for
weak recovery of the whole population. Unmarked flips leave no
nonconstant continuous decision available locally. The very same
flip links suffice for the whole law with joint access.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink MeasureTheory.LevyProkhorov

namespace Pooling

def size (n : ℕ) := n ^ n

def design : Schedule where
  m n := n
  N n := n * size n ^ 2
  d := decay 1

def reliability (n : ℕ) := (size n : ℝ)⁻¹

theorem size_pos (n : ℕ) : 0 < size n := by
  cases n with
  | zero => simp [size]
  | succ n => unfold size; positivity

theorem reliability_mem (n : ℕ) : reliability n ∈ Icc (0 : ℝ) 1 := by
  have h : (1 : ℝ) ≤ size n := by exact_mod_cast size_pos n
  exact ⟨by unfold reliability; positivity, inv_le_one_of_one_le₀ h⟩

abbrev unmarked := flips reliability_mem design
abbrev marked := erasures reliability_mem design

theorem attenuates : Vanishing design := by
  have h := powers_vanish (by norm_num : (0 : ℝ) < 1) 1
  exact ⟨h.positive, h.limit⟩

theorem evidence {n : ℕ} (hn : 1 ≤ n) : info (design.m n) (design.d n) = (n : ℝ)⁻¹ := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n from hn)
  change info n (decay 1 n) = _
  refine ((info_strength _ _).trans (strength_batch_decay 1 hn)).trans ?_
  rw [show (1 : ℝ) - 2 * 1 = -1 by norm_num,
    Real.rpow_neg hn'.le, Real.rpow_one]

theorem flip_strength_sum (n : ℕ) : BinaryLink.total (unmarked n) = n := by
  have hn' : 0 < (size n : ℝ) := by exact_mod_cast size_pos n
  rw [unmarked, flips_total, design, reliability]
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem marked_strength_sum (n : ℕ) :
    BinaryLink.total (marked n) = n * (size n : ℝ) := by
  have hn' : 0 < (size n : ℝ) := by exact_mod_cast size_pos n
  rw [marked, erasures_total, design, reliability]
  simp only [Nat.cast_mul, Nat.cast_pow]
  field_simp

theorem no_mean : ¬ LinkAvailable design unmarked 1 := by
  intro h
  obtain ⟨n, hn, hu⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((linkEnough_iff.mp h.2).2.eventually (eventually_gt_atTop 1))).exists
  rw [flip_strength_sum, pow_one, evidence hn, mul_inv_cancel₀ (by positivity)] at hu
  exact lt_irrefl _ hu

theorem every_order (k : ℕ) : LinkAvailable design marked k := by
  refine ⟨eventually_ge_atTop k, tendsto_atTop_mono' _ ?_
    (tendsto_natCast_atTop_atTop (R := ℝ))⟩
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop k] with n hn hk
  have hb : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  rw [marked_strength_sum, evidence hn, min_eq_right (inv_le_one_of_one_le₀ hb),
    size, Nat.cast_pow, inv_pow, mul_assoc]
  refine le_mul_of_one_le_right (by positivity) ?_
  rw [← div_eq_mul_inv, one_le_div (by positivity)]
  exact pow_le_pow_right₀ hb hk

variable {D : Type*} [MetricSpace D] {F : Population → D}

theorem only_constants (hf : Continuous F) :
    Adaptive unmarked design.individual F ↔ ∀ μ ν, F μ = F ν :=
  constant_iff_of_no_mean attenuates hf no_mean

theorem all_marked (hf : Continuous F) : Fixed marked design.individual F := by
  apply (fixed_iff attenuates hf).mpr
  intro μ ν h
  apply congrArg
  apply population_ext
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  exact h j hj (every_order j)

theorem all_pooled (hf : Continuous F) : Joint unmarked design.experiments F := by
  have : Nonempty Population := ⟨neutral⟩
  refine joint_of_estimable (isCompact_range hf) ?_ ?_
  · simp_rw [flip_strength_sum]
    exact tendsto_natCast_atTop_atTop
  obtain ⟨_, h⟩ := (all_marked hf).adaptive.central.raw
  exact (estimable_iff_available attenuates hf).mpr (from_available attenuates hf h)

theorem whole_law :
    Fixed marked design.individual (probabilityMeasureHomeomorph (Ω := Signal)) ∧
    Joint unmarked design.experiments (probabilityMeasureHomeomorph (Ω := Signal)) :=
  ⟨all_marked probabilityMeasureHomeomorph.continuous,
    all_pooled probabilityMeasureHomeomorph.continuous⟩

end Pooling

end Rati.SLT.DiscountProbe.FreshPanel
