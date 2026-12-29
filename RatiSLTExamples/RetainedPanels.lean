/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledPosterior
import RatiSLTExamples.Schedules
import RatiSLTExamples.ThirdRisk

/-! # Short records at progressively smaller mismatches

One person per period suffices. With polynomial decay each order
has a sharp threshold, including equality. With logarithmic decay,
two actions from each new person suffice to estimate the full law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}
open MeasureTheory.LevyProkhorov
variable {D : Type*} [MetricSpace D] {F : Population → D}
variable {α : ℝ}

/-- Each period a new person supplies m actions. -/
def successive (m : ℕ) (d : ℕ → ℝ) : Schedule where
  m _ := m
  N _ := 1
  d := d

theorem successive_pooled (m : ℕ) (d : ℕ → ℝ) (k : ℕ) :
    Pooled (successive m d) k ↔ width k ≤ m ∧ ¬ Summable (fun i => (d i ^ k) ^ 2) := by
  rw [pooled_iff_uncapped]
  by_cases hm : width k ≤ m
  · have hp : 0 < m := (width_pos _).trans_le hm
    simp only [successive, ite_eq_left hm, Nat.cast_one, one_mul, info, mul_pow,
      and_iff_right hm]
    rw [summable_mul_left_iff (by positivity : (m : ℝ) ^ k ≠ 0)]
    simp only [← pow_mul, mul_comm 2 k]
  simp [successive, hm]

def successivePowers (m : ℕ) (α : ℝ) :=
  successive m fun i => decay α (i+1)

theorem successivePowers_vanish (m : ℕ) (ha : 0 < α) : Vanishing (successivePowers m α) :=
  ⟨.of_forall fun i => by
    change 0 < decay α (i+1)
    unfold decay
    positivity, (tendsto_rpow_neg_atTop ha).comp
      (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))⟩

theorem successivePowers_order (m : ℕ) (α : ℝ) (k : ℕ) :
    Pooled (successivePowers m α) k ↔ width k ≤ m ∧ α * k ≤ 1 / 2 := by
  rw [successivePowers, successive_pooled, ← cumulative_decay_diverges_iff,
    cumulative_diverges_iff]
  have he (i : ℕ) : decay α (i + 1) ^ k = decay (α * k) (i + 1) := by
    rw [decay, decay, ← Real.rpow_mul_natCast (by positivity), neg_mul]
  simp_rw [he]
  rw [summable_nat_add_iff 1 (f := fun i => decay (α * k) i ^ 2)]

theorem successivePowers_moment (m : ℕ) (ha : 0 < α) (hk : 0 < k) :
    Estimable (successivePowers m α).pooled (moment k) ↔ width k ≤ m ∧ α * k ≤ 1 / 2 :=
  (pooled_moment_iff (successivePowers_vanish _ ha) hk).trans (successivePowers_order _ _ _)

theorem one_sign_third (ha : 0 < α) :
    Estimable (successivePowers 1 α).pooled (moment 3) ↔ α ≤ 1 / 6 := by
  rw [successivePowers_moment _ ha (by decide), width_odd (by decide), and_iff_right le_rfl]
  norm_num
  constructor <;> intro h <;> linarith

theorem second_moment_threshold (ha : 0 < α) :
    Estimable (successivePowers m α).pooled (moment 2) ↔ 2 ≤ m ∧ α ≤ 1 / 4 := by
  rw [successivePowers_moment _ ha (by decide), width_even (by decide)]
  norm_num
  intro _
  constructor <;> intro h <;> linarith

def slowInput (i : ℕ) := (log ((i + 2 : ℕ) : ℝ))⁻¹

theorem slowInput_pos (i : ℕ) : 0 < slowInput i :=
  inv_pos.mpr (log_pos (by exact_mod_cast (show 1 < i + 2 by omega)))

theorem slowInput_vanish (m : ℕ) : Vanishing (successive m slowInput) :=
  ⟨.of_forall slowInput_pos, (tendsto_log_atTop.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2))).inv_tendsto_atTop⟩

theorem slowInput_divergence (k : ℕ) : ¬ Summable (fun i => (slowInput i ^ k) ^ 2) := by
  intro h
  apply Real.not_summable_one_div_natCast
  apply (summable_nat_add_iff 2).mp
  refine Summable.of_norm_bounded_eventually_nat h ?_
  have ht : Tendsto (fun i : ℕ => ((i + 2 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
  have ho := isLittleO_log_rpow_rpow_atTop ((k * 2 : ℕ) : ℝ) zero_lt_one
  filter_upwards [ht.eventually (ho.def zero_lt_one)] with i hi
  have hp := inv_pos.mp (slowInput_pos i)
  rw [Real.rpow_natCast, Real.rpow_one, one_mul, Real.norm_of_nonneg
    (pow_nonneg hp.le _), Real.norm_of_nonneg (Nat.cast_nonneg _)] at hi
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ 1 / ((i+2 : ℕ) : ℝ)), one_div,
    slowInput, ← pow_mul, inv_pow]
  exact inv_anti₀ (by positivity) hi

theorem slowInput_full :
    Estimable (successive 2 slowInput).pooled (probabilityMeasureHomeomorph (Ω := Signal)) := by
  rw [pooled_full_law_iff (slowInput_vanish _)]
  exact fun j _ => (successive_pooled _ _ _).mpr ⟨width_le_two _, slowInput_divergence _⟩

theorem oneAction_retained (hf : Continuous F) :
    Estimable oneAction.pooled F ↔ FromMoments Odd F := by
  rw [pooled_estimable_iff oneAction_vanish hf]
  have he (j) (hj : 0 < j) : Pooled oneAction j ↔ Odd j := by
    refine ⟨fun h => ?_, fun ho => ((oneAction_testable j).mpr ho).pooled hj⟩
    by_contra hn
    apply h
    have hw : ¬ width j ≤ 1 := by rw [width_even (Nat.not_odd_iff_even.mp hn)]; decide
    simp [pooledWeight, oneAction, hw]
  exact ⟨fun h μ ν e => h μ ν fun j hj hp => e j hj ((he _ hj).mp hp),
    fun h μ ν e => h μ ν fun j hj ho => e j hj ((he _ hj).mpr ho)⟩

theorem twoActions_retained :
    Estimable twoActions.pooled (probabilityMeasureHomeomorph (Ω := Signal)) := by
  apply (pooled_full_law_iff twoActions_vanish).mpr
  exact fun j hj => Testable.pooled ⟨twoActions_enough j, .inr twoActions_length⟩ hj

end Rati.SLT.DiscountProbe.FreshPanel
