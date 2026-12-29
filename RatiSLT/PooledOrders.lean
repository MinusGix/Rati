/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AvailableMoments
import Rati.Learning.AccumulatedExperiments

/-! # Information from retaining independent panels

Each period contributes a fresh panel with its own number of
people, record length, and mismatch. Retain all earlier panels.
An odd moment can use every nonempty record, while an even moment
can only use records containing at least two actions.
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

abbrev Schedule.Retained (S : Schedule) := Experiments.History S.Data

def Schedule.pooled (S : Schedule) : Sequence Population S.Retained :=
  accumulated S.experiments

theorem Vanishing.right (hs : Vanishing S) : Tendsto S.d atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩

def width (k : ℕ) : ℕ := if Even k then 2 else 1

theorem width_odd (hk : Odd k) : width k = 1 := ite_eq_right (Nat.not_even_iff_odd.mpr hk)

theorem width_even (hk : Even k) : width k = 2 := ite_eq_left hk

theorem width_pos (k : ℕ) : 0 < width k := by unfold width; split <;> decide

theorem width_le_two (k : ℕ) : width k ≤ 2 := by unfold width; split <;> decide

theorem width_le (hk : 0 < k) : width k ≤ k := by
  rcases eq_or_lt_of_le (show 1 ≤ k from hk) with rfl | h
  · exact le_of_eq (width_odd (by decide))
  exact (width_le_two k).trans h

/-- The effective contribution of a single panel to order k. -/
def pooledWeight (k m N : ℕ) (d : ℝ) :=
  if width k ≤ m then effective k m N d else 0

def Pooled (S : Schedule) (k : ℕ) : Prop :=
  ¬ Summable (fun i => pooledWeight k (S.m i) (S.N i) (S.d i))

theorem effective_nonneg (k m N : ℕ) (d : ℝ) : 0 ≤ effective k m N d := by
  have h : 0 ≤ info m d := by unfold info; positivity
  unfold effective
  positivity

theorem pooledWeight_nonneg (k m N : ℕ) (d : ℝ) : 0 ≤ pooledWeight k m N d := by
  unfold pooledWeight
  split
  · exact effective_nonneg _ _ _ _
  exact le_rfl

theorem pooled_iff_sum (S : Schedule) (k : ℕ) :
    Pooled S k ↔ Tendsto (fun n => ∑ i ∈ Finset.range n,
      pooledWeight k (S.m i) (S.N i) (S.d i)) atTop atTop :=
  not_summable_iff_tendsto_nat_atTop_of_nonneg (fun _ => pooledWeight_nonneg _ _ _ _)

/-- Truncating each person's contribution at one never changes
divergence. An active panel with per-person information above one
already contributes at least one, since the panel size is integral. -/
theorem pooled_iff_uncapped (S : Schedule) (k : ℕ) :
    Pooled S k ↔ ¬ Summable (fun i =>
      if width k ≤ S.m i then (S.N i : ℝ) * info (S.m i) (S.d i) ^ k else 0) := by
  unfold Pooled
  apply not_congr
  constructor
  · intro h
    refine h.congr_atTop ?_
    filter_upwards [h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)] with i hi
    simp only [pooledWeight, effective] at hi ⊢
    split
    · rename_i hm
      rcases le_total (info (S.m i) (S.d i)) 1 with hle | hge
      · rw [min_eq_right hle]
      rw [ite_eq_left hm, min_eq_left hge, one_pow, mul_one] at hi
      have hz : S.N i = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hi)
      simp [hz]
    rfl
  intro h
  refine Summable.of_nonneg_of_le (fun _ => pooledWeight_nonneg _ _ _ _) (fun i => ?_) h
  unfold pooledWeight effective
  split
  · have hu : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min zero_le_one hu) (min_le_right _ _) _) (by positivity)
  exact le_rfl

theorem Pooled.lower (h : Pooled S k) (hj : j ≤ k) (hw : width j ≤ width k) :
    Pooled S j := by
  intro hs
  refine h (Summable.of_nonneg_of_le (fun _ => pooledWeight_nonneg _ _ _ _) (fun i => ?_) hs)
  by_cases hm : width k ≤ S.m i
  · rw [pooledWeight, pooledWeight, ite_eq_left hm, ite_eq_left (hw.trans hm)]
    have h0 : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_min zero_le_one h0) (min_le_left _ _) hj) (by positivity)
  rw [pooledWeight, ite_eq_right hm]
  exact pooledWeight_nonneg _ _ _ _

theorem Available.pooled (h : Available S k) (hk : 0 < k) : Pooled S k := by
  intro hs
  obtain ⟨i, hm, hh, hl⟩ := (h.1.and ((h.2.eventually (eventually_ge_atTop 1)).and
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)))).exists
  rw [pooledWeight, ite_eq_left ((width_le hk).trans hm)] at hl
  exact hl.not_ge hh

end Rati.SLT.DiscountProbe.FreshPanel
