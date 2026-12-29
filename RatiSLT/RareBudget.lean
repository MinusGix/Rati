/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SharedRecord
import RatiSLT.OrderPrecision

/-! # Evidence carried by a rare subpopulation

The effective cost of measuring a difference of size w can be
linear in w if an individual is easy to recognize. It is quadratic
when each person's total signal strength stays bounded.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}

theorem Schedule.orderScale_vanishes (S : Schedule) (k : ℕ) :
    Tendsto (S.orderScale k) atTop (𝓝 0) ↔ Pooled S k := by
  rw [← S.orderBudget_diverges]
  constructor
  · intro h
    apply tendsto_atTop.2
    intro a
    have hh : 0 ≤ max 0 a := le_max_left _ _
    filter_upwards [h.eventually (gt_mem_nhds (noiseScale_pos hh))] with n hn
    by_contra! he
    exact (not_lt.mpr (noiseScale_antitone (S.orderBudget_nonneg _ _)
      (he.le.trans (le_max_right 0 a)))) hn
  intro h
  exact (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_mono
    (fun n => le_add_of_nonneg_left zero_le_one : ∀ n, S.orderBudget k n ≤ 1 + S.orderBudget k n)
      h)).inv_tendsto_atTop

/-- A uniform bound on the information in one person's signs.
The number of people and the record lengths can both grow. -/
def BoundedInfo (S : Schedule) : Prop := ∃ K, ∀ i, info (S.m i) (S.d i) ≤ K

/-- Weight the order budget by the smaller of the two losses for
a subpopulation of share w. Multiply by w squared for the cost. -/
def Schedule.rareBudget (S : Schedule) (k : ℕ) (w : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, min w⁻¹ (exp (5 * info (S.m i) (S.d i))) *
    pooledWeight k (S.m i) (S.N i) (S.d i)

theorem Schedule.rareBudget_nonneg (S : Schedule) (k : ℕ) (hw : 0 ≤ w) (n : ℕ) :
    0 ≤ S.rareBudget k w n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (by positivity) (pooledWeight_nonneg _ _ _ _)

theorem Schedule.rareBudget_le (S : Schedule) (k : ℕ) (w : ℝ) (n : ℕ) :
    S.rareBudget k w n ≤ w⁻¹ * S.orderBudget k n := by
  rw [rareBudget, orderBudget, Finset.mul_sum]
  exact Finset.sum_le_sum fun _ _ =>
    mul_le_mul_of_nonneg_right (min_le_left _ _) (pooledWeight_nonneg _ _ _ _)

theorem BoundedInfo.rare_le (h : BoundedInfo S) :
    ∃ L > (0 : ℝ), ∀ k w n, S.rareBudget k w n ≤ L * S.orderBudget k n := by
  obtain ⟨K, hK⟩ := h
  refine ⟨exp (5 * K), exp_pos _, fun k w n => ?_⟩
  rw [Schedule.rareBudget, Schedule.orderBudget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right ?_ (pooledWeight_nonneg _ _ _ _)
  exact (min_le_right _ _).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hK i) (by norm_num)))

theorem MatchBelow.rare_record (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C > (0 : ℝ), ∀ (m : ℕ) (d : ℝ) (x : Signal) (s : unitInterval),
      1 / 4 ≤ s.val → s.val < 1 →
      recordContrast m d (path μ (point x) s) (path ν (point x) s) ≤
        C * (1 - s.val) ^ 2 *
          (min (1 - s.val)⁻¹ (exp (5 * info m d)) * min 1 (info m d) ^ k) := by
  obtain ⟨A, hA, ha⟩ := h.record_bound hk
  obtain ⟨B, hB, hb⟩ := h.anchor
  refine ⟨max A B, by positivity, fun m d x s hs hu => ?_⟩
  have hw : 0 < 1 - s.val := sub_pos.mpr hu
  have hi : 0 ≤ info m d := by unfold info; positivity
  rcases le_total (1 - s.val)⁻¹ (exp (5 * info m d)) with he | he
  · rw [min_eq_left he]
    refine (shared_contrast m d μ ν (point x) s).trans ?_
    refine (mul_le_mul_of_nonneg_left (ha m d) hw.le).trans ?_
    calc
      _ ≤ (1 - s.val) * (max A B * min 1 (info m d) ^ k) := by gcongr; exact le_max_left _ _
      _ = _ := by field_simp
  rw [min_eq_right he]
  exact (hb m d x s hs).trans (by gcongr; exact le_max_right _ _)

/-- The masking assumption is automatic for records of sufficient
length. An even order can also be masked at every one-sign panel. -/
theorem MatchBelow.rare (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C > (0 : ℝ), ∀ (S : Schedule),
      (∀ i, S.m i < width k → recordContrast (S.m i) (S.d i) μ ν = 0) →
      ∀ (n : ℕ) (x : Signal) (s : unitInterval), 1 / 4 ≤ s.val → s.val < 1 →
      S.contrast n (path μ (point x) s) (path ν (point x) s) ≤
        C * (1 - s.val) ^ 2 * S.rareBudget k (1 - s.val) n := by
  obtain ⟨C, hC, ha⟩ := h.rare_record hk
  refine ⟨C, hC, fun S hm n x s hs hu => ?_⟩
  rw [Schedule.contrast_range, Schedule.rareBudget, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  unfold pooledWeight
  split
  · rw [effective, mul_left_comm (min _ _), mul_left_comm (C * _)]
    exact mul_le_mul_of_nonneg_left (ha _ _ _ _ hs hu) (Nat.cast_nonneg _)
  rename_i hn
  have hh := (shared_contrast (S.m i) (S.d i) μ ν (point x) s)
  rw [hm i (lt_of_not_ge hn), mul_zero] at hh
  rw [mul_zero, mul_zero]
  exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hh

end Rati.SLT.DiscountProbe.FreshPanel
