/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderPrecision
import RatiSLTExamples.RetainedPanels

/-! # Growing panels at a power-law mismatch

A new panel supplies on the order of (i+1)^β people. Each person
gives a bounded number of actions at mismatch of magnitude
(i+1)^(-α). The effective exponent at order k is β - 2αk.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {α β : ℝ}

/-- Growth assumptions on the pooled design. The signs of the
mismatches may vary. No lower bound on record length is imposed
until the moment to be estimated is specified. -/
structure PowerPanels (S : Schedule) (α β : ℝ) : Prop where
  decay_pos : 0 < α
  growth_nonneg : 0 ≤ β
  input : ∀ i, |S.d i| = decay α (i + 1)
  bounded : ∃ M, ∀ i, S.m i ≤ M
  increasing : Monotone S.N
  growth : ∃ L > (0 : ℝ), ∀ i : ℕ,
    ((i + 1 : ℕ) : ℝ) ^ β ≤ L * S.N i ∧ (S.N i : ℝ) ≤ L * ((i + 1 : ℕ) : ℝ) ^ β

theorem successive_power_panels (m : ℕ) (ha : 0 < α) :
    PowerPanels (successivePowers m α) α 0 := by
  refine ⟨ha, le_rfl, fun i => ?_, ⟨m, fun _ => le_rfl⟩, monotone_const, 1, one_pos, ?_⟩
  · change |decay α (i + 1)| = _
    exact abs_of_pos (by unfold decay; positivity)
  simp [successivePowers, successive]

theorem decay_mem (ha : 0 < α) (i : ℕ) : decay α (i + 1) ∈ Ioc (0 : ℝ) 1 :=
  ⟨by unfold decay; positivity, (le_abs_self _).trans (abs_decay_le_one ha.le (Nat.succ_pos _))⟩

theorem strict_decay (ha : 0 < α) : StrictAnti (fun i => decay α (i + 1)) := by
  intro i j h
  unfold decay
  exact rpow_lt_rpow_of_neg (by positivity) (by exact_mod_cast Nat.succ_lt_succ h) (by linarith)

theorem decay_multiple (α : ℝ) (i j : ℕ) :
    decay α ((j + 1) * (i + 1)) = decay α (j + 1) * decay α (i + 1) := by
  rw [decay, decay, decay, Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity)]

def panelEnergy (S : Schedule) (α : ℝ) (k i : ℕ) :=
  (S.N i : ℝ) * (decay α (i + 1) ^ k) ^ 2

theorem panelEnergy_nonneg (S : Schedule) (α : ℝ) (k i : ℕ) :
    0 ≤ panelEnergy S α k i := by unfold panelEnergy; positivity

theorem PowerPanels.energy_comparison (h : PowerPanels S α β) (k : ℕ) :
    ∃ L > (0 : ℝ), ∀ i : ℕ,
      let w := ((i + 1 : ℕ) : ℝ) ^ (β - 2 * α * k)
      w ≤ L * panelEnergy S α k i ∧ panelEnergy S α k i ≤ L * w := by
  obtain ⟨L, hL, hl⟩ := h.growth
  refine ⟨L, hL, fun i => ?_⟩
  have he : ((i + 1 : ℕ) : ℝ) ^ (β - 2 * α * k) =
      ((i + 1 : ℕ) : ℝ) ^ β * (decay α (i + 1) ^ k) ^ 2 := by
    rw [decay, ← Real.rpow_mul_natCast (by positivity), ← Real.rpow_mul_natCast (by positivity),
      ← Real.rpow_add (by positivity)]
    congr 1
    push_cast
    ring
  dsimp only
  rw [he, panelEnergy, ← mul_assoc, ← mul_assoc]
  exact ⟨mul_le_mul_of_nonneg_right (hl i).1 (sq_nonneg _),
    mul_le_mul_of_nonneg_right (hl i).2 (sq_nonneg _)⟩

theorem PowerPanels.budget_comparison (h : PowerPanels S α β)
    (hm : ∀ i, width k ≤ S.m i) :
    ∃ M > (0 : ℝ), ∀ n, (∑ i ∈ Finset.range n, panelEnergy S α k i) ≤ S.orderBudget k n ∧
      S.orderBudget k n ≤ M * ∑ i ∈ Finset.range n, panelEnergy S α k i := by
  obtain ⟨m, hu⟩ := h.bounded
  have hp (i) : 0 < S.m i := (width_pos k).trans_le (hm i)
  have hmp := (hp 0).trans_le (hu 0)
  refine ⟨(m : ℝ) ^ k, by positivity, fun n => ?_⟩
  have he (i) : pooledWeight k (S.m i) (S.N i) (S.d i) =
      S.N i * min 1 ((S.m i : ℝ) * decay α (i + 1) ^ 2) ^ k := by
    rw [pooledWeight, ite_eq_left (hm i), effective, info, ← h.input, sq_abs]
  simp only [Schedule.orderBudget, he, panelEnergy, Finset.mul_sum]
  constructor
  · refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have hd := decay_mem h.decay_pos i
    rw [← pow_mul, mul_comm k, pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (le_min (pow_le_one₀ hd.1.le hd.2)
      (le_mul_of_one_le_left (sq_nonneg _) (by exact_mod_cast hp i))) k
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm ((m : ℝ) ^ k), ← pow_mul, mul_comm k, pow_mul, ← mul_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    ((min_le_right _ _).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hu i)
      (sq_nonneg _))) k) (Nat.cast_nonneg _)

end Rati.SLT.DiscountProbe.FreshPanel
