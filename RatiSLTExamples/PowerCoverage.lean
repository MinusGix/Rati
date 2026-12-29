/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerSample
import RatiSLTExamples.PowerBlocks

/-! # Optimal precision in power-law panels

Use a fixed Taylor order large enough for the tail energy to be
summable. The nodes and the comparison constant are independent
of the sample size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {α β : ℝ}

theorem PowerPanels.coverage (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i) :
    ScaleCoverage S k := by
  obtain ⟨q, hq, hs⟩ := h.tail_order k
  obtain ⟨K, hK, hp⟩ := h.prefix k ((Nat.zero_le _).trans_lt hq)
  obtain ⟨M, hM, ht⟩ := h.budget_comparison hm
  let B := ∑' i, panelEnergy S α q i
  have hb : 0 ≤ B := tsum_nonneg (panelEnergy_nonneg _ _ _)
  refine ⟨q, hq, powerNodes α q, fun i => decay_mem h.decay_pos i.val,
    (strict_decay h.decay_pos).injective.comp Fin.val_injective,
    (1 + M) * K + B, by positivity, fun n => ⟨h.sample hm n q, ?_, ?_⟩⟩
  · rw [h.sample_energy]
    have hn (l) : 0 ≤ ∑ i ∈ Finset.range l, panelEnergy S α k i :=
      Finset.sum_nonneg fun _ _ => panelEnergy_nonneg _ _ _ _
    have hl : 1 + S.orderBudget k n ≤
        (1 + M) * (1 + ∑ i ∈ Finset.range n, panelEnergy S α k i) := by
      linarith only [(ht n).2, hn n, hM]
    apply hl.trans
    refine (mul_le_mul_of_nonneg_left (hp n) (by positivity : 0 ≤ 1 + M)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hb)
      (add_nonneg zero_le_one (hn _))
  rw [h.sample_energy]
  exact (hs.sum_le_tsum _ (fun i _ => panelEnergy_nonneg _ _ _ _)).trans
    (le_add_of_nonneg_left (by positivity))

theorem PowerPanels.precision (h : PowerPanels S α β) (hk : 0 < k)
    (hm : ∀ i, width k ≤ S.m i) : OrderPrecision S k :=
  (h.coverage hm).precision hk

/-- Fixed-length records attain the scale at every positive order.
For inaccessible orders both the scale and uncertainty stay of
constant order. -/
theorem successive_precision (m : ℕ) (ha : 0 < α) (hk : 0 < k) :
    OrderPrecision (successivePowers m α) k := by
  by_cases hm : width k ≤ m
  · exact (successive_power_panels _ ha).precision hk (fun _ => hm)
  exact .of_not_pooled fun h => hm ((successivePowers_order _ _ _).mp h).1

open Asymptotics

theorem successive_moment_rate (m : ℕ) (ha : 0 < α) (hk : 0 < k) :
    (fun n => (successivePowers m α).modulus n (moment k)) =Θ[atTop]
      (successivePowers m α).orderScale k :=
  (successive_precision _ ha hk).rate hk

end Rati.SLT.DiscountProbe.FreshPanel
