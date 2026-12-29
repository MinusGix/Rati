/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PowerPanels

/-! # Reading off a sample from multiples of the period index

For each of q multipliers, map the first floor(n/q) periods to
their multiples. Each image uses at least as many people as the
base period, and the ratio of absolute mismatches is fixed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence
variable {m k j q : ℕ} {d : ℝ}
variable {α β : ℝ}

/-- In one-based indexing this sends i to ji. -/
def multipleIndex (j : Fin q) (i : Fin (n / q)) : Fin n :=
  ⟨(j.val + 1) * (i.val + 1) - 1, by
    have ht := (Nat.mul_le_mul (Nat.succ_le_of_lt j.isLt) (Nat.succ_le_of_lt i.isLt)).trans
      (Nat.mul_div_le n q)
    have : 0 < (j.val + 1) * (i.val + 1) := by positivity
    exact (Nat.sub_lt this Nat.one_pos).trans_le ht⟩

theorem multiple_succ (j : Fin q) (i : Fin (n / q)) :
    (multipleIndex j i).val + 1 = (j.val + 1) * (i.val + 1) :=
  Nat.sub_add_cancel (show 0 < (j.val + 1) * (i.val + 1) by positivity)

theorem multiple_injective (j : Fin q) :
    Function.Injective (multipleIndex (n := n) j) := by
  intro i l he
  have h := congrArg (fun x : Fin n => x.val + 1) he
  simp only [multiple_succ] at h
  exact Fin.ext (Nat.succ.inj (Nat.eq_of_mul_eq_mul_left (Nat.succ_pos _) h))

theorem multiple_later (j : Fin q) (i : Fin (n / q)) : i.val ≤ (multipleIndex j i).val := by
  apply Nat.le_of_succ_le_succ
  rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one, multiple_succ]
  exact le_mul_of_one_le_left (Nat.zero_le _) (Nat.succ_pos _)

def powerNodes (α : ℝ) (q : ℕ) (j : Fin q) := decay α (j.val + 1)

def PowerPanels.sample (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i) (n q : ℕ) :
    ScaleSample S k n (powerNodes α q) where
  size := n / q
  base i := decay α (i.val + 1)
  count i := S.N i
  index := multipleIndex
  positive i := decay_mem h.decay_pos i.val
  distinct := multiple_injective
  scale j i := by rw [h.input, multiple_succ, decay_multiple]; rfl
  length _ _ := hm _
  people j i := h.increasing (multiple_later j i)

theorem PowerPanels.sample_energy (h : PowerPanels S α β) (hm : ∀ i, width k ≤ S.m i)
    (n q l : ℕ) :
    (h.sample hm n q).energy l = ∑ i ∈ Finset.range (n / q), panelEnergy S α l i := by
  rw [← Fin.sum_univ_eq_sum_range]
  rfl

end Rati.SLT.DiscountProbe.FreshPanel
