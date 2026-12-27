/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.RowErrors
import Rati.Learning.Deficiency

/-!
# Randomizing the initial state

A common input channel averages the statewise simulation
budgets. If it has a right inverse, uniform error is unchanged.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X T Y Z : Type*} [Fintype X] [Fintype T] [Fintype Y] [Fintype Z]
    {K : Channel X Y ℝ} {L : Channel X Z ℝ} {w : X → ℝ} {ε : ℝ}

omit [Fintype T] in
theorem tvDist_precomp (C : Channel T X ℝ) (P Q : Channel X Y ℝ) (t : T) :
    tvDist (P.comp C t) (Q.comp C t) ≤ ∑ x, C t x * tvDist (P x) (Q x) := by
  simp only [tvDist,comp_apply,← Finset.sum_sub_distrib,← mul_sub]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    (by norm_num : (0:ℝ) ≤ 1 / 2)).trans_eq ?_
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  simp_rw [abs_mul,abs_of_nonneg ((C t).nonneg x)]
  rw [← Finset.mul_sum,mul_left_comm]

omit [Fintype T] in
theorem SimulatesRows.precomp (h : K.SimulatesRows L w) (C : Channel T X ℝ) :
    (K.comp C).SimulatesRows (L.comp C) (fun t => (C t).expect w) := by
  obtain ⟨G,g⟩ := h
  refine ⟨G,fun t => ?_⟩
  rw [← comp_assoc]
  exact (tvDist_precomp C L (G.comp K) t).trans (Finset.sum_le_sum fun x _ =>
    mul_le_mul_of_nonneg_left (g x) ((C t).nonneg x))

omit [Fintype T] in
theorem Simulates.precomp (h : K.Simulates L ε) (C : Channel T X ℝ) :
    (K.comp C).Simulates (L.comp C) ε := by
  have b : K.SimulatesRows L (fun _ => ε) := h
  have e : (fun t => (C t).expect (fun _ => ε)) = fun _ => ε := by
    ext t
    rw [ProbDist.expect,← Finset.sum_mul,(C t).sum_eq_one,one_mul]
  have a := b.precomp C
  rw [e] at a
  exact a

variable [Nonempty X] [Nonempty T] [Nonempty Z]
    (C : Channel T X ℝ) (K : Channel X Y ℝ) (L : Channel X Z ℝ)

theorem deficiency_precomp :
    (K.comp C).deficiency (L.comp C) ≤ K.deficiency L :=
  simulates_iff_deficiency.mp ((best_simulation K L).1.precomp C)

theorem deficiency_section [DecidableEq X] (S : Channel X T ℝ)
    (g : C.comp S = Channel.id) :
    (K.comp C).deficiency (L.comp C) = K.deficiency L := by
  refine le_antisymm (deficiency_precomp C K L) ?_
  simpa [comp_assoc,g] using deficiency_precomp S (K.comp C) (L.comp C)

end Rati.Learning.Channel
