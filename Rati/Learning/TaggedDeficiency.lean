/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Payoff

/-!
# The exact price of changing one reply
-/

noncomputable section
namespace Rati.Learning.Channel

variable {X Y I J Z : Type*} [Fintype I] [Fintype J] [Fintype Z]
  (K : Channel X I ℝ) (B : I → Channel Y J ℝ)

private theorem garble_tagged [DecidableEq I] [DecidableEq Z] (G : I → Channel J Z ℝ) :
    (Channel.mk (fun a : I × J => (G a.1 a.2).map (Prod.mk a.1))).comp (K.tagged B) =
      K.tagged (fun i => (G i).comp (B i)) := by
  ext w ⟨i,z⟩
  simp [Fintype.sum_prod_type,ite_and,Finset.sum_ite_irrel,
    Finset.mul_sum,mul_assoc,mul_ite]

theorem tv_tagged (C : I → Channel Y J ℝ) (w : X × Y) :
    tvDist (K.tagged B w) (K.tagged C w) =
      ∑ i, K w.1 i * tvDist (B i w.2) (C i w.2) := by
  unfold tvDist
  rw [Fintype.sum_prod_type,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  simp only [tagged_apply,← mul_sub,abs_mul,abs_of_nonneg ((K w.1).nonneg i),
    ← Finset.mul_sum,mul_left_comm]

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty Z]

/-- Replacing a different reply channel on each branch costs at
most the expected conditional deficiencies, in the worst first state. -/
theorem tagged_le (C : I → Channel Y Z ℝ) {ε : ℝ}
    (h : ∀ x, ∑ i, K x i * (B i).deficiency (C i) ≤ ε) :
    (K.tagged B).deficiency (K.tagged C) ≤ ε := by
  classical
  choose G g using fun i => (best_simulation (B i) (C i)).1
  rw [← simulates_iff_deficiency]
  refine ⟨Channel.mk (fun a : I × J => (G a.1 a.2).map (Prod.mk a.1)),fun w => ?_⟩
  rw [garble_tagged _ _ G,tv_tagged]
  exact (Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (g i w.2) ((K w.1).nonneg i)).trans (h w.1)

variable [Nonempty J]

/-- If one branch differs and the others are common, the bound is
sharp. Fixing the first parameter where that branch is most likely
and choosing a worst decision problem for the second gives equality. -/
theorem tagged_deficiency (C : I → Channel Y J ℝ) (i : I) (x : X)
    (same : ∀ j, j ≠ i → B j = C j) (peak : ∀ y, K y i ≤ K x i) :
    (K.tagged B).deficiency (K.tagged C) = K x i * (B i).deficiency (C i) := by
  classical
  apply le_antisymm
  · apply tagged_le
    intro y
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · exact mul_le_mul_of_nonneg_right (peak y) deficiency_nonneg
    intro j _ h
    rw [same j h,deficiency_zero.mpr (BlackwellDominates.refl _),mul_zero]
  obtain ⟨π,u,h,e⟩ := (worst_problem (B i) (C i)).1
  let v := weighted π u
  have t := ((best_simulation (K.tagged B) (K.tagged C)).1 :
    (K.tagged B).Simulates _ _).optimum_le (row x v)
  rw [optimum_tagged,optimum_tagged,spread_row] at t
  have w : (K.tagged B).deficiency (K.tagged C) * spread v ≤
      (K.tagged B).deficiency (K.tagged C) :=
    mul_le_of_le_one_right deficiency_nonneg (spread_weighted π h)
  have s := (sub_le_iff_le_add'.mpr t).trans w
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)] at s
  · rw [e,mul_sub]
    exact s
  intro j _ k
  rw [same j k,sub_self]

end Rati.Learning.Channel
