/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Gains

/-!
# Decision gains on a single observed branch
-/

noncomputable section
namespace Rati.Learning.Channel

open Set Rati.Math

variable {X Y I J A : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
  [Fintype A] [Nonempty A] (K : Channel X I ℝ) (B C : I → Channel Y J ℝ) (i : I)

/-- Unnormalized second-stage weights. This is defined even for
an observation with zero probability. -/
def branchWeight (w : X × Y → ℝ) (y : Y) := ∑ x, K x i * w (x,y)

/-- Separate a decision into its observed branches, without
assuming any independence of the two parameters. -/
theorem optimum_branches (u : X × Y → A → ℝ) :
    (K.tagged B).optimum u =
      ∑ j, (B j).optimum (fun y a => branchWeight K j (fun t => u t a) y) := by
  rw [optimum_sum,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [optimum_sum]
  refine Finset.sum_congr rfl fun z _ => congrArg finMax ?_
  funext a
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [branchWeight,Finset.mul_sum,mul_assoc,mul_left_comm]

variable (e : ∀ j, j ≠ i → B j = C j) {w : X × Y → ℝ}

include e in
theorem gain_branch (u : X × Y → A → ℝ) :
    (K.tagged C).optimum u - (K.tagged B).optimum u =
      let v := fun y a => branchWeight K i (fun t => u t a) y
      (C i).optimum v - (B i).optimum v := by
  rw [optimum_branches,optimum_branches,← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  intro j _ h
  rw [e j h,sub_self]

include e in
/-- The entire set of attainable gains is local to the branch.
Neither full support nor perfect identification of the first
parameter on that branch is needed. -/
theorem tagged_gains (h : ∀ t, 0 ≤ w t) :
    (K.tagged B).gains (K.tagged C) w = (B i).gains (C i) (branchWeight K i w) := by
  ext r
  constructor
  · rintro ⟨D,fd,hd,u,b,rfl⟩
    rw [gain_branch K B C i e]
    exact mem_gains _ _ fun y a => ⟨Finset.sum_nonneg fun x _ =>
      mul_nonneg ((K x).nonneg i) (b (x,y) a).1,Finset.sum_le_sum fun x _ =>
        mul_le_mul_of_nonneg_left (b (x,y) a).2 ((K x).nonneg i)⟩
  rintro ⟨D,fd,hd,v,b,rfl⟩
  let p := branchWeight K i w
  let u (t : X × Y) (a : D) := w t * (v t.2 a / p t.2)
  have k (y : Y) : 0 ≤ p y := Finset.sum_nonneg fun x _ => mul_nonneg ((K x).nonneg i) (h _)
  have r : (fun y a => branchWeight K i (fun t => u t a) y) = v := by
    funext y a
    simp only [branchWeight,u,← mul_assoc,← Finset.sum_mul]
    change p y * (v y a / p y) = _
    rcases (k y).eq_or_lt with g|g
    · rw [← g,zero_mul]
      exact (b y a).1.antisymm ((b y a).2.trans_eq g.symm)
    exact mul_div_cancel₀ _ g.ne'
  refine ⟨D,fd,hd,u,fun t a =>
    ⟨mul_nonneg (h t) (div_nonneg (b t.2 a).1 (k _)),
      mul_le_of_le_one_right (h t) (div_le_one_of_le₀ (b t.2 a).2 (k _))⟩,?_⟩
  rw [gain_branch K B C i e]
  dsimp only
  rw [r]

end Rati.Learning.Channel
