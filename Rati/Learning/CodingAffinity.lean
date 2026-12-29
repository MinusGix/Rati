/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EmpiricalFrequency
import Rati.Learning.ProductMoments

/-!
# A finite code with a uniform bound on the error for each message

Minimize the sum of all pair affinities. Changing one codeword can
only increase its sum against the others. Average over a replacement
to bound this sum simultaneously for every message. Maximum likelihood
then converts the bound to an error probability.
-/

noncomputable section
namespace Rati.Learning.Coding
open Finset Real

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]

theorem affinity_self (p : ProbDist Y ℝ) : bhattacharyya p p = 1 := by
  have h := sum_sq_sqrt_sub_eq p p
  simp only [sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero] at h
  linarith

theorem affinity_symm (p q : ProbDist Y ℝ) : bhattacharyya p q = bhattacharyya q p := by
  unfold bhattacharyya
  simp only [mul_comm]

theorem product_affinity [DecidableEq I] (p q : I → ProbDist Y ℝ) :
    bhattacharyya (ProbDist.pi p) (ProbDist.pi q) = ∏ i, bhattacharyya (p i) (q i) := by
  unfold bhattacharyya
  rw [Fintype.prod_sum (fun i (y : Y) => √(p i y * q i y))]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [ProbDist.pi_apply, ProbDist.pi_apply, ← Finset.prod_mul_distrib]
  exact Real.sqrt_prod _ fun i _ => mul_nonneg ((p i).nonneg _) ((q i).nonneg _)

variable [DecidableEq I]

omit [Fintype X] in
private theorem split_sum (D : X → X → ℝ) (hs : ∀ x y, D x y = D y x)
    (hd : ∀ x, D x x = 1) (c : I → X) (i : I) :
    ∑ a, ∑ b, D (c a) (c b) =
      1 + 2 * ∑ b ∈ univ.erase i, D (c i) (c b) +
        ∑ a ∈ univ.erase i, ∑ b ∈ univ.erase i, D (c a) (c b) := by
  rw [← add_sum_erase _ _ (mem_univ i), ← add_sum_erase _ _ (mem_univ i), hd]
  have h (a : I) : ∑ b, D (c a) (c b) =
      D (c i) (c a) + ∑ b ∈ univ.erase i, D (c a) (c b) := by
    rw [hs, add_sum_erase _ (fun b => D (c a) (c b)) (mem_univ i)]
  simp_rw [h]
  rw [sum_add_distrib]
  ring

theorem balanced_code (r : ProbDist X ℝ) (D : X → X → ℝ)
    (hs : ∀ x y, D x y = D y x) (hd : ∀ x, D x x = 1)
    {B : ℝ} (he : ∀ y, r.expect (fun x => D x y) ≤ B) :
    ∃ c : I → X, ∀ i, ∑ j ∈ univ.erase i, D (c i) (c j) ≤ (Fintype.card I - 1 : ℝ) * B := by
  have : Nonempty X := by
    by_contra! h
    simpa using r.sum_eq_one
  obtain ⟨c, _, hc⟩ := Finset.exists_min_image univ
    (fun c : I → X => ∑ a, ∑ b, D (c a) (c b)) univ_nonempty
  refine ⟨c, fun i => ?_⟩
  let t := univ.erase i
  have hm (x : X) : ∑ j ∈ t, D (c i) (c j) ≤ ∑ j ∈ t, D x (c j) := by
    let f := Function.update c i x
    have hf (j) (hj : j ∈ t) : f j = c j := Function.update_of_ne (mem_erase.mp hj).1 _ _
    have h := hc f (mem_univ _)
    rw [split_sum D hs hd c i, split_sum D hs hd f i] at h
    have hu : ∑ a ∈ t, ∑ b ∈ t, D (f a) (f b) = ∑ a ∈ t, ∑ b ∈ t, D (c a) (c b) :=
      sum_congr rfl fun a ha => sum_congr rfl fun b hb => by rw [hf a ha, hf b hb]
    have hv : ∑ j ∈ t, D (f i) (f j) = ∑ j ∈ t, D x (c j) :=
      sum_congr rfl fun j hj => by rw [hf j hj, show f i = x from Function.update_self ..]
    rw [hu, hv] at h
    linarith only [h]
  refine le_trans ((r.expect_const _).symm.le.trans (r.expect_mono hm)) ?_
  simp only [ProbDist.expect, Finset.mul_sum]
  rw [sum_comm]
  refine (sum_le_sum (s := t) (fun j _ => he (c j))).trans ?_
  have hpos : 1 ≤ Fintype.card I := Fintype.card_pos_iff.mpr ⟨i⟩
  simp [t, card_erase_of_mem, Nat.cast_sub hpos]

/-- Under maximum likelihood, an error at output y is charged to the
affinity with the chosen competitor. Ties can be broken arbitrarily. -/
theorem likelihood_error [Nonempty I] (p : I → ProbDist Y ℝ) :
    ∃ d : Y → I, ∀ i, (p i).chance (fun w => d w ≠ i) ≤
      ∑ j ∈ univ.erase i, bhattacharyya (p i) (p j) := by
  choose d _ hd using fun y =>
    Finset.exists_max_image univ (fun i => p i y) univ_nonempty
  refine ⟨d, fun i => ?_⟩
  unfold ProbDist.chance ProbDist.expect bhattacharyya
  rw [Finset.sum_comm (s := univ.erase i)]
  refine Finset.sum_le_sum fun y _ => ?_
  dsimp only
  split
  · next h =>
      rw [mul_one]
      refine le_trans ?_ (single_le_sum
        (f := fun j => √(p i y * p j y)) (fun _ _ => sqrt_nonneg _)
        (mem_erase.mpr ⟨h, mem_univ _⟩))
      refine (Real.sqrt_sq ((p i).nonneg y)).symm.le.trans (Real.sqrt_le_sqrt ?_)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hd y i (mem_univ _)) ((p i).nonneg y)
  rw [mul_zero]
  exact Finset.sum_nonneg fun _ _ => sqrt_nonneg _

omit [DecidableEq I] in
theorem code [Nonempty I] (P : X → ProbDist Y ℝ) (r : ProbDist X ℝ)
    {B : ℝ} (he : ∀ y, r.expect (fun x => bhattacharyya (P x) (P y)) ≤ B) :
    ∃ (c : I → X) (d : Y → I), ∀ i,
      (P (c i)).chance (fun w => d w ≠ i) ≤ (Fintype.card I - 1 : ℝ) * B := by
  classical
  obtain ⟨c, hc⟩ := balanced_code (I := I) r (fun x y => bhattacharyya (P x) (P y))
    (fun _ _ => affinity_symm _ _) (fun _ => affinity_self _) he
  obtain ⟨d, hd⟩ := likelihood_error (fun i => P (c i))
  exact ⟨c, d, fun i => (hd i).trans (hc i)⟩

end Rati.Learning.Coding
