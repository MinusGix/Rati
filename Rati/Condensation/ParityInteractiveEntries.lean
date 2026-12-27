/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveRows
import Rati.Condensation.ParityParallelVisible

/-!
# Conditional entropy of split labels
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Local Parallel Dialogue TwoReader

variable {I S : Type} [Fintype I] [Fintype S]
  (n : Noise) (x : Axis I) (f : I → S)

theorem pair_rows :
    (conditional n x false).H f + (conditional n x true).H f =
      2 * ∑ z, entry n.p (output x f false z) (output x f true z) := by
  rw [row_eq,row_eq,rowPrice,rowPrice,← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_congr rfl fun z _ => by simp [entry,Local.chance,output]; ring

/-- A bound valid even for many-valued local messages. A label of
marginal probability b/2 contributes an extra -b log b. -/
theorem rows_bonus :
    2 * binEntropy n.p + ∑ z, negMulLog (2*x.marginal.mass f z) ≤
      (conditional n x false).H f + (conditional n x true).H f := by
  rw [pair_rows,Finset.mul_sum]
  have g : (∑ z, 2*x.marginal.mass f z) = 2 := by
    simp_rw [← output_total,Finset.sum_add_distrib,output_sum]
    norm_num
  rw [← g,Finset.sum_mul,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro z _
  have h := entry_floor n (output_mem x f false z).1 (output_mem x f true z).1
  rw [g]
  rw [output_total,pure_entry] at h
  linarith only [h]

omit [Fintype S] in
/-- With no majority, an existing group of width at most one third
raises the sum by at least three halves of log two times its width. -/
theorem small_bonus [Finite S] (h : ∀ z, x.marginal.mass f z ≤ 1 / 2) (z : S)
    (small : 2 * x.marginal.mass f z ≤ 1 / 3) :
    2 * binEntropy n.p + (3/2)*log 2*(2*x.marginal.mass f z) ≤
      (conditional n x false).H f + (conditional n x true).H f := by
  let _ := Fintype.ofFinite S
  refine le_trans ?_ (rows_bonus n x f)
  apply add_le_add le_rfl
  refine le_trans ?_ (Finset.single_le_sum
    (f := fun z => negMulLog (2*x.marginal.mass f z))
    (fun j _ => negMulLog_nonneg (mul_nonneg (by norm_num) (x.marginal.mass_nonneg f j))
      (by linarith only [h j])) (Finset.mem_univ z))
  rcases (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (x.marginal.mass_nonneg f z)).eq_or_lt with e|p
  · simp [← e]
  have l := log_le_log p small
  rw [one_div,log_inv] at l
  have g := log_le_log (show (0 : ℝ) < 2^3 by norm_num) (show (2:ℝ)^3 ≤ 3^2 by norm_num)
  rw [log_pow,log_pow] at g
  norm_num at g
  rw [negMulLog]
  linarith only [mul_le_mul_of_nonneg_right l p.le,mul_le_mul_of_nonneg_right g p.le]

private theorem quiet_entry {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (u : a + b ≤ 1) :
    entry n.p (1-(a+b)) 1 ≤ entry n.p (1-a) (1-b) := by
  have l : n.p*(a+b) ≤ mix n.p a b := by
    unfold mix
    linarith only [mul_nonneg (show 0 ≤ 1-2*n.p by linarith only [n.small]) ha]
  have k : mix n.p a b ≤ (1-n.p)*(a+b) := by
    unfold mix
    linarith only [mul_nonneg (show 0 ≤ 1-2*n.p by linarith only [n.small]) hb]
  have m := Converse.concentrate
    (concaveOn_negMulLog.subset (Icc_subset_Ici_self : Icc (0:ℝ) 1 ⊆ Ici 0)
      (convex_Icc _ _))
    (show 0 ≤ 1-(1-n.p)*(a+b) by linarith only [u,mul_nonneg n.pos.le (add_nonneg ha hb)])
    (show 1-n.p*(a+b) ≤ 1 from sub_le_self _ (mul_nonneg n.pos.le (add_nonneg ha hb)))
    (sub_le_sub_left k 1) (sub_le_sub_left l 1)
    (y := 1-mix n.p b a) (by unfold mix; ring)
  have e : mix n.p (1-(a+b)) 1 = 1-(1-n.p)*(a+b) := by unfold mix; ring
  have d : mix n.p 1 (1-(a+b)) = 1-n.p*(a+b) := by unfold mix; ring
  rw [entry,entry,e,d,mix_compl,mix_compl]
  exact div_le_div_of_nonneg_right m (by norm_num)

private theorem split_bonus {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    negMulLog (a+b) + 2*log 2*min a b ≤ negMulLog a + negMulLog b := by
  have g {a b : ℝ} (p : 0 ≤ a) (h : a ≤ b) : 2*log 2*a ≤ pairEntropy a b := by
    have d := pair_add_le p p (le_refl 0) (sub_nonneg.mpr h)
    rw [add_zero,add_sub_cancel] at d
    have m := scale_pair 1 1 a
    have e : pairEntropy 1 1 = 2*log 2 := by
      norm_num [pairEntropy,negMulLog]
    simp only [mul_one,e] at m
    rw [m] at d
    simpa [pairEntropy,mul_comm,mul_left_comm,mul_assoc] using d
  rcases le_total a b with k|k
  · rw [min_eq_left k]
    have m := g ha k
    unfold pairEntropy at m
    linarith only [m]
  rw [min_eq_right k]
  have m := g hb k
  rw [pairEntropy,add_comm b a] at m
  linarith only [m]

/-- The two marks record early exit, late exit or no exit. -/
def stage {K : Type} (u v : K → Bool) (i : K) : Option Bool :=
  if v i then some (u i) else none

theorem stages {u v : I → Bool} (h : u ≤ v) (s : width x v ≤ 1) :
    2 * side n.p (width x v) + 2*log 2*min (width x u) (width x v - width x u) ≤
      (conditional n x false).H (stage u v) + (conditional n x true).H (stage u v) := by
  have a : hit (stage u v) none = fun i => !v i := by
    funext i
    cases g : v i <;> simp [hit,stage,g]
  have b : hit (stage u v) (some true) = u := by
    funext i
    have k := h i
    cases g : u i
    · cases l : v i <;> simp [hit,stage,g,l]
    have l := Bool.eq_true_of_true_le (show true ≤ v i by rwa [g] at k)
    simp [hit,stage,g,l]
  have c (z : Bool) : output x (stage u v) z (some false) = rate x v z - rate x u z := by
    have k := output_sum x (stage u v) z
    rw [Fintype.sum_option,Fintype.sum_bool] at k
    rw [show output x (stage u v) z (some true) = rate x u z by rw [output,b],
      show output x (stage u v) z none = 1-rate x v z by rw [output,a,rate_compl]] at k
    linarith only [k]
  have d := quiet_entry n (rate_mem x v false).1 (rate_mem x v true).1 s
  have e := entry_floor n (rate_mem x u false).1 (rate_mem x u true).1
  have k := entry_floor n (sub_nonneg.mpr (rate_le x h false)) (sub_nonneg.mpr (rate_le x h true))
  have r := split_bonus (width_nonneg x u) (sub_nonneg.mpr (width_le x h))
  rw [add_sub_cancel] at r
  rw [pair_rows,Fintype.sum_option,Fintype.sum_bool,c,c,← entry_mark]
  simp only [output,a,b,rate_compl]
  rw [show rate x v false - rate x u false + (rate x v true - rate x u true) =
      width x v - width x u by unfold width; ring] at k
  rw [← width] at e d
  rw [pure_entry] at e k
  rw [pure_entry]
  linarith only [d,e,k,r]

end Rati.Condensation.NoisyParity.Masks.Interactive
