/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BalancedMargin

/-!
# A single two-state prior for the converse

Mix the maximizing pair one quarter of the way towards each other.
The stakes halve and the triangular discrimination of the expected
counts falls by a factor of four. After all observations the overlap
is at least one half.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
    [TopologicalSpace W] {M : Mixtures W} {a : ℝ}

omit [TopologicalSpace W] in
theorem half_overlap [DecidableEq I] (h : separation N p x y ≤ 1 / 2) :
    1 / 2 ≤ 1 - tvDist (joint N p x) (joint N p y) := by
  let P := joint N p x
  let Q := joint N p y
  have hu (i) : |P i - Q i| ≤ term (P i) (Q i) + (P i + Q i) / 4 := by
    have h₁ := cost_lower (P.nonneg i) (Q.nonneg i) (1 / 2)
    have h₂ := cost_lower (P.nonneg i) (Q.nonneg i) (-(1 / 2))
    unfold cost at h₁ h₂
    rw [abs_le]
    constructor <;> linarith only [h₁, h₂]
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ => hu i
  rw [Finset.sum_add_distrib, ← Finset.sum_div, Finset.sum_add_distrib,
    P.sum_eq_one, Q.sum_eq_one] at ht
  have hd : (∑ i, term (P i) (Q i)) ≤ 1 / 2 := (joint_discrimination _ _ _ _).trans h
  change 1 / 2 ≤ 1 - 1 / 2 * ∑ i, |P i - Q i|
  linarith only [ht, hd]

variable [CompactSpace W] [Nonempty W] {u : W → Bool → ℝ}

theorem balanced_pair (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (h : M.Affine (payoffGap u true false)) :
    ∃ v w, separation N p v w ≤ 1 / 2 ∧ ∀ b,
      balancedMargin N p (payoffGap u true false) / 2 ≤
        actionRegret u v b + actionRegret u w b := by
  let g := payoffGap u true false
  rcases balanced_attained N hp hg with hz | ⟨x, y, hd, hx, hy⟩
  · obtain ⟨x⟩ := ‹Nonempty W›
    refine ⟨x, x, by rw [separation_self]; norm_num, fun b => ?_⟩
    rw [hz, zero_div]
    exact add_nonneg (actionRegret_nonneg _ _ _) (actionRegret_nonneg _ _ _)
  let v := M.mix x y (1 / 4)
  let w := M.mix y x (1 / 4)
  have ht : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have hv : g v = balancedMargin N p g / 2 := by
    unfold g v
    rw [h _ _ _ ht, hx, hy]
    ring
  have hw : g w = -(balancedMargin N p g / 2) := by
    unfold g w
    rw [h _ _ _ ht, hx, hy]
    ring
  refine ⟨v, w, ?_, fun b => ?_⟩
  · unfold v w
    rw [ha.symmetric_mix _ _ _ ht]
    linarith only [hd]
  cases b
  · rw [← hv]
    exact (sub_le_sub_right (le_finMax (u v) true) (u v false)).trans
      (le_add_of_nonneg_right (actionRegret_nonneg _ _ _))
  have he : balancedMargin N p (payoffGap u true false) / 2 = u w false - u w true := by
    rw [← neg_sub (u w true) (u w false)]
    exact (neg_eq_iff_eq_neg.mpr hw).symm
  rw [he]
  exact (sub_le_sub_right (le_finMax (u w) false) (u w true)).trans
    (le_add_of_nonneg_left (actionRegret_nonneg _ _ _))

theorem balanced_lower [DecidableEq I] (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hg : Continuous (payoffGap u true false)) (h : M.Affine (payoffGap u true false)) :
    ∃ x y, ∀ d : Data N Y → Bool, balancedMargin N p (payoffGap u true false) / 8 ≤
      ((joint N p x).expect (fun w => actionRegret u x (d w)) +
       (joint N p y).expect (fun w => actionRegret u y (d w))) / 2 := by
  obtain ⟨x, y, hd, hh⟩ := balanced_pair N hp ha hg h
  refine ⟨x, y, fun d => ?_⟩
  have hb := two_point_loss (joint N p x) (joint N p y)
    (fun w => actionRegret_nonneg u x (d w)) (fun w => actionRegret_nonneg u y (d w))
    (fun w => hh (d w))
  have hn := balanced_nonneg N hp hg
  linarith only [hb, mul_le_mul_of_nonneg_left (half_overlap hd) hn]

end Rati.Learning.Experiments.Panels
