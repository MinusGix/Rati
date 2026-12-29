/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MenuModulus

/-! # A deterministic action rule from additive gap estimates

Estimate the payoff of every essential action relative to one
common reference, and maximize those estimates. The errors can
be highly dependent. Their squared sum controls squared regret.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}
variable [TopologicalSpace W] {M : Mixtures W}
variable {B : Type*} [Fintype B] [Nonempty B] {u : W → B → ℝ} {L : W → B → ℝ}
    {a b : B} {t r : ℝ}

omit [Fintype I] [TopologicalSpace W] [Nonempty B] in
theorem selection_error (v z : B → ℝ) {a b : B} (hv : v b ≤ v a) (hz : z a ≤ z b) :
    (v a - v b)^2 ≤ 2 * ∑ i, (z i - v i)^2 := by
  classical
  by_cases he : a = b
  · rw [he, sub_self, zero_pow (by decide)]
    positivity
  have hh := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => (z i - v i)^2)
    (Finset.subset_univ {a,b}) (fun i _ _ => sq_nonneg _)
  rw [Finset.sum_pair he] at hh
  have h := pow_le_pow_left₀ (sub_nonneg.mpr hv)
    (show v a - v b ≤ (z b - v b) - (z a - v a) by linarith only [hz]) 2
  linarith only [hh, h, sq_nonneg (z b - v b + (z a - v a))]

variable [DecidableEq I] [CompactSpace W] [Nonempty W]

theorem estimate_menu (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a)) :
    ∃ d : Data N Y → B, (∀ w, Essential u (d w)) ∧
      ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w) ^ 2) ≤
        (Fintype.card B : ℝ) * menuModulus N p u ^ 2 := by
  classical
  let E := {a // Essential u a}
  obtain ⟨b, hb, _⟩ := essential_optimal hu hm (Classical.arbitrary W)
  have : Nonempty E := ⟨⟨b, hb⟩⟩
  let f (a : E) := payoffGap u a.val b
  have h (a : E) : ∃ z : Data N Y → ℝ, ∀ x,
      (joint N p x).expect (fun w => (z w - f a x)^2) ≤ menuModulus N p u ^ 2 / 2 := by
    have hc : Continuous (f a) := payoffGap_continuous hu _ _
    obtain ⟨s, c, _, hh⟩ := estimator N hp ha hc (payoffGap_affine hm _ _)
    refine ⟨estimate N s c (modulus N p (f a)), fun x => (hh x).trans ?_⟩
    exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (modulus_nonneg N hp hc)
      (gap_le_menu N p a.property hb) 2) zero_le_two
  choose z hz using h
  choose d hd using fun w => finMax_exists (fun a => z a w)
  refine ⟨fun w => (d w).val, fun w => (d w).property, fun x => ?_⟩
  obtain ⟨a, he, ho⟩ := essential_optimal hu hm x
  have hv : finMax (u x) = u x a := sub_eq_zero.mp (actionRegret_zero.mpr ho)
  have hbound (w) : actionRegret u x (d w).val ^ 2 ≤
      2 * ∑ i, (z i w - f i x)^2 := by
    have h₁ : f (d w) x ≤ f ⟨a, he⟩ x := sub_le_sub_right (ho (d w).val) _
    have h₂ : z ⟨a, he⟩ w ≤ z (d w) w :=
      (le_finMax (fun i => z i w) ⟨a, he⟩).trans_eq (hd w)
    rw [actionRegret, hv, show u x a - u x (d w).val =
      f ⟨a, he⟩ x - f (d w) x by unfold f payoffGap; ring]
    exact selection_error (fun i => f i x) (fun i => z i w) h₁ h₂
  refine ((joint N p x).expect_mono hbound).trans ?_
  rw [ProbDist.expect_const_mul, ProbDist.expect_sum _ (fun i w => (z i w - f i x)^2)]
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hz i x) zero_le_two).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card E : ℝ) ≤ Fintype.card B := by
    exact_mod_cast Fintype.card_le_of_injective (fun i : E => i.val) Subtype.val_injective
  linarith only [mul_le_mul_of_nonneg_right hcard (sq_nonneg (menuModulus N p u))]

theorem menu_rule (N : I → ℕ) (hp : ContinuousLaws p) (ha : AffineLaws M p)
    (hu : ∀ a, Continuous (fun w => u w a)) (hm : ∀ a, M.Affine (fun w => u w a)) :
    ∃ d : Data N Y → B, ∀ x, (joint N p x).expect (fun w => actionRegret u x (d w)) ≤
      √(Fintype.card B) * menuModulus N p u := by
  obtain ⟨d, _, h⟩ := estimate_menu N hp ha hu hm
  refine ⟨d, fun x => ?_⟩
  have hh := ((joint N p x).expect_abs_le_sqrt (fun w => actionRegret u x (d w))).trans
    (Real.sqrt_le_sqrt (h x))
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (menu_nonneg N hp hu)] at hh
  simpa only [abs_of_nonneg (actionRegret_nonneg _ _ _)] using hh

end Rati.Learning.Experiments.Panels
