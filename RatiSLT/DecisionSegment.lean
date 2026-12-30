/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixedActions
import RatiSLT.PopulationMean

/-! # Interpolating between two decision problems

Each fixed rule has affine risk as the prior moves along
a segment. Lowering the risk at both endpoints lowers it
everywhere. The optimum itself need only be concave.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {I D : Type*} {p q x t : unitInterval} {a b c r : ℝ}

def blend (t : unitInterval) (a b : ℝ) := (1 - t.val) * a + t.val * b

theorem blend_mono (t : unitInterval) {a' b' : ℝ} (ha : a ≤ a') (hb : b ≤ b') :
    blend t a b ≤ blend t a' b' :=
  add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left hb t.property.1)

theorem blend_const (t : unitInterval) (a : ℝ) : blend t a a = a := by unfold blend; ring

theorem blend_mul (t : unitInterval) (a b c : ℝ) :
    blend t (c * a) (c * b) = c * blend t a b := by unfold blend; ring

theorem blend_strict (t : unitInterval) {a' b' : ℝ} (ha : a < a') (hb : b < b') :
    blend t a b < blend t a' b' := by
  rcases t.property.1.eq_or_lt with he|he
  · simpa only [blend, ← he, sub_zero, one_mul, zero_mul, add_zero] using ha
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ha.le (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left hb he)

theorem blend_segment (hx : x ∈ Icc p q) : ∃ t, blend t p.val q.val = x.val := by
  have hc : Continuous fun t : unitInterval => blend t p.val q.val := by unfold blend; fun_prop
  exact intermediate_value_univ 0 1 hc (show x.val ∈ Icc _ _ by
    simp only [blend, show (0 : unitInterval).val = 0 from rfl,
      show (1 : unitInterval).val = 1 from rfl, sub_zero, one_mul, zero_mul, add_zero,
      sub_self, zero_add]
    exact hx)

structure Problem (I D : Type*) where
  pure : I → D
  draw : unitInterval → I → I → D
  risk : D → unitInterval → ℝ
  best : unitInterval → ℝ
  lower : ∀ d x, best x ≤ risk d x
  attained : ∀ x, ∃ i, risk (pure i) x = best x
  affine : ∀ d x, risk d x = blend x (risk d 0) (risk d 1)
  lottery : ∀ t i j x, risk (draw t i j) x = blend t (risk (pure i) x) (risk (pure j) x)

variable (A : Problem I D)

theorem Problem.interpolate (he : blend t p.val q.val = x.val) (d : D) :
    A.risk d x = blend t (A.risk d p) (A.risk d q) := by
  rw [A.affine d x, A.affine d p, A.affine d q]
  unfold blend at he ⊢
  rw [← he]
  ring

theorem Problem.concave (he : blend t p.val q.val = x.val) :
    blend t (A.best p) (A.best q) ≤ A.best x := by
  obtain ⟨i, hi⟩ := A.attained x
  rw [← hi, A.interpolate he]
  exact blend_mono t (A.lower _ _) (A.lower _ _)

theorem Problem.positive (ha : 0 < A.best p) (hb : 0 < A.best q) (hx : x ∈ Icc p q) :
    0 < A.best x := by
  obtain ⟨t, ht⟩ := blend_segment hx
  exact (blend_const t 0).symm.trans_lt ((blend_strict t ha hb).trans_le (A.concave ht))

end Rati.SLT.DecisionInterval
