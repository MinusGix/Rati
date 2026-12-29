/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffineLikelihoodOrder
import Rati.Learning.PanelModulus

/-! # Ordered experiments along a segment of populations

Each person has an affine observation law. Both replication
within rounds and combining independent rounds preserve the
response order, even when the joint law is far from affine.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open LikelihoodOrder Rati.Math Set

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} [DecidableEq I]

theorem joint_ordered (N : I → ℕ) (h : AffineLaws M p)
    (hx : ∀ i a, 0 < p i x a) (hy : ∀ i a, 0 < p i y a) :
    Ordered (fun t : unitInterval => joint N p (M.mix x y t.val)) := by
  let Q (i : I) (t : unitInterval) := p i (M.mix x y t.val)
  have hp (i) (t : unitInterval) (a) : 0 < Q i t a := by
    refine lt_of_lt_of_eq ?_ (h i a x y t.val t.property).symm
    rcases t.property.1.eq_or_lt with he|he
    · simpa only [← he, sub_zero, one_mul, zero_mul, add_zero] using hx i a
    exact add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr t.property.2) (hx i a).le) (mul_pos he (hy i a))
  have ho (i) : Ordered (Q i) :=
    affine_ordered (p i x) (p i y) (z := (·.val)) (fun t a => h i a x y _ t.property)
      (fun _ _ ht => ht)
  exact Ordered.pi (Q := fun i t => (Q i t).iid (N i))
    (fun i => (ho i).iid (hp i) (N i))
    (fun i t a => Finset.prod_pos (s := Finset.univ) fun j _ => hp i t (a j))

end Rati.Learning.Experiments.Panels
