/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ReferenceEntropy
import Rati.Condensation.SupportBound

/-!
# Deterministic approximation of a finite probability vector

Minimize the sum of squared errors over all assignments of atoms.
Moving one atom bounds each discrepancy by the largest atom, with
no factor for the number of outputs. Targets may include zeros.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {U K : Type} [Fintype U] [Fintype K] (μ : Law U) (w : K → ℝ)

open Classical in
private theorem move (f : U → K) (a : U) (j : K) (ne : f a ≠ j) :
    ∃ g : U → K, (∑ i, (μ.mass g i - w i)^2) = (∑ i, (μ.mass f i - w i)^2) +
      (2 * μ.p a) * (μ.p a - ((μ.mass f (f a) - w (f a)) - (μ.mass f j - w j))) := by
  let g : U → K := fun u => if u = a then j else f u
  have diff (i) : μ.mass g i - μ.mass f i =
      (if i = j then μ.p a else 0) - (if i = f a then μ.p a else 0) := by
    rw [mass,mass,← Finset.sum_sub_distrib,Finset.sum_eq_single a]
    · simp [g,eq_comm]
    · intro u _ nu
      simp [g,nu]
    simp
  let gain (i) := 2 * μ.p a * (μ.mass f i - w i) + μ.p a ^ 2
  let loss (i) := -(2 * μ.p a * (μ.mass f i - w i)) + μ.p a ^ 2
  have step (i) : (μ.mass g i - w i)^2 = (μ.mass f i - w i)^2 +
      (if i = j then gain i else 0) + (if i = f a then loss i else 0) := by
    rw [sub_eq_iff_eq_add.mp (diff i)]
    unfold gain loss
    split_ifs <;> grind
  refine ⟨g,?_⟩
  simp only [step,Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,ite_true,gain,loss]
  ring

/-- Coalesce atoms deterministically. Each output mass differs from its
target by less than the supplied strict upper bound on input atoms. -/
theorem approximate (hw : ∀ i, 0 ≤ w i) (total : ∑ i, w i = 1)
    {δ : ℝ} (small : ∀ a, μ.p a < δ) :
    ∃ f : U → K, dist (μ.mass f) w < δ := by
  classical
  have : Nonempty K := by by_contra! empty; simp at total
  have pos : 0 < δ := by obtain ⟨a⟩ := μ.nonempty; exact (μ.pos a).trans (small a)
  obtain ⟨f,_,best⟩ := Finset.univ.exists_min_image
    (fun f : U → K => ∑ i, (μ.mass f i - w i)^2) Finset.univ_nonempty
  let e (i) := μ.mass f i - w i
  have gap (i j) (hi : 0 < e i) : e i - e j < δ := by
    by_contra! big
    have m : 0 < μ.mass f i := by unfold e at hi; linarith [hw i]
    obtain ⟨a,rfl⟩ := (μ.mass_pos_iff f i).mp m
    have ne : f a ≠ j := by rintro rfl; linarith
    obtain ⟨g,h⟩ := μ.move w f a j ne
    have b := best g (Finset.mem_univ g)
    have t := mul_neg_of_pos_of_neg (mul_pos two_pos (μ.pos a))
      (sub_neg.mpr ((small a).trans_le big))
    unfold e at t
    linarith only [t,b,h]
  have zero : ∑ i, e i = 0 := by simp [e,Finset.sum_sub_distrib,μ.mass_sum,total]
  refine ⟨f,(dist_pi_lt_iff pos).mpr fun i => ?_⟩
  rw [Real.dist_eq]
  change |e i| < δ
  rw [abs_lt]
  constructor
  · by_contra! bad
    have ex : ∃ j, 0 < e j := by
      by_contra! h
      have a := Finset.sum_lt_sum (s := Finset.univ) (fun k _ => h k)
        ⟨i,Finset.mem_univ i,by linarith⟩
      simp [zero] at a
    obtain ⟨j,hj⟩ := ex
    linarith only [bad,hj,gap j i hj]
  by_contra! bad
  have ex : ∃ j, e j ≤ 0 := by
    by_contra! h
    have a := Finset.sum_pos (fun j (_ : j ∈ Finset.univ) => h j) Finset.univ_nonempty
    linarith
  obtain ⟨j,hj⟩ := ex
  linarith only [bad,hj,gap i j (pos.trans_le bad)]

end Rati.Condensation.Law
