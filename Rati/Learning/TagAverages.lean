/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel
import Rati.Math.EndpointMixture

/-!
# Realizing two finite mixtures on the same tag distribution

A tag can carry a pair of independent indices. Giving one index
to each experiment keeps the tag frequencies identical.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

variable {I : Type*} {a b w : ℝ} {f : ℝ → I → ℝ}

theorem finite_mixture {x : I → ℝ} (hx : x ∈ convexHull ℝ (f '' Ico a b)) :
    ∃ (A : Type) (_ : Fintype A) (P : ProbDist A ℝ) (r : A → ℝ),
      (∀ j, r j ∈ Ico a b) ∧ ∀ i, P.expect (fun j => f (r j) i) = x i := by
  obtain ⟨A,hA,p,z,hp,hs,hz,he⟩ := mem_convexHull_iff_exists_fintype.mp hx
  choose r hr h using hz
  refine ⟨A,hA,⟨p,hp,hs⟩,r,hr,fun i => ?_⟩
  rw [← he,Finset.sum_apply]
  simp only [h,Pi.smul_apply,smul_eq_mul]
  rfl

variable {A B : Type*} [Fintype A] [Fintype B]

def extra (P : ProbDist A ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) : ProbDist (Option A) ℝ where
  prob i := i.elim w (fun j => (1-w)*P j)
  nonneg := by
    rintro (_|j)
    · exact hw.1.le
    exact mul_nonneg (sub_nonneg.mpr hw.2.le) (P.nonneg _)
  sum_eq_one := by
    simp [Fintype.sum_option,← Finset.mul_sum,sum_eq_one]

theorem extra_expect (P : ProbDist A ℝ) (hw : w ∈ Ioo (0 : ℝ) 1) (g : Option A → ℝ) :
    (extra P hw).expect g = w * g none + (1-w) * P.expect (fun j => g (some j)) := by
  simp [extra,expect,Fintype.sum_option,mul_assoc,← Finset.mul_sum]

theorem left_expect (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (g : A → ℝ) :
    (P.prod Q).expect (fun i => g i.1) = P.expect g := by
  simp only [expect,Fintype.sum_prod_type,ProbDist.prod_apply,← Finset.sum_mul,← Finset.mul_sum,
    sum_eq_one,mul_one]

theorem right_expect (P : ProbDist A ℝ) (Q : ProbDist B ℝ) (g : B → ℝ) :
    (P.prod Q).expect (fun i => g i.2) = Q.expect g := by
  simp only [expect,Fintype.sum_prod_type,ProbDist.prod_apply,mul_assoc,← Finset.mul_sum,
    ← Finset.sum_mul,sum_eq_one,one_mul]

open Classical in
def endpoint (P : ProbDist A ℝ) (u : A → ℝ) :=
  P.expect fun i => if u i = 1 then 1 else 0

/-- The first assignment is perfect on exactly a prescribed
fraction of the tags. The second is strictly imperfect everywhere.
Both stay above any prescribed floor below one. -/
theorem matched [Finite I] (ha : a < 1) (hw : w ∈ Ioo (0 : ℝ) 1)
    (hf : ContinuousWithinAt f (Ico a 1) 1) :
    ∃ (T : Type) (_ : Fintype T) (P : ProbDist T ℝ) (u v : T → ℝ),
      (∀ j, u j ∈ Icc a 1) ∧ (∀ j, v j ∈ Ico a 1) ∧ endpoint P u = w ∧
      ∀ i, P.expect (fun j => f (u j) i) = P.expect (fun j => f (v j) i) := by
  classical
  let := Fintype.ofFinite I
  obtain ⟨x,hx,hy⟩ := interior_mixtures ha hw hf
  obtain ⟨A,hA,P,r,hr,he⟩ := finite_mixture hx
  obtain ⟨B,hB,Q,s,hs,hh⟩ := finite_mixture hy
  let u (j : Option A) := j.elim 1 r
  refine ⟨Option A × B,inferInstance,(extra P hw).prod Q,
    fun j => u j.1,fun j => s j.2,?_,fun j => hs _,?_,fun i => ?_⟩
  · rintro ⟨(_|j),k⟩
    · exact ⟨ha.le,le_rfl⟩
    exact ⟨(hr j).1,(hr j).2.le⟩
  · have hz : (fun j => if r j = 1 then (1:ℝ) else 0) = fun _ => 0 :=
      funext fun j => ite_eq_right (hr j).2.ne
    rw [endpoint,left_expect _ _ (fun j => if u j = 1 then 1 else 0),extra_expect]
    change w * (if (1:ℝ) = 1 then 1 else 0) +
      (1-w)*P.expect (fun j => if r j = 1 then 1 else 0) = w
    rw [hz,expect_const]
    simp
  rw [left_expect _ _ (fun j => f (u j) i),right_expect _ _ (fun j => f (s j) i),
    extra_expect,hh]
  change w * f 1 i + (1-w)*P.expect (fun j => f (r j) i) = _
  rw [he,Pi.add_apply,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,add_comm]

end Rati.Learning.SampleConversion.BinarySource.Tags
