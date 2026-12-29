/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LocalQuadratic
import Rati.Math.QuadraticExtension

/-!
# From pair comparisons to an unbiased score

A supporting functional at an anchor has the right differences
of expectations on the whole family. Shifting by a constant makes
it unbiased everywhere.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget

variable {Θ A : Type*} [Fintype A] {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ}
    {r v : ℝ}

theorem convex_graph (ha : JointlyAffine K U) :
    Convex ℝ (range fun x => ((K x).prob, U x true)) := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ a b ha' hb he
  obtain ⟨z,hz,hz'⟩ := ha x y b ⟨hb, by linarith⟩
  have ht : 1 - b = a := by linarith
  simp only [ht] at hz hz'
  exact ⟨z,Prod.ext (funext hz) (hz' true)⟩

theorem Comparison.direction (h : Comparison K U r) (ha : JointlyAffine K U)
    (hr : 0 ≤ r) (hv : 0 < v) (hu : ∀ x, v ≤ coinVar (U x true))
    {z : Θ} (hz : Covers K z) :
    ∃ f : A → ℝ, (∀ x, (K x).expect f - (K z).expect f = U x true - U z true) ∧
      (K z).expect (fun i => f i ^ 2) ≤ r * coinVar (U z true) ∧
      ∀ i, K z i = 0 → f i = 0 := by
  have hn := mul_nonneg hr (hv.le.trans (hu z))
  obtain ⟨f,hf,hh,he⟩ := Rati.Math.QuadraticExtension.score _ (K z).nonneg hn
    (convex_graph ha) ⟨_,z,rfl⟩ (by
      rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩
      exact h.coin_bound ha hv hu hz x y)
  refine ⟨f,fun x => ?_,hh,he⟩
  simp only [ProbDist.expect, ← Finset.sum_sub_distrib, ← sub_mul]
  exact hf _ ⟨x,rfl⟩ _ ⟨z,rfl⟩

def centerScore (P : ProbDist A ℝ) (f : A → ℝ) (t : ℝ) (i : A) :=
  f i - P.expect f + t

theorem centerScore_mean (P Q : ProbDist A ℝ) (f : A → ℝ) (t : ℝ) :
    Q.expect (centerScore P f t) = Q.expect f - P.expect f + t := by
  unfold centerScore
  rw [ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect_const]

theorem coinVar_le (t : ℝ) : coinVar t ≤ 1 := by
  unfold coinVar
  nlinarith only [sq_nonneg (t - 1/2)]

theorem shift_spread (P Q : ProbDist A ℝ) (f : A → ℝ) (t : ℝ) :
    spread Q (centerScore P f t) ≤ Q.expect (fun i => f i ^ 2) := by
  rw [spread_eq, centerScore_mean]
  have he (i : A) : centerScore P f t i - (Q.expect f - P.expect f + t) =
      f i - Q.expect f := by unfold centerScore; ring
  simp_rw [he]
  rw [← spread_eq]
  exact sub_le_self _ (sq_nonneg _)

theorem coordinate_bound {P Q : ProbDist A ℝ} {f : A → ℝ} {η : ℝ}
    (he : 0 < η) (h : P.expect (fun i => f i ^ 2) ≤ r)
    (hw : ∀ i, η * Q i ≤ P i) (hz : ∀ i, Q i = 0 → f i = 0) (i : A) :
    |f i| ≤ √(r / (η * Q i)) := by
  rcases (Q.nonneg i).eq_or_lt with hi|hi
  · rw [hz i hi.symm, abs_zero]
    exact sqrt_nonneg _
  refine abs_le_sqrt ((le_div_iff₀ (mul_pos he hi)).mpr ?_)
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_right (hw i) (sq_nonneg _)).trans ?_
  exact (Finset.single_le_sum (f := fun j => P j * f j ^ 2)
    (fun j _ => mul_nonneg (P.nonneg _) (sq_nonneg _)) (Finset.mem_univ i)).trans h

theorem centerScore_bound (P : ProbDist A ℝ) (f : A → ℝ) {c t : ℝ}
    (hf : ∀ i, |f i| ≤ c) (ht : t ∈ Icc (0 : ℝ) 1) (i : A) :
    |centerScore P f t i| ≤ 2 * c + 1 := by
  have he : |P.expect f| ≤ c := by
    rw [abs_le]
    exact ⟨(P.expect_const (-c)).symm.le.trans
      (P.expect_mono fun i => (abs_le.mp (hf i)).1),
      (P.expect_mono fun i => (abs_le.mp (hf i)).2).trans_eq (P.expect_const c)⟩
  rw [centerScore, abs_le]
  constructor <;> linarith only [(abs_le.mp (hf i)).1, (abs_le.mp (hf i)).2,
    (abs_le.mp he).1, (abs_le.mp he).2, ht.1, ht.2]

theorem move_coin {x y z η : ℝ} (hx : x ∈ Icc (0 : ℝ) 1)
    (hy : y ∈ Icc (0 : ℝ) 1) (hz : z ∈ Icc (0 : ℝ) 1)
    (he : 0 ≤ η) (hm : z = (1 - η) * x + η * y) :
    coinVar z ≤ coinVar x + η := by
  have h : |z - x| ≤ η := by
    have hp : |y - x| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [hx.1,hx.2,hy.1,hy.2]
    rw [show z - x = η * (y-x) by rw [hm]; ring, abs_mul, abs_of_nonneg he]
    exact mul_le_of_le_one_right he hp
  have hl : |1-x-z| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [hx.1,hx.2,hz.1,hz.2]
  rw [← sub_le_iff_le_add', coinVar, coinVar,
    show z * (1-z) - x * (1-x) = (z-x) * (1-x-z) by ring]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hl).trans h

end Rati.Learning.SampleConversion
