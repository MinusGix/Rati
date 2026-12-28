/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryRegression

/-!
# Risk and likelihood bounds via a diagonal quadratic majorant

The two-sided likelihood comparison holds simultaneously for all candidate
coefficients. The same bound gives a finite-sample risk estimate by maximizing
likelihood over any compact, possibly singular, feasible set. The estimator
does not need to know which coefficients are estimable.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression

open Rati.Learning DiscountProbe Finset Set

variable {ι J : Type*} [Fintype ι] [Fintype J] {b : J → ι → ℝ}

/-- A positive diagonal form dominating squared prediction error. One
can first change coordinates, for example by completing the square. A
uniform bound on the gap is only needed on feasible differences. -/
structure DiagonalBound (b : J → ι → ℝ) where
  weight : J → ℝ
  pos : ∀ j, 0 < weight j
  dominates : ∀ z, strength (predict b z) ≤ ∑ j, weight j * z j ^ 2

/-- A simple choice for orthogonal columns, including zero columns. -/
def Orthogonal.diagonal (hb : Orthogonal b) : DiagonalBound b where
  weight j := 2 + strength (b j)
  pos j := by have := strength_nonneg (b j); positivity
  dominates z := by
    rw [hb.energy]
    exact sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)

namespace DiagonalBound

variable (q : DiagonalBound b)

def distanceSq (z : J → ℝ) := ∑ j, q.weight j * z j ^ 2

def gap (z : J → ℝ) := q.distanceSq z - strength (predict b z)

/-- Score normalized separately in each column. -/
def noise (v : ι → ℝ) (x : ι → Bool) :=
  ∑ j, projection v (b j) x ^ 2 / q.weight j

theorem column_le (j : J) : strength (b j) ≤ q.weight j := by
  classical
  let z (k : J) : ℝ := if k = j then 1 else 0
  have h : predict b z = b j := by ext i; simp [predict, z]
  simpa [h, z] using q.dominates z

theorem gap_nonneg (z : J → ℝ) : 0 ≤ q.gap z := sub_nonneg.mpr (q.dominates z)

theorem orthogonal_gap (hb : Orthogonal b) (z : J → ℝ) :
    hb.diagonal.gap z = 2 * strength z := by
  rw [gap, hb.energy, distanceSq, sub_eq_iff_eq_add]
  unfold strength
  rw [Finset.mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp only [Orthogonal.diagonal, strength]; ring

theorem projection_bound (v : ι → ℝ) (z : J → ℝ) (x : ι → Bool) :
    |projection v (predict b z) x| ≤
      curvature / 2 * q.distanceSq z + q.noise v x / (2 * curvature) := by
  rw [projection_predict, distanceSq, noise, Finset.mul_sum, sum_div, ← sum_add_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_)
  have ht := q.pos j
  rw [← mul_assoc]
  exact abs_le.mpr (score_product_bounds curvature_pos ht
    (le_of_eq (div_mul_cancel₀ _ ht.ne').symm))

variable [DecidableEq ι]

theorem noise_mean_le (v : ι → ℝ) :
    (law v).expect (q.noise v) ≤ Fintype.card J := by
  unfold noise
  rw [ProbDist.expect_sum]
  refine (sum_le_sum (g := fun _ => (1 : ℝ)) fun j _ => ?_).trans_eq (by simp)
  have hb := q.pos j
  simp only [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith only [projection_moment_le v (b j), q.column_le j]

/-- A comparison with a quadratic kernel. The offset only uses the true
score and the gap between the two quadratic forms. -/
theorem log_ratio_bounds {z w : J → ℝ}
    (hz : ∀ i, |predict b z i| ≤ 1) (hw : ∀ i, |predict b w i| ≤ 1) (x : ι → Bool) :
    let D := curvature * q.gap (w - z) + q.noise (predict b z) x / (2 * curvature)
    let L := Real.log (law (predict b w) x) - Real.log (law (predict b z) x)
    (-D) - ((1 + curvature) / 2) * q.distanceSq (w - z) ≤ L ∧
    L ≤ D - curvature / 2 * q.distanceSq (w - z) := by
  obtain ⟨hl, hu⟩ := kl_bounds hz hw
  have hp := abs_le.mp (q.projection_bound (predict b z) (w - z) x)
  rw [predict_sub] at hl hu
  dsimp only
  rw [log_ratio, predict_sub]
  have h := q.gap_nonneg (w - z)
  have hk := mul_nonneg curvature_pos.le h
  unfold gap at h hk ⊢
  constructor <;> linarith only [hl, hu, hp.1, hp.2, h, hk]

/-- Deterministic error guarantee for any candidate fitting at least as
well as the true coefficients. -/
theorem fit_bound {z w : J → ℝ}
    (hz : ∀ i, |predict b z i| ≤ 1) (hw : ∀ i, |predict b w i| ≤ 1)
    {x : ι → Bool} (h : law (predict b z) x ≤ law (predict b w) x) :
    curvature ^ 2 * q.distanceSq (w - z) ≤
      2 * curvature ^ 2 * q.gap (w - z) + q.noise (predict b z) x := by
  have he := (q.log_ratio_bounds hz hw x).2
  have hs := Real.log_le_log (law_pos _ _) h
  have hk := curvature_pos
  have ht := mul_le_mul_of_nonneg_left ((sub_nonneg.mpr hs).trans he)
    (show 0 ≤ 2 * curvature by positivity)
  rw [mul_zero, mul_sub, mul_add, mul_div_cancel₀ _ (by positivity : 2 * curvature ≠ 0)] at ht
  linarith only [ht]

/-- A uniform risk bound for any maximum likelihood fit on a bounded
feasible set. All coordinates are controlled by the same estimate. -/
theorem fit_risk {z : J → ℝ}
    (hz : ∀ i, |predict b z i| ≤ 1) {est : (ι → Bool) → J → ℝ}
    (he : ∀ x i, |predict b (est x) i| ≤ 1)
    (hm : ∀ x, law (predict b z) x ≤ law (predict b (est x)) x)
    {L : ℝ} (hd : ∀ x, q.gap (est x - z) ≤ L) :
    (law (predict b z)).expect (fun x => q.distanceSq (est x - z)) ≤
      2 * L + Fintype.card J / curvature ^ 2 := by
  have hk := curvature_pos
  have h (x) := (q.fit_bound hz (he x) (hm x)).trans (add_le_add_left
    (mul_le_mul_of_nonneg_left (hd x) (by positivity : 0 ≤ 2 * curvature ^ 2)) _)
  have hi := (law (predict b z)).expect_mono h
  rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_const] at hi
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < curvature ^ 2)).mp
  rw [mul_add, mul_div_cancel₀ _ (by positivity : curvature ^ 2 ≠ 0)]
  linarith only [hi, q.noise_mean_le (predict b z)]

/-- Existence of one joint estimator with the stated coordinate risk
at every truth. The feasible set need not have interior. -/
theorem exists_estimator
    {C : Set (J → ℝ)} (hc : IsCompact C) (hn : C.Nonempty)
    (hC : ∀ z ∈ C, ∀ i, |predict b z i| ≤ 1)
    {L : ℝ} (hd : ∀ z ∈ C, ∀ w ∈ C, q.gap (w - z) ≤ L) :
    ∃ est : (ι → Bool) → J → ℝ, (∀ x, est x ∈ C) ∧ ∀ z ∈ C, ∀ j,
      (law (predict b z)).expect (fun x => (est x j - z j) ^ 2) ≤
        (2 * L + Fintype.card J / curvature ^ 2) / q.weight j := by
  have hmax (x : ι → Bool) := hc.exists_isMaxOn hn
    ((continuous_law x).comp (show Continuous (predict b) by
      unfold predict; fun_prop)).continuousOn
  choose est he hm using hmax
  refine ⟨est, he, fun z hz j => ?_⟩
  have hu := q.fit_risk (hC z hz) (fun x => hC _ (he x))
    (fun x => hm x hz) (fun x => hd z hz _ (he x))
  rw [le_div_iff₀ (q.pos j), mul_comm,
    ← ProbDist.expect_const_mul]
  refine le_trans ((law _).expect_mono fun x => ?_) hu
  exact single_le_sum (f := fun k => q.weight k * (est x - z) k ^ 2)
    (fun k _ => mul_nonneg (q.pos k).le (sq_nonneg _)) (mem_univ j)

end DiagonalBound
end Rati.SLT.BinaryRegression
