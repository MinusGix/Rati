/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BothOutcomes

/-!
# How much information about a binary source survives one measurement?

At a bias t in the open unit interval the fraction is the ratio
of Fisher information after and before measurement. Expressing
it as one minus a sum of reciprocals gives a continuous concave
extension to both endpoints, even if some readings disappear.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist
open Channel.BinaryMixture Rati.Math.Triangular

variable {A : Type*} [Fintype A] (K : Channel Bool A ℝ) {s t : ℝ}

/-- A finite formula, including at zero and one. Empty cells contribute zero. -/
def fraction (t : ℝ) :=
  1 - ∑ i, K false i * K true i / row K t i

theorem row_positive (ht : t ∈ Icc (0 : ℝ) 1) {i : A} (hp : 0 < K false i)
    (hq : 0 < K true i) : 0 < row K t i := by
  rcases ht.1.eq_or_lt with h | h
  · simpa [row,← h] using hp
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hp.le) (mul_pos h hq)

theorem fraction_continuous : ContinuousOn (fraction K) (Icc (0 : ℝ) 1) := by
  unfold fraction
  refine continuousOn_const.sub (continuousOn_finsetSum _ fun i _ => ?_)
  rcases ((K false).nonneg i).eq_or_lt with hp | hp
  · simp [← hp,continuousOn_const]
  rcases ((K true).nonneg i).eq_or_lt with hq | hq
  · simp [← hq,continuousOn_const]
  have h : Continuous fun t => row K t i := by unfold row; fun_prop
  exact continuousOn_const.div h.continuousOn fun _ ht => (row_positive K ht hp hq).ne'

theorem reciprocal_mix {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    1 / ((1-s)*u + s*v) ≤ (1-s) / u + s / v := by
  have hd : 0 < (1-s)*u + s*v := by
    rcases hs.1.eq_or_lt with h | h
    · simpa [← h] using hu
    exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hs.2) hu.le) (mul_pos h hv)
  rw [div_le_iff₀ hd]
  field_simp
  linarith only [mul_nonneg (mul_nonneg hs.1 (sub_nonneg.mpr hs.2)) (sq_nonneg (u-v))]

theorem fraction_mix {a b : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1-s)*fraction K a + s*fraction K b ≤ fraction K ((1-s)*a + s*b) := by
  have hi (i : A) :
      K false i * K true i / row K ((1-s)*a + s*b) i ≤
        (1-s) * (K false i * K true i / row K a i) +
          s * (K false i * K true i / row K b i) := by
    rcases ((K false).nonneg i).eq_or_lt with hp | hp
    · simp [← hp]
    rcases ((K true).nonneg i).eq_or_lt with hq | hq
    · simp [← hq]
    have he : row K ((1-s)*a + s*b) i = (1-s)*row K a i + s*row K b i := by
      unfold row
      ring
    rw [he]
    have hh := mul_le_mul_of_nonneg_left (reciprocal_mix (row_positive K ha hp hq)
      (row_positive K hb hp hq) hs) (mul_pos hp hq).le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have h := Finset.sum_le_sum (s:=Finset.univ) fun i _ => hi i
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at h
  unfold fraction
  linarith only [h]

/-- Only the worse endpoint can set the minimum. -/
theorem endpoint_min {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b)
    (ht : t ∈ Icc a b) :
    min (fraction K a) (fraction K b) ≤ fraction K t := by
  let s := (t-a)/(b-a)
  have hs : s ∈ Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right ht.2 a)⟩
  have he : (1-s)*a + s*b = t := by
    linarith only [show s*(b-a) = t-a from div_mul_cancel₀ _ (sub_pos.mpr hab).ne']
  have h := fraction_mix K ⟨ha,hab.le.trans hb⟩ ⟨ha.trans hab.le,hb⟩ hs
  rw [he] at h
  refine le_trans ?_ h
  linarith only [mul_le_mul_of_nonneg_left (min_le_left (fraction K a) (fraction K b))
    (sub_nonneg.mpr hs.2),mul_le_mul_of_nonneg_left
    (min_le_right (fraction K a) (fraction K b)) hs.1]

theorem fraction_half : fraction K (1 / 2) = (K false).triangular (K true) / 2 := by
  have hi (i : A) :
      (K false i + K true i)/2 - K false i*K true i / row K (1/2) i =
        term (K false i) (K true i) / 2 := by
    rcases (add_nonneg ((K false).nonneg i) ((K true).nonneg i)).eq_or_lt with h | h
    · have hp : K false i = 0 := by linarith only [h,(K false).nonneg i,(K true).nonneg i]
      have hq : K true i = 0 := by linarith only [h,hp]
      simp [hp,hq,term]
    rw [term,show row K (1/2) i = (K false i+K true i)/2 by unfold row; ring]
    field_simp
    ring
  have he := Finset.sum_congr (s₁:=Finset.univ) rfl fun i _ => hi i
  rw [Finset.sum_sub_distrib,← Finset.sum_div, Finset.sum_add_distrib,sum_eq_one,sum_eq_one,
    ← Finset.sum_div] at he
  simpa only [fraction,triangular,show (1+1 : ℝ)/2 = 1 by norm_num] using he

end Rati.Learning.SampleConversion.BinarySource
