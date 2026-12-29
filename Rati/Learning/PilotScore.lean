/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.UniformCoinScores

/-!
# Select an unbiased score from a pilot

The candidate family may be infinite. Pointwise bounds on its
scores let the empirical frequency table control the second
moments of the whole family at once.
-/

noncomputable section
namespace Rati.Learning.SampleConversion
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {A I Θ : Type*} [Fintype A] {k : ℕ} {δ c : ℝ}

theorem empirical_tv (P : ProbDist A ℝ) [NeZero k] :
    (P.iid k).expect (fun w => tvDist P (empirical w)) ≤
      1 / 2 * Fintype.card A * √(1 / k) := by
  classical
  have he (i : A) :
      (P.iid k).expect (fun w => |P i - empirical w i|) ≤ √(1 / k) := by
    let g (j : A) : ℝ := if j = i then 1 else 0
    have hm (Q : ProbDist A ℝ) : Q.expect g = Q i := by simp [expect, g]
    have hl (w : Fin k → A) : empirical w i = sampleAverage g w :=
      (hm (empirical w)).symm.trans (empirical_expect w g)
    have hh : magnitude g = 1 := by simp [magnitude, g, abs_ite]
    simpa only [hm, ← hl, hh, one_pow] using average_error P g (NeZero.pos k)
  unfold tvDist
  rw [expect_const_mul, expect_sum _ (fun i w => |P i - empirical w i|), mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 1/2)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => he i)

theorem select_low [Nonempty I] (P : ProbDist A ℝ) (f : I → A → ℝ) (hd : 0 < δ) :
    ∃ i, ∀ j, P.expect (fun x => f i x ^ 2) ≤ P.expect (fun x => f j x ^ 2) + δ := by
  let d (i) := P.expect (fun x => f i x ^ 2)
  have hn := range_nonempty d
  have heb : BddBelow (range d) := by
    refine ⟨0,?_⟩
    rintro _ ⟨i,rfl⟩
    exact Finset.sum_nonneg fun j _ => mul_nonneg (P.nonneg _) (sq_nonneg _)
  obtain ⟨_,⟨i,rfl⟩,hi⟩ := exists_lt_of_csInf_lt hn
    (lt_add_of_pos_right (sInf (range d)) hd)
  exact ⟨i,fun j => hi.le.trans (add_le_add_left (csInf_le heb (mem_range_self j)) _)⟩

theorem compare_estimated (P Q : ProbDist A ℝ) (f g : A → ℝ) (hf : ∀ i, |f i| ≤ c)
    (hg : ∀ i, |g i| ≤ c) (he : Q.expect (fun i => f i ^ 2) ≤
      Q.expect (fun i => g i ^ 2) + δ) :
    P.expect (fun i => f i ^ 2) ≤ P.expect (fun i => g i ^ 2) + δ +
      2 * c ^ 2 * tvDist P Q := by
  have hb (z : A → ℝ) (hz : ∀ i, |z i| ≤ c) :=
    abs_expect_sub_le_tvDist_of_bounds P Q (fun i => z i ^ 2)
      (fun i => sq_nonneg _) (b := c^2) fun i => by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hz i) _
  linarith only [he, (abs_le.mp (hb f hf)).2, (abs_le.mp (hb g hg)).1]

theorem select_pilot [Nonempty I] (f : I → A → ℝ) (hc : ∀ i j, |f i j| ≤ c) (hd : 0 < δ) :
    ∃ k : ℕ, ∃ G : (Fin k → A) → I, ∀ (P : ProbDist A ℝ) (j : I),
      (P.iid k).expect (fun w => P.expect (fun x => f (G w) x ^ 2)) ≤
        P.expect (fun x => f j x ^ 2) + δ := by
  have ht : Tendsto (fun k : ℕ => (k:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hu := ((ht.const_div_atTop 1).sqrt.const_mul
    (2 * c ^ 2 * (1 / 2 * Fintype.card A)))
  rw [sqrt_zero, mul_zero] at hu
  obtain ⟨k,hk,hk'⟩ := ((eventually_gt_atTop 0).and
    (hu.eventually_le_const (half_pos hd))).exists
  have : NeZero k := ⟨hk.ne'⟩
  choose G hG using fun w : Fin k → A => select_low (empirical w) f (half_pos hd)
  refine ⟨k,G,fun P j => ?_⟩
  have he := (P.iid k).expect_mono fun w =>
    compare_estimated P (empirical w) (f (G w)) (f j) (hc _) (hc j) (hG w j)
  rw [expect_add, expect_const, expect_const_mul] at he
  have hh := mul_le_mul_of_nonneg_left (empirical_tv P (k := k))
    (by positivity : 0 ≤ 2 * c ^ 2)
  linarith only [he,hh,hk']

variable {K : Channel Θ A ℝ} {U : Channel Θ Bool ℝ} {r v : ℝ}

theorem Comparison.choose_score [Nonempty Θ] (h : Comparison K U r)
    (ha : JointlyAffine K U) (hr : 0 ≤ r) (hv : 0 < v)
    (hu : ∀ x, v ≤ coinVar (U x true)) (hd : 0 < δ) :
    ∃ k : ℕ, ∃ g : (Fin k → A) → A → ℝ, (∀ w x, (K x).expect (g w) = U x true) ∧
      ∀ x, ((K x).iid k).expect (fun w => spread (K x) (g w)) ≤
        r * coinVar (U x true) + δ := by
  obtain ⟨B,hB⟩ := h.uniform ha hr hv hu (half_pos hd)
  choose f hm hs hb using hB
  obtain ⟨k,G,hG⟩ := select_pilot f hb (half_pos hd)
  refine ⟨k,fun w => f (G w),fun w x => hm _ _,fun x => ?_⟩
  simp only [spread, hm, expect_sub, expect_const]
  have hx := hs x
  rw [spread, hm] at hx
  linarith only [hx, hG (K x) x]

end Rati.Learning.SampleConversion
