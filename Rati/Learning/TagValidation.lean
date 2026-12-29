/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagSix
import Rati.Learning.TwoPointLoss

/-!
# Finite labeled calibration cannot uniformly detect perfect evidence

Take n independent readings from each row and tell the evaluator
which row generated each one. Supply all the listed decision
values and the fair law and strength exactly. The evaluator can
still face two instruments for which even the best randomized
choice has error arbitrarily close to a half.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

variable {Y : Type*} [Fintype Y] {I : Type*} {A : I → Type*}
  [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {g : ∀ i, Bool → A i → ℝ} {a w : ℝ} {K L : Channel Bool Y ℝ}

def data (K : Channel Bool Y ℝ) (n : ℕ) :=
  ((K false).prod (K true)).iid n

theorem product_bound (P Q R S : ProbDist Y ℝ) :
    tvDist (P.prod R) (Q.prod S) ≤ tvDist P Q + tvDist R S := by
  refine (tvDist_triangle _ (Q.prod R) _).trans (add_le_add ?_ ?_)
  · simp only [tvDist,Fintype.sum_prod_type,ProbDist.prod_apply,← sub_mul,abs_mul,
      abs_of_nonneg (R.nonneg _),← Finset.mul_sum,sum_eq_one,mul_one,le_refl]
  simp only [tvDist,Fintype.sum_prod_type,ProbDist.prod_apply,← mul_sub,abs_mul,
    abs_of_nonneg (Q.nonneg _),← Finset.mul_sum,← Finset.sum_mul,sum_eq_one,one_mul,le_refl]

theorem Separation.sample_bound (h : Separation g a w K L) (n : ℕ) :
    tvDist (data K n) (data L n) ≤ n * (1-a) := by
  refine (scaled_error _ _ _).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  refine (product_bound _ _ _ _).trans ?_
  linarith only [h.close false,h.close true]

abbrev Reading := Fin 3 × Bool

/-- The pair can depend on the labeled sample size, but is fixed
before choosing the test. The frequency of exact tags is prescribed. -/
theorem hard_pair [Finite I] (g : ∀ i, Bool → A i → ℝ) (n : ℕ)
    (ha : a ∈ Ico (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) {ε : ℝ} (he : 0 < ε) :
    ∃ K L : Channel Bool Reading ℝ, Separation g a w K L ∧ tvDist (data K n) (data L n) < ε := by
  have hp : 0 < (n : ℝ)+1 := by positivity
  have ht : max a (1-ε/(n+1)) < 1 :=
    max_lt ha.2 (sub_lt_self _ (div_pos he hp))
  obtain ⟨b,hb,hb'⟩ := exists_between ht
  have h₁ := (le_max_left _ _).trans_lt hb
  have h₂ := (le_max_right _ _).trans_lt hb
  obtain ⟨K,L,h⟩ := six g (show b ∈ Ico (0:ℝ) 1 from ⟨ha.1.trans h₁.le,hb'⟩) hw
  have le : (1-b)/2 ≤ (1-a)/2 := by linarith only [h₁]
  refine ⟨K,L,{ h with left := ?_,right := ?_,close := fun x => (h.close x).trans le },
    (h.sample_bound n).trans_lt ?_⟩
  · obtain ⟨D,hD⟩ := h.left
    exact ⟨D,fun x => (hD x).trans le⟩
  · obtain ⟨D,hD⟩ := h.right
    exact ⟨D,fun x => (hD x).trans le⟩
  have hx : (1-b)*(n+1) < ε :=
    (lt_div_iff₀ hp).mp (by linarith only [h₂])
  linarith only [hx,hb']

/-- Even a rule designed for this very pair cannot give a
uniform improvement on random guessing. The function f is
the probability of picking K given the calibration data. -/
theorem validation [Finite I] (g : ∀ i, Bool → A i → ℝ) (n : ℕ)
    (ha : a ∈ Ico (0 : ℝ) 1) (hw : w ∈ Ioo (0 : ℝ) 1) {c : ℝ} (hc : c < 1 / 2) :
    ∃ K L : Channel Bool Reading ℝ, Separation g a w K L ∧
      ∀ f : (Fin n → Reading × Reading) → ℝ, (∀ z, f z ∈ Icc (0:ℝ) 1) →
        c < ((1 - (data K n).expect f) + (data L n).expect f) / 2 := by
  obtain ⟨K,L,h,ht⟩ := hard_pair g n ha hw (show 0 < 1-2*c by linarith)
  refine ⟨K,L,h,fun f hf => ?_⟩
  have h₁ := (abs_le.mp (abs_expect_sub_le_tvDist (data K n) (data L n) f
    (fun i => (hf i).1) (fun i => (hf i).2))).2
  linarith only [h₁,ht]

/-- No uniformly smaller mean square error than 1/4 is possible,
even with access to the exact one-reading summaries. -/
theorem estimation [Finite I] (g : ∀ i, Bool → A i → ℝ) (n : ℕ)
    (ha : a ∈ Ico (0 : ℝ) 1) {c : ℝ} (hc : c < 1 / 4) :
    ∃ (w : ℝ) (_ : w ∈ Ioo (0 : ℝ) 1) (K L : Channel Bool Reading ℝ),
      Separation g a w K L ∧
      ∀ f : (Fin n → Reading × Reading) → ℝ,
        c < max ((data K n).expect fun z => (f z - certified K true)^2)
          ((data L n).expect fun z => (f z - certified L true)^2) := by
  have h₀ : max 0 ((4*c+2)/3) < 1 := max_lt zero_lt_one (by linarith)
  obtain ⟨w,hw,hw'⟩ := exists_between h₀
  obtain ⟨hw₀,hw₁⟩ := max_lt_iff.mp hw
  have h : w ∈ Ioo (0 : ℝ) 1 := ⟨hw₀,hw'⟩
  obtain ⟨K,L,hs,ht⟩ := hard_pair g n ha h (sub_pos.mpr hw')
  refine ⟨w,h,K,L,hs,fun f => lt_of_lt_of_le ?_ (two_point_square_loss _ _ _ _ f)⟩
  rw [hs.cert,hs.none,sub_zero]
  have hm : 0 ≤ (w+2)*(1-w)^2 := by positivity
  have hle := mul_le_mul_of_nonneg_left (show w ≤ 1-tvDist (data K n) (data L n) by
    linarith only [ht]) (sq_nonneg w)
  linarith only [hle,hw₁,hm]

theorem constant_error (K : Channel Bool Y ℝ) (n : ℕ) :
    (data K n).expect (fun _ => (1/2 - certified K true)^2) ≤ 1/4 := by
  have hu : certified K true ≤ 1 := by
    rw [certified,← (K true).sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact (K true).nonneg _
  rw [expect_const]
  nlinarith only [mul_nonneg (certified_nonneg K true) (sub_nonneg.mpr hu)]

end Rati.Learning.SampleConversion.BinarySource.Tags
