/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductScale
import RatiSLT.PosteriorContinuity

/-! # From a signal likelihood gap to a reward likelihood gap

A range of signals of fixed positive length is accessible to every
sufficiently large reward. Comparing the whole smaller interval to
this common range handles both signs and the zero reward.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
  {L K : ℕ → ℝ → ℝ} {n : ℕ}
variable {r p q : ℝ}
variable {l u v ε : ℝ}

theorem abs_slice_eq (F : ℝ → ℝ) (x : ℝ) : slice F |x| = slice F x := by
  rcases le_total x 0 with h | h
  · rw [abs_of_nonpos h, slice_even]
  rw [abs_of_nonneg h]

theorem slice_interval_mass (F : ℝ → ℝ) (x : ℝ) :
    |x| * slice F x = ∫ v in Icc (-|x|) |x|, F v := by
  rw [← slice_eq F (abs_nonneg x), abs_slice_eq]

theorem slice_nested (hc : Continuous F) (hp : ∀ x, 0 < F x) (hxy : |x| ≤ |y|) :
    |x| * slice F x ≤ |y| * slice F y := by
  rw [slice_interval_mass, slice_interval_mass]
  exact setIntegral_mono_set hc.integrableOn_Icc (Eventually.of_forall fun t => (hp t).le)
    (Eventually.of_forall (Icc_subset_Icc (neg_le_neg hxy) hxy))

theorem slice_from_interval (hc : Continuous F) (hp : ∀ x, 0 < F x)
    (hx : |x| ≤ a) (hy : |y| ≤ 1) (hl : l < r)
    (hs : Icc l r ⊆ Icc (-|y|) |y|) (he : 0 < ε)
    (hh : ∀ v, |v| ≤ a → ∀ w ∈ Icc l r, F v ≤ ε * (r - l) / 2 * F w) :
    slice F x ≤ ε * slice F y := by
  have hv : ∀ w ∈ Icc l r, slice F x ≤ ε * (r - l) * F w := by
    intro w hw
    have hd : Continuous (fun z => F (x * z)) := by fun_prop
    unfold slice
    refine (setIntegral_mono_on hd.integrableOn_Icc continuous_const.integrableOn_Icc
      measurableSet_Icc (g := fun _ => ε * (r - l) / 2 * F w) ?_).trans_eq ?_
    · intro z hz
      apply hh _ _ w hw
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hz)).trans hx
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, max_eq_left (by norm_num)]
    ring
  have hd : Continuous (fun v => ε * (r - l) * F v) := by fun_prop
  have hm := setIntegral_mono_on continuous_const.integrableOn_Icc hd.integrableOn_Icc
    (μ := volume) measurableSet_Icc hv
  rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc,
    max_eq_left (sub_nonneg.mpr hl.le), integral_const_mul] at hm
  have hi : (∫ v in Icc l r, F v) ≤ slice F y := by
    refine le_trans ?_ (mul_le_of_le_one_left (slice_positive hc hp y).le hy)
    rw [slice_interval_mass]
    exact setIntegral_mono_set hc.integrableOn_Icc (Eventually.of_forall fun t => (hp t).le)
      (Eventually.of_forall hs)
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hl)).mp
  refine hm.trans ((mul_le_mul_of_nonneg_left hi (mul_nonneg he.le
    (sub_nonneg.mpr hl.le))).trans_eq ?_)
  ring

/-- Uniform preference for larger feasible radii up to the signal. -/
structure RadialSelection (L : ℕ → ℝ → ℝ) (r : ℝ) : Prop where
  cont : ∀ n, Continuous (L n)
  pos : ∀ n x, 0 < L n x
  gap : ∀ a b, 0 ≤ a → a < b → b ≤ r → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ x y : ℝ, |x| ≤ a → b ≤ |y| → |y| ≤ 1 → slice (L n) x ≤ ε * slice (L n) y

end Rati.SLT.ProductModel
