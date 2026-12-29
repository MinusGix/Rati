/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateUnseen

/-!
# An exact risk even with two finite samples

If a label of minimum mass is missed with probability at
least 1/(2n), knowing the whole true-input law would give no
improvement in worst-case square error over n true samples.
The proof bounds conditional risk by a line in the unseen mass.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {w q t u : ℝ} {Y : Type*} [Fintype Y] {d : ℝ} {m n : ℕ}

theorem line_bound (hw : w ∈ Icc (0 : ℝ) 1) (hq : 0 ≤ q)
    (ht : t ∈ Icc (0 : ℝ) 1) (hu : u ∈ Icc (0 : ℝ) 1) (hs : u ≤ 2 * q)
    (he : w ^ 2 * q = (1 - w) ^ 2) :
    ∃ c : ℝ, 0 ≤ c ∧ ∀ z ∈ Icc t 1,
      (w*z-t)^2 + u*w^2*z*(1-z) ≤
        (1-w)^2 + c * (z-(t+q*(1-t))) := by
  let k := w^2*(1+(1-u)*t)-2*w*t
  let F (z : ℝ) := (w*z-t)^2 + u*w^2*z*(1-z)
  have hb : u*w^2 ≤ 2*(1-w)^2 := by
    linarith only [he,mul_le_mul_of_nonneg_right hs (sq_nonneg w)]
  have hl (z : ℝ) (h : z ∈ Icc t 1) : F z ≤ F t + k*(z-t) := by
    have hh := mul_nonneg (mul_nonneg (sq_nonneg w) (sub_nonneg.mpr hu.2))
      (mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr h.2))
    unfold F k
    linarith only [hh]
  have hh : F t = (1-w)^2*t^2 + u*w^2*t*(1-t) := by unfold F; ring
  have hp := mul_nonneg ht.1 (sub_nonneg.mpr ht.2)
  rcases le_total k 0 with hk|hk
  · refine ⟨0,le_rfl,fun z hz => (hl z hz).trans ?_⟩
    rw [hh]
    linarith only [mul_le_mul_of_nonneg_right hb hp,
      mul_nonpos_of_nonpos_of_nonneg hk (sub_nonneg.mpr hz.1),
      mul_nonneg (sq_nonneg (1-w)) (sq_nonneg (1-t))]
  have he' : F t + k*q*(1-t) = (1-w)^2 +
      (u*w^2-u*(1-w)^2-2*w*q)*(t*(1-t)) := by
    rw [hh]
    unfold k
    linarith only [congrArg (fun r : ℝ => r*((1+(1-u)*t)*(1-t))) he]
  have hu' : u*w^2-u*(1-w)^2-2*w*q ≤ 0 := by
    linarith only [hb,he,mul_nonneg hu.1 (sq_nonneg (1-w)),mul_le_mul_of_nonneg_right
      (show w^2 ≤ w by nlinarith only [hw.1,hw.2]) hq]
  refine ⟨k,hk,fun z hz => (hl z hz).trans ?_⟩
  linarith only [he',mul_nonpos_of_nonpos_of_nonneg hu' hp]

theorem plateau (K : Channel Bool Y ℝ) (h : Floor (K false) d) (hd : d ≤ 1)
    (hn : 0 < n) (hs : 1 / (n : ℝ) ≤ 2 * (1 - d) ^ m) :
    sampleLoss K (empirical d (m:=m) (n:=n)) ≤ risk d m := by
  have ht : certified K true ∈ Icc (0:ℝ) 1 := by
    refine ⟨certified_nonneg K true,?_⟩
    rw [certified,← (K true).sum_eq_one]
    refine Finset.sum_le_sum fun i _ => ?_
    split
    · exact le_rfl
    exact (K true).nonneg _
  have hu : 1/(n:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity,(div_le_one (by positivity)).mpr (by exact_mod_cast hn)⟩
  obtain ⟨c,hc,hb⟩ := line_bound (weight_mem d m) (pow_nonneg (sub_nonneg.mpr hd) m)
    ht hu hs (balanced hd m)
  let P := (K false).iid m
  let z := unseen (K true) (m:=m)
  let b := certified K true + (1-d)^m*(1-certified K true)
  refine le_trans (b:=P.expect (fun w => risk d m + c*(z w-b))) ?_ ?_
  · rw [sampleLoss,expect,expect]
    apply Finset.sum_le_sum
    intro w _
    by_cases h₀ : P w = 0
    · change P w * _ ≤ P w * _
      rw [h₀,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg w)
    rw [conditional _ _ _ _ hn]
    exact hb _ (unseen_range K h₀)
  rw [expect_add,expect_const,expect_const_mul,expect_sub,expect_const]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc
    (sub_nonpos.mpr (unseen_mean K h m)))

theorem plateau_sharp (Y : Type*) [Fintype Y] [Nontrivial Y] (hd : d ∈ Ioc (0 : ℝ) (1 / 2))
    (hn : 0 < n) (hs : 1 / (n : ℝ) ≤ 2 * (1 - d) ^ m) :
    IsLeast {r : ℝ | ∃ f : (Fin m → Y) → (Fin n → Y) → ℝ,
      ∀ K, Floor (K false) d → sampleLoss K f ≤ r} (risk d m) := by
  refine ⟨⟨empirical d,fun K h => plateau K h (by linarith only [hd.2]) hn hs⟩,?_⟩
  rintro r ⟨f,hf⟩
  obtain ⟨K,h,hk⟩ := sample_lower hd f
  exact hk.trans (hf K h)

end Rati.Learning.SampleConversion.BinarySource.Calibration
