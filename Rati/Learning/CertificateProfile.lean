/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateThird

/-!
# The interaction of a missed label with ordinary sampling error

If the mass of certificates is t, the two contributions to
scaled risk have the form t(1-t) and s(1-t)². Below the first
plateau their sum has an interior maximum. The tangent to the
first term at that maximum gives the converse.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {s t : ℝ} {Y : Type*} [Fintype Y] {m n : ℕ} {d : ℝ}

def peak (s : ℝ) := 1 / (4*(1-s))

def center (s : ℝ) := (1-2*s)/(2*(1-s))

theorem center_mem (hs : s ∈ Ico (0 : ℝ) (1 / 2)) : center s ∈ Ioo (0 : ℝ) 1 := by
  have h : 0 < 2*(1-s) := by linarith only [hs.2]
  exact ⟨div_pos (by linarith only [hs.2]) h,(div_lt_one h).mpr (by linarith)⟩

theorem below (hs : s ∈ Ico (0 : ℝ) (1 / 2)) (t : ℝ) :
    t*(1-t) + s*(1-t)^2 ≤ peak s := by
  have h : 0 < 1-s := by linarith only [hs.2]
  rw [peak,le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (2*(1-s)*(1-t)-1)]

theorem above (hs : s ∈ Ico (0 : ℝ) (1 / 2)) (t : ℝ) :
    peak s ≤ (center s)^2 + (1-2*center s)*t + s*(1-t)^2 := by
  have h : 0 < 1-s := by linarith only [hs.2]
  have he : center s ^ 2 + (1-2*center s)*t + s*(1-t)^2 =
      peak s + s*(t-center s)^2 := by
    unfold peak center
    field_simp
    ring
  rw [he]
  exact le_add_of_nonneg_right (mul_nonneg hs.1 (sq_nonneg _))

theorem simple_line {z : ℝ} (ht : 0 ≤ t) (hz : z ∈ Icc t 1) (hn : 0 < n) :
    n*((z-t)^2 + (1/(n:ℝ))*z*(1-z)) ≤ t*(1-t) + n*(1-t)*(z-t) := by
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  rw [mul_add,← mul_assoc (n:ℝ) _ (1-z),← mul_assoc (n:ℝ) _ z,mul_one_div_cancel hp.ne']
  linarith only [mul_nonneg (sub_nonneg.mpr hz.1)
    (add_nonneg (mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hz.2)) ht)]

theorem raw_upper (K : Channel Bool Y ℝ) (h : Floor (K false) d)
    (hm : 0 < m) (hn : 0 < n) :
    let t := certified K true
    (n:ℝ) * sampleLoss K (empirical 1 (m:=m) (n:=n)) ≤ t*(1-t) + n*(1-d)^m*(1-t)^2 := by
  let t := certified K true
  let z := unseen (K true) (m:=m)
  let P := (K false).iid m
  have ht : t ≤ 1 := (cert_mem K).2
  rw [sampleLoss,← expect_const_mul]
  refine le_trans (b:=P.expect fun w => t*(1-t) + n*(1-t)*(z w-t)) ?_ ?_
  · rw [expect,expect]
    apply Finset.sum_le_sum
    intro w _
    by_cases h₀ : P w = 0
    · change P w * _ ≤ P w * _
      rw [h₀,zero_mul,zero_mul]
    apply mul_le_mul_of_nonneg_left _ (P.nonneg w)
    rw [conditional _ _ _ _ hn]
    have hw : weight 1 m = 1 := by simp [weight,hm.ne']
    rw [hw,one_mul,one_pow,mul_one]
    exact simple_line (certified_nonneg K true) (unseen_range K h₀) hn
  rw [expect_add,expect_const,expect_const_mul,expect_sub,expect_const]
  have hh : P.expect z - t ≤ (1-d)^m * (1-t) := sub_le_iff_le_add'.mpr (unseen_mean K h m)
  have hu := mul_le_mul_of_nonneg_left hh (mul_nonneg
    (Nat.cast_nonneg (α:=ℝ) n) (sub_nonneg.mpr ht))
  change t*(1-t) + n*(1-t)*(P.expect z-t) ≤ t*(1-t) + n*(1-d)^m*(1-t)^2
  linarith only [hu]

end Rati.Learning.SampleConversion.BinarySource.Calibration
