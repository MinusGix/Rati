/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CertificateEstimate

/-!
# The cost of a calibration sample shared by two instruments

One instrument always gives the same negative data. Another
can give these data by chance. Averaging the rule over the
second instrument's negative data gives a coin estimator.
The original loss must also pay for its variation on the
shared outcome.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Calibration
open Set Real Filter Topology ProbDist

variable {X Y : Type*} [Fintype X] [Fintype Y] (P : ProbDist X ℝ) (Q : ProbDist Y ℝ)
    (f : X → Y → ℝ) {r t : ℝ}

def mean (y : Y) := P.expect fun x => f x y

theorem atom_variance (x : X) (u : X → ℝ) (t : ℝ) :
    (P.expect u-t)^2 + P x*(u x-P.expect u)^2 ≤ P.expect (fun z => (u z-t)^2) := by
  have h : P x*(u x-P.expect u)^2 ≤ P.expect (fun z => (u z-P.expect u)^2) :=
    Finset.single_le_sum (f:=fun z => P z * (u z-P.expect u)^2)
      (fun z _ => mul_nonneg (P.nonneg z) (sq_nonneg _)) (Finset.mem_univ x)
  rw [centered_second,sub_self] at h
  rw [centered_second]
  linarith only [h]

theorem exposure (x : X) (t : ℝ) :
    Q.expect (fun y => (mean P f y - t) ^ 2) +
      P x * Q.expect (fun y => (f x y-mean P f y)^2) ≤
        P.expect (fun z => Q.expect (fun y => (f z y - t) ^ 2)) := by
  rw [← expect_const_mul,← expect_add,swap P Q (fun z y => (f z y - t) ^ 2)]
  exact Q.expect_mono fun y => atom_variance P x (fun z => f z y) t

theorem mean_error (g : Y → ℝ) (h : Q.expect (fun y => (g y - t) ^ 2) ≤ r) :
    |Q.expect g-t| ≤ √r := by
  have he := average_bound Q g (fun _ => t)
  rw [expect_const] at he
  exact abs_le_sqrt (he.trans h)

theorem shared (x : X) (ht : t ∈ Icc (0 : ℝ) 1)
    (h₀ : Q.expect (fun y => (f x y - 1) ^ 2) ≤ r)
    (h₁ : P.expect (fun z => Q.expect (fun y => (f z y - t) ^ 2)) ≤ r) :
    Q.expect (fun y => (mean P f y - t) ^ 2) + P x*(1-t)^2 ≤ r + 4*P x*√r := by
  have he := (exposure P Q f x t).trans h₁
  have hn : 0 ≤ Q.expect (fun y => (f x y-mean P f y)^2) :=
    (Q.expect_const 0).symm.le.trans (Q.expect_mono fun _ => sq_nonneg _)
  have hb := le_trans (le_add_of_nonneg_right (mul_nonneg (P.nonneg x) hn)) he
  have h₂ := (abs_le.mp (mean_error Q (f x) h₀)).1
  have h₃ := (abs_le.mp (mean_error Q (mean P f) hb)).2
  have h₄ : Q.expect (mean P f) - Q.expect (f x) + (1-t) ≤ 2*√r := by
    linarith only [h₂,h₃]
  have h₅ : (1-t)^2 ≤ Q.expect (fun y => (f x y-mean P f y)^2) + 4*√r := by
    linarith only [average_bound Q (f x) (mean P f),
      sq_nonneg ((Q.expect (f x)-Q.expect (mean P f))-(1-t)),
      mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr ht.2),
      mul_nonneg ht.1 (sqrt_nonneg r)]
  linarith only [he,mul_le_mul_of_nonneg_left h₅ (P.nonneg x)]

end Rati.Learning.SampleConversion.BinarySource.Calibration
