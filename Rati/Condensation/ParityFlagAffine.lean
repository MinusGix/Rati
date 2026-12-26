/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPrism

/-!
# Moving trial flags between two noise levels

Each flag bias is affine in noise. A product of two affine quantities
differs from endpoint interpolation by a single term proportional to
s(1-s). Paying at most one quarter of the positive cross term gives
an affine upper bound for each binary entropy cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

variable {s t a b x y z u v A B : ℝ}

/-- A common allowance for the product at both endpoints. -/
def bump (a b x y : ℝ) := max ((b - a) * (x - y)) 0 / 4

theorem Mix.prod (m : Mix s t) (a b x y : ℝ) :
    (s * a + t * b) * (s * x + t * y) =
      s * (a*x) + t * (b*y) + s*t*((b-a)*(x-y)) := by
  linear_combination (s*a*x+t*b*y)*m.sum

theorem Mix.upper (m : Mix s t) (a b x y : ℝ) :
    (s * a + t * b) * (s * x + t * y) ≤
      s * (a*x + bump a b x y) + t * (b*y + bump a b x y) := by
  have q : s*t ≤ 1/4 := by nlinarith only [sq_nonneg (s-t),congrArg (· ^ 2) m.sum]
  have h := mul_le_mul (le_max_left ((b-a)*(x-y)) 0) q
    (mul_nonneg m.fst m.snd) (le_max_right _ _)
  rw [m.prod]
  unfold bump
  linarith only [h,m.same (max ((b-a)*(x-y)) 0)]

theorem Mix.prod_le (m : Mix s t) (hab : b ≤ a) (hxy : y ≤ x) :
    (s*a + t*b) * (s*x + t*y) ≤ s * (a*x) + t * (b*y) := by
  rw [m.prod]
  exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos (mul_nonneg m.fst m.snd)
    (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hab) (sub_nonneg.mpr hxy)))

def line (v x : ℝ) := -(x * log v + (1 - x) * log (1 - v))

theorem line_upper (hx : x ∈ Ioo (0 : ℝ) 1) (hv : v ∈ Ioo (0 : ℝ) 1) :
    binEntropy x ≤ line v x := by
  have q := sub_pos.mpr hx.2
  have r := sub_pos.mpr hv.2
  have c := sub_le_mul_log_div hx.1.le hv.1.le (fun _ => hv.1.ne')
  have d := sub_le_mul_log_div q.le r.le (fun _ => r.ne')
  rw [log_div hx.1.ne' hv.1.ne'] at c
  rw [log_div q.ne' r.ne'] at d
  rw [line,binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog,negMulLog]
  linarith only [c,d]

theorem line_mono (hv : v ∈ Ioc (0 : ℝ) (1 / 2)) (h : x ≤ y) : line v x ≤ line v y := by
  unfold line
  linarith only [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr
    (log_le_log hv.1 (show v ≤ 1-v by linarith only [hv.2])))]

theorem Mix.line_eq (m : Mix s t) (v x y : ℝ) :
    line v (s*x + t*y) = s * line v x + t * line v y := by
  unfold line
  linear_combination log (1-v)*m.sum

/-- A majorant for the entropy of a product of affine factors.
Only the two endpoints need scalar estimates. -/
structure Major (a b x y A B : ℝ) : Prop where
  valid : ∃ v ∈ Ioc (0 : ℝ) (1 / 2),
    line v (a * x + bump a b x y) ≤ A ∧ line v (b * y + bump a b x y) ≤ B

theorem Major.bound (h : Major a b x y A B) (m : Mix s t)
    (hz : (s * a + t * b) * (s * x + t * y) ∈ Ioo (0 : ℝ) 1) :
    binEntropy ((s*a + t*b) * (s*x + t*y)) ≤ s*A + t*B := by
  obtain ⟨v,hv,l,r⟩ := h.valid
  have e := (line_upper hz ⟨hv.1,by linarith only [hv.2]⟩).trans
    (line_mono hv (m.upper a b x y))
  rw [m.line_eq] at e
  exact e.trans (m.mono l r)

theorem Mix.complement (m : Mix s t) (x y : ℝ) :
    s * (1-x) + t * (1-y) = 1 - (s*x + t*y) := by linarith only [m.sum]

theorem Mix.interior (m : Mix s t) (a : x ∈ Ioc (0 : ℝ) z) (b : y ∈ Ioc (0 : ℝ) z) :
    s*x + t*y ∈ Ioc (0 : ℝ) z :=
  ⟨by simpa using m.strict a.1 b.1,(m.mono a.2 b.2).trans_eq (m.same _)⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
