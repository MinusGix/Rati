/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PrecisionTangent

/-!
# Stability of the three balance equations

In row order side, left, total the linearized equations have signs
§(-,+,0), (-,-,+), (+,+,+)§. The determinant is a sum of nonnegative
terms. One product already gives a lower bound independent of precision.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Refinement
open Set

structure Point (K : Type) where
  p : K
  q : K
  r : K
  deriving Repr

def Point.real (x : Point ℚ) : Point ℝ := ⟨x.p,x.q,x.r⟩

/-- The maximum coordinate discrepancy is at most `ε`. -/
def Close (x y : Point ℝ) (ε : ℝ) :=
  |x.p - y.p| ≤ ε ∧ |x.q - y.q| ≤ ε ∧ |x.r - y.r| ≤ ε

structure Rows (K : Type) where
  a : K
  b : K
  c : K
  d : K
  e : K
  f : K
  g : K
  h : K

namespace Rows

variable {K : Type}

def real (A : Rows ℚ) : Rows ℝ := ⟨A.a,A.b,A.c,A.d,A.e,A.f,A.g,A.h⟩

def act [CommRing K] (A : Rows K) (v : Point K) : Point K :=
  ⟨-A.a*v.p + A.b*v.q, -A.c*v.p - A.d*v.q + A.e*v.r, A.f*v.p + A.g*v.q + A.h*v.r⟩

def det [CommRing K] (A : Rows K) :=
  A.a*(A.d*A.h + A.e*A.g) + A.b*(A.c*A.h + A.e*A.f)

def solve [Field K] (A : Rows K) (u : Point K) : Point K :=
  ⟨(-(A.d*A.h + A.e*A.g)*u.p + -(A.b*A.h)*u.q + A.b*A.e*u.r) / A.det,
   ((A.c*A.h + A.e*A.f)*u.p + -(A.a*A.h)*u.q + A.a*A.e*u.r) / A.det,
   ((A.d*A.f - A.c*A.g)*u.p + (A.a*A.g + A.b*A.f)*u.q + (A.a*A.d + A.b*A.c)*u.r) / A.det⟩

theorem real_solve (A : Rows ℚ) (u : Point ℚ) :
    (A.solve u).real = A.real.solve u.real := by
  simp [solve, det, Point.real, real]

/-- Each coefficient is at most five. Only three need be bounded
away from zero. -/
def Good (A : Rows ℝ) :=
  A.a ∈ Icc (0 : ℝ) 5 ∧ A.b ∈ Icc (1 : ℝ) 5 ∧
  A.c ∈ Icc (0 : ℝ) 5 ∧ A.d ∈ Icc (0 : ℝ) 5 ∧ A.e ∈ Icc (1 : ℝ) 5 ∧
  A.f ∈ Icc (1 : ℝ) 5 ∧ A.g ∈ Icc (0 : ℝ) 5 ∧ A.h ∈ Icc (0 : ℝ) 5

variable {A : Rows ℝ}

theorem Good.one_le_det (h : A.Good) : 1 ≤ A.det := by
  obtain ⟨a,b,c,d,e,f,g,h⟩ := h
  have m := one_le_mul_of_one_le_of_one_le b.1 (one_le_mul_of_one_le_of_one_le e.1 f.1)
  rw [det, mul_add A.b]
  apply m.trans
  have h₁ := mul_nonneg (zero_le_one.trans b.1) (mul_nonneg c.1 h.1)
  have h₂ := mul_nonneg a.1 (add_nonneg (mul_nonneg d.1 h.1)
    (mul_nonneg (zero_le_one.trans e.1) g.1))
  linarith only [h₁,h₂]

theorem Good.solve_act (h : A.Good) (v : Point ℝ) : A.solve (A.act v) = v := by
  have ne : A.det ≠ 0 := (zero_lt_one.trans_le h.one_le_det).ne'
  cases v
  simp only [solve, act, Point.mk.injEq, div_eq_iff ne]
  unfold det
  exact ⟨by ring, by ring, by ring⟩

private theorem one_row {u v : Point ℝ} {δ x y z t : ℝ}
    (hx : |x| ≤ 50) (hy : |y| ≤ 50) (hz : |z| ≤ 50) (ht : 1 ≤ t)
    (h : Close u v δ) :
    |(x*u.p + y*u.q + z*u.r) / t - (x*v.p + y*v.q + z*v.r) / t| ≤ 150 * δ := by
  have hd := (abs_nonneg _).trans h.1
  rw [← sub_div, abs_div, abs_of_pos (zero_lt_one.trans_le ht),
    div_le_iff₀ (zero_lt_one.trans_le ht), add_sub_add_comm, add_sub_add_comm, ← mul_sub,
    ← mul_sub, ← mul_sub]
  refine le_trans ?_ (le_mul_of_one_le_right (by positivity) ht)
  apply (abs_add_le _ _).trans
  refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
  simp only [abs_mul]
  have bound {c d : ℝ} (hc : |c| ≤ 50) (hd : |d| ≤ δ) : |c| * |d| ≤ 50 * δ :=
    mul_le_mul hc hd (abs_nonneg _) (by norm_num)
  linarith only [bound hx h.1,bound hy h.2.1,bound hz h.2.2]

/-- A uniform residual bound for an inexact right hand side. -/
theorem Good.stable (h : A.Good) {u v : Point ℝ} {δ : ℝ}
    (fit : Close u (A.act v) δ) : Close (A.solve u) v (150 * δ) := by
  rw [← h.solve_act v]
  have box {x y : ℝ} (h : x ∈ Icc y 5) (hy : 0 ≤ y := by norm_num) : |x| ≤ 5 := by
    rw [abs_of_nonneg (hy.trans h.1)]
    exact h.2
  have mul {x y : ℝ} (hx : |x| ≤ 5) (hy : |y| ≤ 5) : |x*y| ≤ 25 := by
    rw [abs_mul]
    exact (mul_le_mul hx hy (abs_nonneg _) (by norm_num)).trans (by norm_num)
  have add {x y : ℝ} (hx : |x| ≤ 25) (hy : |y| ≤ 25) : |x+y| ≤ 50 :=
    (abs_add_le _ _).trans ((add_le_add hx hy).trans (by norm_num))
  have sub {x y : ℝ} (hx : |x| ≤ 25) (hy : |y| ≤ 25) : |x-y| ≤ 50 := by
    rw [sub_eq_add_neg]
    exact add hx (by rwa [abs_neg])
  have lower := h.one_le_det
  have neg {x : ℝ} (hx : |x| ≤ 25) : |-x| ≤ 50 := by
    rw [abs_neg]
    exact hx.trans (by norm_num)
  have single {x : ℝ} (hx : |x| ≤ 25) : |x| ≤ 50 := hx.trans (by norm_num)
  obtain ⟨ha,hb,hc,hd,he,hf,hg,hh⟩ := h
  have a := box ha
  have b := box hb
  have c := box hc
  have d := box hd
  have e := box he
  have f := box hf
  have g := box hg
  have j := box hh
  exact ⟨one_row (by rw [abs_neg]; exact add (mul d j) (mul e g)) (neg (mul b j))
      (single (mul b e)) lower fit,
    one_row (add (mul c j) (mul e f)) (neg (mul a j)) (single (mul a e)) lower fit,
    one_row (sub (mul d f) (mul c g)) (add (mul a g) (mul b f))
      (add (mul a d) (mul b c)) lower fit⟩

end Rows

end Rati.Condensation.NoisyParity.Masks.Priority.Refinement
