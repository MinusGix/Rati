/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp

/-!
# A shifted quadratic on the unit interval

For t(y) = T + A (y + m)², the minimum d on [-1,1] can occur inside,
outside the unconstrained minimizer's reach, or right at an endpoint.
Uniform estimates for the integrals of t^(-1/2) and t^(-3/2) capture the
transition without requiring a fixed location or aspect ratio.
-/

noncomputable section
namespace Rati.SLT.ShiftedQuadratic

open MeasureTheory Set intervalIntegral

/-- The part of the shift that cannot be absorbed on the unit interval. -/
def excess (m : ℝ) := max (|m| - 1) 0

/-- Closest feasible point to the unconstrained minimum. -/
def center (m : ℝ) := max (-1) (min 1 (-m))

theorem center_mem (m : ℝ) : |center m| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem abs_shift (m : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    |y + m| = excess m + |y - center m| := by
  obtain ⟨hl, hu⟩ := abs_le.mp hy
  rcases le_total m (-1) with hm | hm
  · rw [excess, center, abs_of_nonpos (by linarith : m ≤ 0),
      min_eq_left (by linarith : 1 ≤ -m), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1),
      max_eq_left (by linarith : 0 ≤ -m - 1), abs_of_nonpos (by linarith : y - 1 ≤ 0),
      abs_of_nonpos (by linarith : y + m ≤ 0)]
    ring
  rcases le_total m 1 with hm' | hm'
  · have h : |m| ≤ 1 := abs_le.mpr ⟨hm, hm'⟩
    rw [excess, center, min_eq_right (by linarith : -m ≤ 1),
      max_eq_right (by linarith : -1 ≤ -m), max_eq_right (by linarith : |m| - 1 ≤ 0),
      zero_add, sub_neg_eq_add]
  · rw [excess, center, abs_of_nonneg (by linarith : 0 ≤ m),
      min_eq_right (by linarith : -m ≤ 1), max_eq_left (by linarith : -m ≤ -1),
      max_eq_left (by linarith : 0 ≤ m - 1), abs_of_nonneg (by linarith : 0 ≤ y - -1),
      abs_of_nonneg (by linarith : 0 ≤ y + m)]
    ring

def minimum (T A m : ℝ) := T + A * excess m ^ 2

def quad (T A m y : ℝ) := T + A * (y + m) ^ 2

theorem minimum_ge {A : ℝ} (hA : 0 ≤ A) (T m : ℝ) : T ≤ minimum T A m :=
  le_add_of_nonneg_right (mul_nonneg hA (sq_nonneg _))

theorem quad_center (T A m : ℝ) : quad T A m (center m) = minimum T A m := by
  rw [quad, ← sq_abs, abs_shift m (center_mem _), sub_self, abs_zero, add_zero, minimum]

variable {a b T A : ℝ}

/-- Replace the square root of the varying quadratic by a piecewise
linear function. The constants do not depend on the shift. -/
theorem comparison (hT : 0 < T) (hA : 0 ≤ A) (m : ℝ) {y : ℝ} (hy : |y| ≤ 1) :
    let d := minimum T A m
    let f := Real.sqrt d + Real.sqrt (d + A) * |y - center m|
    Real.sqrt (quad T A m y) ≤ f ∧ f ≤ 4 * Real.sqrt (quad T A m y) := by
  let r := |y - center m|
  let e := excess m
  let d := minimum T A m
  let q := quad T A m y
  have hd : 0 < d := hT.trans_le (minimum_ge hA _ _)
  have he : 0 ≤ e := le_max_right _ _
  have hr : 0 ≤ r := abs_nonneg _
  have hr' : r ≤ 2 := (abs_sub y (center m)).trans
    ((add_le_add hy (center_mem m)).trans (by norm_num))
  have hq : q = T + A * (e + r) ^ 2 := by
    unfold q quad
    rw [← sq_abs, abs_shift m hy]
  have hde : d = T + A * e ^ 2 := rfl
  have h₁ : d ≤ q := by
    rw [hde, hq]
    exact add_le_add_right (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ he (le_add_of_nonneg_right hr) 2) hA) _
  have h₂ : A * r ^ 2 ≤ q := by
    rw [hq]
    exact le_add_of_nonneg_of_le hT.le (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ hr (le_add_of_nonneg_left he) 2) hA)
  have h₃ : A * e ≤ Real.sqrt d * Real.sqrt (d + A) := by
    rw [← Real.sqrt_mul hd.le, Real.le_sqrt (by positivity) (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left (show A * e ^ 2 ≤ d by linarith) hA,
      sq_nonneg d]
  have hq' : 0 < q := hd.trans_le h₁
  change Real.sqrt q ≤ Real.sqrt d + Real.sqrt (d + A) * r ∧
    Real.sqrt d + Real.sqrt (d + A) * r ≤ 4 * Real.sqrt q
  constructor
  · rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    rw [add_sq, mul_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity : 0 ≤ d + A)]
    nlinarith only [hde, hq, mul_le_mul_of_nonneg_right h₃ hr, mul_nonneg hd.le (sq_nonneg r)]
  · have h₄ : Real.sqrt (d + A) * r ≤ 3 * Real.sqrt q := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ d + A), mul_pow, Real.sq_sqrt hq'.le]
      nlinarith only [h₁, h₂, hq', mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hr' 2) hd.le]
    linarith only [h₄, Real.sqrt_le_sqrt h₁]

/-- Reciprocal powers of a piecewise linear function. -/
def profile (a b : ℝ) (k : ℕ) (s : ℝ) := ((a + b * |s|) ^ k)⁻¹

theorem profile_cont (ha : 0 < a) (hb : 0 < b) (k : ℕ) : Continuous (profile a b k) := by
  unfold profile
  exact (show Continuous (fun s : ℝ => (a + b * |s|) ^ k) by fun_prop).inv₀
    (fun s => by positivity)

theorem profile_shift (ha : 0 < a) (hb : 0 < b) (k : ℕ) {p : ℝ} (hp : |p| ≤ 1) :
    let I := ∫ y in (0 : ℝ)..1, profile a b k y
    let J := ∫ y in (-1 : ℝ)..1, profile a b k (y - p)
    I ≤ J ∧ J ≤ 4 * I := by
  let f := profile a b k
  have hc : Continuous f := profile_cont ha hb k
  have hn (x : ℝ) : 0 ≤ f x := by unfold f profile; positivity
  let G (x : ℝ) := ∫ y in (0 : ℝ)..x, f y
  have hg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ G x := integral_nonneg hx fun _ _ => hn _
  have hm {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) : G x ≤ G y :=
    integral_mono_interval le_rfl hx hy (Filter.Eventually.of_forall hn)
      (hc.intervalIntegrable _ _)
  have hd : G 2 ≤ 2 * G 1 := by
    have h := integral_mono_on (μ := volume) (by norm_num : (0 : ℝ) ≤ 1)
      ((hc.comp (continuous_const.mul continuous_id')).intervalIntegrable 0 1)
      (hc.intervalIntegrable _ _) (fun y _ => show f (2 * y) ≤ f y by
        apply inv_anti₀ (by positivity : 0 < (a + b * |y|) ^ k)
        apply pow_le_pow_left₀ (by positivity)
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        gcongr
        linarith [abs_nonneg y])
    change (∫ y in (0 : ℝ)..1, f (2 * y)) ≤ _ at h
    rw [integral_comp_mul_left f (by norm_num : (2 : ℝ) ≠ 0), mul_zero, mul_one,
      smul_eq_mul] at h
    exact (inv_mul_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mp h
  have he : (∫ y in (-1 : ℝ)..1, f (y - p)) = G (1 + p) + G (1 - p) := by
    rw [integral_comp_sub_right, ← integral_add_adjacent_intervals
      (hc.intervalIntegrable _ (0 : ℝ)) (hc.intervalIntegrable _ _)]
    have h : (∫ y in -1 - p..(0 : ℝ), f y) = G (1 + p) := by
      have ht := integral_comp_neg (a := 0) (b := 1 + p) f
      rw [neg_zero, show -(1 + p) = -1 - p by ring] at ht
      simpa only [G, f, profile, abs_neg] using ht.symm
    rw [h]
  dsimp only
  rw [he]
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  have hp₁ : 0 ≤ 1 + p := by linarith
  have hp₂ : 0 ≤ 1 - p := by linarith
  change G 1 ≤ _ ∧ _ ≤ 4 * G 1
  constructor
  · rcases le_total 0 p with h | h
    · exact le_add_of_le_of_nonneg (hm zero_le_one (by linarith)) (hg hp₂)
    · exact le_add_of_nonneg_of_le (hg hp₁) (hm zero_le_one (by linarith))
  · linarith only [hd, hm hp₁ (show 1 + p ≤ 2 by linarith), hm hp₂ (show 1 - p ≤ 2 by linarith)]

theorem profile_one (ha : 0 < a) (hb : 0 < b) :
    (∫ y in (0 : ℝ)..1, profile a b 1 y) = Real.log (1 + b / a) / b := by
  let F (x : ℝ) := Real.log (a + b * x) / b
  have he (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (profile a b 1 x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hp : 0 < a + b * x := by have := hx.1; positivity
    have hd : HasDerivAt (fun y : ℝ => a + b * y) b x := by
      simpa using ((hasDerivAt_id' x).const_mul b).const_add a
    rw [profile, abs_of_nonneg hx.1, pow_one]
    convert (hd.log hp.ne').div_const b using 1
    field_simp
  rw [integral_eq_sub_of_hasDerivAt he ((profile_cont ha hb 1).intervalIntegrable _ _)]
  unfold F
  rw [mul_one, mul_zero, add_zero, ← sub_div, ← Real.log_div (by positivity) ha.ne',
    add_div, div_self ha.ne']

theorem profile_three (ha : 0 < a) (hb : 0 < b) :
    (∫ y in (0 : ℝ)..1, profile a b 3 y) =
      ((a ^ 2)⁻¹ - ((a + b) ^ 2)⁻¹) / (2 * b) := by
  let F (x : ℝ) := -((a + b * x) ^ 2)⁻¹ / (2 * b)
  have he (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : HasDerivAt F (profile a b 3 x) x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hp : 0 < a + b * x := by have := hx.1; positivity
    have hd : HasDerivAt (fun y : ℝ => a + b * y) b x := by
      simpa using ((hasDerivAt_id' x).const_mul b).const_add a
    rw [profile, abs_of_nonneg hx.1]
    convert (((hd.pow 2).inv (pow_ne_zero 2 hp.ne')).neg.div_const (2 * b)) using 1
    norm_num
    field_simp
  rw [integral_eq_sub_of_hasDerivAt he ((profile_cont ha hb 3).intervalIntegrable _ _)]
  unfold F
  rw [mul_one, mul_zero, add_zero]
  ring

theorem profile_three_bounds (ha : 0 < a) (hab : a ≤ b) :
    (1 / 4) * (a ^ 2 * b)⁻¹ ≤ (∫ y in (0 : ℝ)..1, profile a b 3 y) ∧
    (∫ y in (0 : ℝ)..1, profile a b 3 y) ≤ (a ^ 2 * b)⁻¹ := by
  have hb := ha.trans_le hab
  rw [profile_three ha hb]
  have h : ((a + b) ^ 2)⁻¹ ≤ (1 / 2) * (a ^ 2)⁻¹ := by
    field_simp
    nlinarith
  constructor
  · rw [le_div_iff₀ (by positivity)]
    calc
      _ = (1 / 2) * (a ^ 2)⁻¹ := by field_simp; norm_num
      _ ≤ _ := by linarith
  · rw [div_le_iff₀ (by positivity)]
    calc
      _ ≤ (a ^ 2)⁻¹ := sub_le_self _ (by positivity)
      _ ≤ _ := by field_simp; linarith

/-- The exact logarithm can be replaced by a simpler expression in
the ratio of the two original scales. -/
theorem log_comparison (ha : 0 < a) (hab : a ≤ b) :
    Real.log (1 + (b / a) ^ 2) / 2 ≤ Real.log (1 + b / a) ∧
    Real.log (1 + b / a) ≤ Real.log (1 + (b / a) ^ 2) := by
  have hb := ha.trans_le hab
  have h : 1 ≤ b / a := (one_le_div ha).mpr hab
  constructor
  · rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm,
      ← Nat.cast_ofNat (n := 2) (R := ℝ), ← Real.log_pow]
    exact Real.log_le_log (by positivity) (by nlinarith)
  · exact Real.log_le_log (by positivity) (by nlinarith)

/-- Scales for the evidence and the unnormalized second moment. -/
def evidence (d A : ℝ) := Real.log (2 + A / d) / Real.sqrt (d + A)

def second (d A : ℝ) := (d * Real.sqrt (d + A))⁻¹

theorem evidence_pos {d : ℝ} (hd : 0 < d) (hA : 0 ≤ A) : 0 < evidence d A := by
  exact div_pos (Real.log_pos (by linarith only [div_nonneg hA hd.le] : 1 < 2 + A / d))
    (by positivity)

theorem second_pos {d : ℝ} (hd : 0 < d) (hA : 0 ≤ A) : 0 < second d A := by
  unfold second
  positivity

theorem evidence_profile {d : ℝ} (hd : 0 < d) (hA : 0 ≤ A) {p : ℝ} (hp : |p| ≤ 1) :
    let J := ∫ y in (-1 : ℝ)..1, profile (Real.sqrt d) (Real.sqrt (d + A)) 1 (y - p)
    (1 / 2) * evidence d A ≤ J ∧ J ≤ 4 * evidence d A := by
  have ha := Real.sqrt_pos.mpr hd
  have hab := Real.sqrt_le_sqrt (le_add_of_nonneg_right hA : d ≤ d + A)
  have hb := ha.trans_le hab
  have he := log_comparison ha hab
  rw [div_pow, Real.sq_sqrt hd.le, Real.sq_sqrt (by positivity : 0 ≤ d + A),
    show 1 + (d + A) / d = 2 + A / d by field_simp; ring] at he
  have h := profile_shift ha hb 1 hp
  dsimp only at h ⊢
  rw [profile_one ha hb] at h
  unfold evidence
  constructor
  · exact le_trans ((le_of_eq (by ring)).trans (div_le_div_of_nonneg_right he.1 hb.le)) h.1
  · exact h.2.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right he.2 hb.le)
      (by norm_num))

theorem second_profile {d : ℝ} (hd : 0 < d) (hA : 0 ≤ A) {p : ℝ} (hp : |p| ≤ 1) :
    let J := ∫ y in (-1 : ℝ)..1, profile (Real.sqrt d) (Real.sqrt (d + A)) 3 (y - p)
    (1 / 4) * second d A ≤ J ∧ J ≤ 4 * second d A := by
  have ha := Real.sqrt_pos.mpr hd
  have hab := Real.sqrt_le_sqrt (le_add_of_nonneg_right hA : d ≤ d + A)
  have h := profile_shift ha (ha.trans_le hab) 3 hp
  have ht := profile_three_bounds ha hab
  rw [Real.sq_sqrt hd.le] at ht
  exact ⟨ht.1.trans h.1, h.2.trans (mul_le_mul_of_nonneg_left ht.2 (by norm_num))⟩

end Rati.SLT.ShiftedQuadratic
