/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ShiftedQuadratic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod

/-!
# A lower bound for evidence with two score directions

Even when a large direct score cancels the loading score on a slice,
it cannot do so on a second, separated slice. Fit both slices inside
the square on the side with at least one unit of room. This preserves
the logarithmic factor even when the quadratic minimum is at the edge.
-/

noncomputable section
namespace Rati.SLT.ShiftedQuadratic

open intervalIntegral MeasureTheory Set

private abbrev U := Icc (-1 : ℝ) 1

private theorem half_mass {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {r B : ℝ} (hr : 0 < r) (hr' : r ≤ 1) (hb : ∀ x ∈ Icc (r / 2) r, B ≤ f x) :
    r / 2 * B ≤ ∫ x in (-1 : ℝ)..1, f x := by
  have he := integral_mono_on (by linarith : r / 2 ≤ r)
    (intervalIntegrable_const (μ := volume)) (hc.intervalIntegrable _ _) hb
  rw [intervalIntegral.integral_const, smul_eq_mul, show r - r / 2 = r / 2 by ring] at he
  exact he.trans (integral_mono_interval (by linarith) (by linarith) hr'
    (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _))

private theorem slice_floor {s t u z : ℝ} (hz : 1 ≤ z) (ht : t ≤ z ^ 2)
    (_hu : 0 ≤ u) (hs : 2 * u * z ≤ |s|)
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    (hf : ∀ x, |x| ≤ 1 → Real.exp (s * x - t * x ^ 2 / 2) ≤ f x) :
    z⁻¹ / 2 * Real.exp (u - 1 / 2) ≤ ∫ x in (-1 : ℝ)..1, f x := by
  have hp := zero_lt_one.trans_le hz
  have hr := inv_pos.mpr hp
  have hl := inv_le_one_of_one_le₀ hz
  have h (x : ℝ) (hx : x ∈ Icc (z⁻¹ / 2) z⁻¹) :
      |x| ≤ 1 ∧ u - 1 / 2 ≤ |s| * x - t * x ^ 2 / 2 := by
    have hx₀ := (half_pos hr).trans_le hx.1
    have hs' : u ≤ |s| * x := by
      refine le_trans (le_of_eq ?_) (mul_le_mul hs hx.1 (by positivity) (abs_nonneg _))
      field_simp
    have ht' : t * x ^ 2 ≤ 1 := by
      refine (mul_le_mul ht (pow_le_pow_left₀ hx₀.le hx.2 2) (sq_nonneg _)
        (sq_nonneg _)).trans_eq ?_
      rw [← mul_pow, mul_inv_cancel₀ hp.ne', one_pow]
    exact ⟨(abs_of_pos hx₀).trans_le (hx.2.trans hl), by linarith⟩
  rcases le_total 0 s with h₀ | h₀
  · rw [abs_of_nonneg h₀] at h
    exact half_mass hc hn hr hl fun x hx =>
      (Real.exp_le_exp.mpr (h x hx).2).trans (hf x (h x hx).1)
  · have he := integral_comp_neg (a := -1) (b := 1) f
    rw [neg_neg] at he
    rw [← he]
    refine half_mass (hc.comp continuous_neg) (fun _ => hn _) hr hl fun x hx => ?_
    have hb := h x hx
    rw [abs_of_nonpos h₀] at hb
    refine (Real.exp_le_exp.mpr ?_).trans (hf (-x) (by rw [abs_neg]; exact hb.1))
    rw [neg_sq, ← neg_mul_eq_mul_neg]
    simpa only [neg_mul] using hb.2

private theorem affine_le {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x)
    {c d : ℝ} (hc' : c ≠ 0) (hd : |d| ≤ 1) (he : |c + d| ≤ 1) :
    (∫ x in (0 : ℝ)..1, f (c * x + d)) ≤ |c|⁻¹ * ∫ x in (-1 : ℝ)..1, f x := by
  rw [integral_comp_mul_add f hc' d, mul_zero, zero_add, mul_one, smul_eq_mul]
  obtain ⟨h₁, h₂⟩ := abs_le.mp hd
  obtain ⟨h₃, h₄⟩ := abs_le.mp he
  rcases lt_or_gt_of_ne hc' with h | h
  · rw [abs_of_neg h, integral_symm (c + d) d, mul_neg, ← neg_mul, ← inv_neg]
    exact mul_le_mul_of_nonneg_left (integral_mono_interval h₃ (by linarith) h₂
      (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _)) (inv_pos.mpr (neg_pos.mpr h)).le
  · rw [abs_of_pos h]
    exact mul_le_mul_of_nonneg_left (integral_mono_interval h₁ (by linarith) h₄
      (Filter.Eventually.of_forall hn) (hc.intervalIntegrable _ _)) (by positivity)

private theorem inward {p : ℝ} (hp : |p| ≤ 1) :
    ∃ σ : ℝ, |σ| = 1 ∧ ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |p + σ * r| ≤ 1 := by
  obtain ⟨hl, hu⟩ := abs_le.mp hp
  rcases le_total p 0 with h | h
  · exact ⟨1, abs_one, fun r hr hr' => abs_le.mpr ⟨by linarith, by linarith⟩⟩
  · exact ⟨-1, by norm_num, fun r hr hr' => abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem inward_le {p σ h j : ℝ}
    (hm : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |p + σ * r| ≤ 1)
    (hs : |σ| = 1) (hl : 0 < h) (hu : h ≤ 1) (hj : 2 ≤ j)
    {f : ℝ → ℝ} (hc : Continuous f) (hn : ∀ x, 0 ≤ f x) :
    (∫ x in (0 : ℝ)..1, f (p + σ * ((x + h) / j))) ≤
      j * ∫ x in (-1 : ℝ)..1, f x := by
  have hj' : 0 < j := by linarith
  have he : σ ≠ 0 := abs_pos.mp (by linarith)
  have hd := hm (h / j) (by positivity) ((div_le_one hj').mpr (by linarith))
  have ht : |σ / j + (p + σ * (h / j))| ≤ 1 := by
    rw [show σ / j + (p + σ * (h / j)) = p + σ * ((1 + h) / j) by ring]
    exact hm _ (by positivity) ((div_le_one hj').mpr (by linarith))
  have hi := affine_le hc hn (div_ne_zero he hj'.ne') hd ht
  rw [abs_div, hs, abs_of_pos hj', one_div, inv_inv] at hi
  refine le_trans (le_of_eq (integral_congr fun x _ => ?_)) hi
  congr 1
  ring

private theorem separated_scores {a b R S p m σ x : ℝ}
    (ha : 1 ≤ a) (hb : 0 < b) (hs : |σ| = 1) (hx : 0 ≤ x) :
    let s (y : ℝ) := R + (y + m) * S
    let u := |S| / (32 * b)
    let z := 2 * (a + b * x)
    let y (j : ℝ) := p + σ * ((x + a / b) / j)
    2 * u * z ≤ |s (y 2)| ∨ 2 * u * z ≤ |s (y 4)| := by
  intro s u z y
  have he : |s (y 2) - s (y 4)| = (x + a / b) / 4 * |S| := by
    rw [show s (y 2) - s (y 4) = σ * ((x + a / b) / 4) * S by unfold s y; ring,
      abs_mul, abs_mul, hs, one_mul, abs_of_nonneg (by have := zero_lt_one.trans_le ha; positivity)]
  have he' : 2 * (2 * u * z) = (x + a / b) / 4 * |S| := by
    unfold u z
    field_simp
    ring
  have h := abs_sub (s (y 2)) (s (y 4))
  by_contra! ht
  linarith only [he, he', h, ht.1, ht.2]

variable {T A m R S : ℝ} {F : ℝ × ℝ → ℝ}

private theorem two_slices (hT : 2 ≤ T) (hA : 0 ≤ A)
    (hc : Continuous F) (hn : ∀ w, 0 ≤ F w)
    (hf : ∀ x y, |x| ≤ 1 → |y| ≤ 1 →
      Real.exp ((R + (y + m) * S) * x - quad T A m y * x ^ 2 / 2) ≤ F (x, y))
    {σ : ℝ} (hs : |σ| = 1)
    (hm : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → |center m + σ * r| ≤ 1)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    let d := minimum T A m
    let a := Real.sqrt d
    let b := Real.sqrt (d + A)
    let y (j : ℝ) := center m + σ * ((x + a / b) / j)
    let G (y : ℝ) := ∫ t in (-1 : ℝ)..1, F (t, y)
    Real.exp (|S| / (32 * b) - 1 / 2) / 4 * profile a b 1 x ≤ G (y 2) + G (y 4) := by
  intro d a b y G
  let z := 2 * (a + b * x)
  let u := |S| / (32 * b)
  have hd : 2 ≤ d := hT.trans (minimum_ge hA T m)
  have ha : 1 ≤ a := Real.one_le_sqrt.mpr (by linarith)
  have hab : a ≤ b := Real.sqrt_le_sqrt (le_add_of_nonneg_right hA)
  have hb : 0 < b := (zero_lt_one.trans_le ha).trans_le hab
  have hu : 0 ≤ u := by unfold u; positivity
  have hx₀ := hx.1
  have hz : 1 ≤ z := by unfold z; linarith only [ha, mul_nonneg hb.le hx₀]
  have hg (t) : 0 ≤ G t := integral_nonneg (by norm_num) (fun _ _ => hn _)
  have step (j : ℝ) (hj : 2 ≤ j) (hs' : 2 * u * z ≤ |R + (y j + m) * S|) :
      Real.exp (u - 1 / 2) / 4 * profile a b 1 x ≤ G (y j) := by
    have hj' : 0 < j := by linarith
    have hr : 0 ≤ (x + a / b) / j := by have := zero_lt_one.trans_le ha; positivity
    have hr' : (x + a / b) / j ≤ 1 :=
      (div_le_one hj').mpr (by linarith only [hx.2, (div_le_one hb).mpr hab, hj])
    have hy : |y j| ≤ 1 := hm _ hr hr'
    have ht : quad T A m (y j) ≤ z ^ 2 := by
      have h := (comparison (by linarith : 0 < T) hA m hy).1
      change Real.sqrt _ ≤ a + b * |y j - center m| at h
      rw [show y j - center m = σ * ((x + a / b) / j) by unfold y; ring,
        abs_mul, hs, one_mul, abs_of_nonneg hr] at h
      apply (Real.sqrt_le_iff.mp (h.trans ?_)).2
      have h' := div_le_self (by have := zero_lt_one.trans_le ha; positivity : 0 ≤ x + a / b)
        (show 1 ≤ j by linarith)
      have ht := mul_le_mul_of_nonneg_left h' hb.le
      rw [mul_add, mul_div_cancel₀ _ hb.ne'] at ht
      unfold z
      linarith only [ht, mul_nonneg hb.le hx₀]
    have he : Real.exp (u - 1 / 2) / 4 * profile a b 1 x =
        z⁻¹ / 2 * Real.exp (u - 1 / 2) := by
      rw [profile, pow_one, abs_of_nonneg hx.1]
      unfold z
      rw [mul_inv]
      ring
    rw [he]
    exact slice_floor hz ht hu hs' (hc.comp (continuous_id'.prodMk continuous_const))
      (fun _ => hn _) (fun t ht' => hf t (y j) ht' hy)
  rcases separated_scores (p := center m) (R := R) (m := m) (S := S) ha hb hs hx.1 with h | h
  · exact le_add_of_le_of_nonneg (step 2 le_rfl h) (hg _)
  · exact le_add_of_nonneg_of_le (hg _) (step 4 (by norm_num) h)

/-- An exponential factor for the bias score survives integration even
when the direct score is adversarial. -/
theorem evidence_floor (hT : 2 ≤ T) (hA : 0 ≤ A)
    (hc : Continuous F) (hn : ∀ w, 0 ≤ F w)
    (hf : ∀ x y, |x| ≤ 1 → |y| ≤ 1 →
      Real.exp ((R + (y + m) * S) * x - quad T A m y * x ^ 2 / 2) ≤ F (x, y)) :
    let d := minimum T A m
    Real.exp (|S| / (32 * Real.sqrt (d + A)) - 1 / 2) * evidence d A ≤
      48 * ∫ w in U ×ˢ U, F w := by
  intro d
  let a := Real.sqrt d
  let b := Real.sqrt (d + A)
  let u := |S| / (32 * b)
  let G (y : ℝ) := ∫ t in (-1 : ℝ)..1, F (t, y)
  have hg : Continuous G := continuous_parametric_intervalIntegral_of_continuous'
    (f := fun y t => F (t, y)) (hc.comp continuous_swap) _ _
  have hgn (t) : 0 ≤ G t := integral_nonneg (by norm_num) (fun _ _ => hn _)
  have he : (∫ w in U ×ˢ U, F w) = ∫ y in (-1 : ℝ)..1, G y := by
    have hi : Integrable F ((volume.restrict U).prod (volume.restrict U)) := by
      rw [Measure.prod_restrict]
      exact hc.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, integral_prod_symm F hi]
    simp only [G, U, integral_of_le (by norm_num : (-1 : ℝ) ≤ 1), integral_Icc_eq_integral_Ioc]
  have hd : 0 < d := lt_of_lt_of_le (by linarith : 0 < T) (minimum_ge hA _ _)
  have ha : 0 < a := Real.sqrt_pos.mpr hd
  have hab : a ≤ b := Real.sqrt_le_sqrt (le_add_of_nonneg_right hA)
  have hb := ha.trans_le hab
  obtain ⟨σ, hs, hm⟩ := inward (center_mem m)
  let g (j x : ℝ) := G (center m + σ * ((x + a / b) / j))
  have hi (j) : IntervalIntegrable (g j) volume 0 1 :=
    (hg.comp (show Continuous (fun x => center m + σ * ((x + a / b) / j)) by
      fun_prop)).intervalIntegrable _ _
  have hx (j) (hj : 2 ≤ j) := inward_le hm hs (div_pos ha hb) ((div_le_one hb).mpr hab)
    hj hg hgn
  have hs' := integral_mono_on zero_le_one
    (((profile_cont ha hb 1).intervalIntegrable (μ := volume) 0 1).const_mul
      (Real.exp (u - 1 / 2) / 4)) ((hi 2).add (hi 4))
    (fun _ hx => two_slices hT hA hc hn hf hs hm hx)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add (hi 2) (hi 4),
    profile_one ha hb] at hs'
  have hsum := hs'.trans (add_le_add (hx 2 le_rfl) (hx 4 (by norm_num)))
  have hl := (log_comparison ha hab).1
  have heq : (b / a) ^ 2 = 1 + A / d := by
    unfold b a
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt hd.le, add_div, div_self hd.ne']
  rw [heq, show 1 + (1 + A / d) = 2 + A / d by ring] at hl
  have hlow : evidence d A / 2 ≤ Real.log (1 + b / a) / b := by
    unfold evidence
    rw [div_right_comm]
    exact div_le_div_of_nonneg_right hl hb.le
  rw [he]
  change Real.exp (u - 1 / 2) * evidence d A ≤ _
  linarith only [hsum, mul_le_mul_of_nonneg_left hlow (Real.exp_pos (u - 1 / 2)).le]

end Rati.SLT.ShiftedQuadratic
