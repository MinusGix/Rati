/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelativeLog

/-!
# Two-sided loss estimates from a local set of alternatives

A subset with evidence of the same order as the whole model can
witness a lower bound on a posterior loss. An exponential moment
of the detectable discrepancy controls the mean in the other direction.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast DiscountProbe MeasureTheory Filter Set

variable {W J : Type*} [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]
  {u : ℕ → ℝ} {v : W → ℕ → ℝ} {n : ℕ} {d : J → Fin n → ℝ}
  {t a b c C r s : ℝ} {H g : W → ℝ} {S : Set W}

theorem locality_restrict (u : ℕ → ℝ) (hv : Measurable v) (n : ℕ) (S : Set W) :
    locality (μ.restrict S) u v n ≤ locality μ u v n :=
  integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun w => (taper_pos _ _ _ w).le) (taper_integrable u hv n)

theorem report_lower_set (u : ℕ → ℝ) (hv : Measurable v) (hg : Integrable g μ)
    (hg₀ : ∀ᵐ w ∂μ, 0 ≤ g w) (hs : ∀ᵐ w ∂μ.restrict S, c ≤ g w) (x : Row n) :
    c * (evidenceAt (μ.restrict S) u v n x / evidenceAt μ u v n x) ≤ report μ v g n x := by
  simp only [evidenceAt,weight,Pi.one_apply,one_mul,report,posteriorMean,setIntegral_univ]
  rw [div_div_div_cancel_right₀ (truth_pos u x).ne', ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (integral_nonneg fun w => (model _ _ w).nonneg _)
  rw [← integral_const_mul]
  have hi := weighted_integrable hv hg n x
  refine (integral_mono_ae ((likelihood_integrable hv x).const_mul _)
    (hi.mono_measure Measure.restrict_le_self) ?_).trans
    (integral_mono_measure Measure.restrict_le_self
      (hg₀.mono fun w hw => mul_nonneg hw ((model _ _ w).nonneg _)) hi)
  exact hs.mono fun w hw => mul_le_mul_of_nonneg_right hw ((model _ _ w).nonneg _)

variable [Fintype J] [Nonempty J]

theorem Detection.report_mean (h : Detection μ u v d t H) (ha : 0 < a) (hr : 0 < r)
    (hl : a * r ≤ locality μ u v n) (hu : testMass μ H ≤ b * r) (hg : Integrable g μ)
    (hC : 0 ≤ C) (hg' : ∀ᵐ w ∂μ, |g w| ≤ C * detectMoment H w) :
    (truth u n).expect (report μ v g n) ≤ C * (Real.sqrt (2 * Fintype.card J) * b / a) := by
  have hp := (mul_pos ha hr).trans_le hl
  have hm := hp.trans_le (locality_le u h.path n)
  have he (x : Row n) : report μ v g n x ≤ C * |report μ v (detectMoment H) n x| := by
    have hh := report_compare (z := 0) (c := 0) (d := C) hm h.path hg h.integrable
      (by simpa only [sub_zero, zero_add] using hg') x
    rw [sub_zero,zero_add] at hh
    exact (le_abs_self _).trans (hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hC))
  refine ((truth u n).expect_mono he).trans ?_
  rw [ProbDist.expect_const_mul]
  apply mul_le_mul_of_nonneg_left _ hC
  rw [le_div_iff₀ ha, ← mul_le_mul_iff_left₀ hr, mul_assoc]
  have h₀ : 0 ≤ (truth u n).expect (fun x => |report μ v (detectMoment H) n x|) :=
    Finset.sum_nonneg fun x _ => mul_nonneg ((truth u n).nonneg x) (abs_nonneg _)
  refine (mul_le_mul_of_nonneg_left hl h₀).trans ?_
  refine h.mean_moment.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hu (by positivity)

private theorem log_loss_bound {x y z : ℝ} (hc : 0 < c) (hs : 0 < s)
    (hy : 0 < y) (hz : 0 < z) (hx : c * s * (y / z) ≤ x) :
    0 < x ∧ |Real.log x - Real.log s| ≤ |Real.log c| +
      |Real.log y - Real.log r| + |Real.log z - Real.log r| + s⁻¹ * x := by
  have hp := (mul_pos (mul_pos hc hs) (div_pos hy hz)).trans_le hx
  have ht := Real.log_le_log (mul_pos (mul_pos hc hs) (div_pos hy hz)) hx
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hc.ne' hs.ne',
    Real.log_div hy.ne' hz.ne'] at ht
  have hu := Real.log_le_sub_one_of_pos (mul_pos (inv_pos.mpr hs) hp)
  rw [Real.log_mul (by positivity) hp.ne',Real.log_inv] at hu
  refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
  · linarith only [ht, neg_le_abs (Real.log c), neg_le_abs (Real.log y - Real.log r),
      le_abs_self (Real.log z - Real.log r), mul_pos (inv_pos.mpr hs) hp]
  linarith only [hu, abs_nonneg (Real.log c), abs_nonneg (Real.log y - Real.log r),
    abs_nonneg (Real.log z - Real.log r)]

theorem Detection.log_loss (h : Detection μ u v d t H) (ha : 0 < a) (hr : 0 < r)
    (hl : a * r ≤ locality (μ.restrict S) u v n) (hu : testMass μ H ≤ b * r)
    (hc : 0 < c) (hs : 0 < s) (hg : Integrable g μ) (hg₀ : ∀ᵐ w ∂μ, 0 ≤ g w)
    (hS : ∀ᵐ w ∂μ.restrict S, c * s ≤ g w)
    (hC : (truth u n).expect (report μ v g n) ≤ C * s) :
    (∀ x, 0 < report μ v g n x) ∧
    (truth u n).expect (fun x => |Real.log (report μ v g n x) - Real.log s|) ≤
      |Real.log c| + 2 * (a⁻¹ + b * Real.sqrt 2 + Fintype.card J * Real.sqrt 2) + C := by
  obtain ⟨hp,he⟩ := h.log_bound ha hr (hl.trans (locality_restrict u h.path _ S)) hu
  obtain ⟨hp',he'⟩ := (h.restrict S).log_bound ha hr hl ((h.mass_restrict S).trans hu)
  have hw (x : Row n) := log_loss_bound (r := r) hc hs (hp' x) (hp x)
    (report_lower_set u h.path hg hg₀ hS x)
  refine ⟨fun x => (hw x).1, ((truth u n).expect_mono (fun x => (hw x).2)).trans ?_⟩
  simp only [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
  have h₁ : s⁻¹ * (truth u n).expect (report μ v g n) ≤ C := by
    rw [inv_mul_le_iff₀ hs,mul_comm]
    exact hC
  linarith only [he,he',h₁]

end Rati.SLT.BinaryEvidence
