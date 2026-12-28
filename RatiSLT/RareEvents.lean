/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical

/-!
# Typical cost and concentration of the mean on rare records

A statistic of order `r` in probability with a much larger mean has
most of its mean on sets of vanishing probability. The geometric mean
of the two scales gives an explicit threshold.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Filter
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ}

theorem HasRateInProbability.div_eventually (h : HasRateInProbability P Y r)
    (hs : ∀ᶠ n in atTop, 0 < s n) :
    HasRateInProbability P (fun n ω => Y n ω / s n) (fun n => r n / s n) := by
  intro ε hε
  obtain ⟨a, ha, b, hb, he⟩ := h ε hε
  refine ⟨a, ha, b, hb, ?_⟩
  filter_upwards [he, hs] with n hn hs'
  refine (measure_mono ?_).trans hn
  intro ω hbad hgood
  apply hbad
  rw [← mul_div_assoc, ← mul_div_assoc]
  exact ⟨div_le_div_of_nonneg_right hgood.1 hs'.le,
    div_le_div_of_nonneg_right hgood.2 hs'.le⟩

theorem HasRateInProbability.div (h : HasRateInProbability P Y r)
    (hs : ∀ n, 0 < s n) :
    HasRateInProbability P (fun n ω => Y n ω / s n) (fun n => r n / s n) :=
  h.div_eventually (Eventually.of_forall hs)

variable [IsProbabilityMeasure P]

/-- If the typical scale vanishes relative to the mean, the records
above their geometric mean are rare and carry asymptotically all the mean. -/
theorem HasRateInProbability.rare_events (h : HasRateInProbability P Y r)
    (hr : ∀ n, 0 < r n) (hs : ∀ n, 0 < s n)
    (hm : ∀ n, Measurable (Y n)) (hn : ∀ n ω, 0 ≤ Y n ω)
    (he : ∀ n, (∫ ω, Y n ω ∂P) = s n)
    (ht : Tendsto (fun n => r n / s n) atTop (𝓝 0)) :
    let E := fun n => {ω | Real.sqrt (r n * s n) ≤ Y n ω}
    Tendsto (fun n => P.real (E n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω in E n, Y n ω ∂P) / s n) atTop (𝓝 1) := by
  intro E
  let t (n : ℕ) := Real.sqrt (r n * s n)
  have hp n : 0 < t n := Real.sqrt_pos.mpr (mul_pos (hr n) (hs n))
  have hE n : MeasurableSet (E n) := measurableSet_le measurable_const (hm n)
  have h₁ : Tendsto (fun n => t n / s n) atTop (𝓝 0) := by
    have h' := ht.sqrt
    rw [Real.sqrt_zero] at h'
    refine h'.congr' (Eventually.of_forall fun n => ?_)
    change Real.sqrt (r n / s n) = t n / s n
    rw [Real.sqrt_div (hr n).le, show t n = _ from Real.sqrt_mul (hr n).le (s n)]
    have := hs n
    have hv := Real.sq_sqrt (hs n).le
    field_simp
    rw [hv]
  constructor
  · have h₂ : Tendsto (fun n => r n / t n) atTop (𝓝 0) := by
      refine h₁.congr' (Eventually.of_forall fun n => ?_)
      exact (div_eq_div_iff (hs n).ne' (hp n).ne').mpr
        (by rw [← sq]; exact Real.sq_sqrt (mul_pos (hr n) (hs n)).le)
    have hi := ((h.div hp).tendstoInMeasure_zero_iff
      (Eventually.of_forall fun n => (div_pos (hr n) (hp n)).le)).mpr h₂
    have hx := tendstoInMeasure_iff_measureReal_norm.mp hi 1 zero_lt_one
    refine hx.congr' (Eventually.of_forall fun n => ?_)
    apply congrArg P.real
    ext ω
    simp only [Set.mem_ofPred_eq, sub_zero, Real.norm_eq_abs,
      abs_of_nonneg (div_nonneg (hn n ω) (hp n).le), one_le_div (hp n)]
    rfl
  · have hu (n : ℕ) : Integrable (Y n) P := by
      by_contra hbad
      exact (hs n).ne' ((he n).symm.trans (integral_undef hbad))
    have hl (n) : (∫ ω in (E n)ᶜ, Y n ω ∂P) ≤ t n := by
      have hle := setIntegral_mono_on (hu n).integrableOn
        ((integrable_const (μ := P) (t n)).integrableOn) (hE n).compl
        (fun ω hω => le_of_not_ge (show ¬t n ≤ Y n ω from hω))
      rw [setIntegral_const, smul_eq_mul] at hle
      exact hle.trans (mul_le_of_le_one_left (hp n).le measureReal_le_one)
    have hc : Tendsto (fun n => (∫ ω in (E n)ᶜ, Y n ω ∂P) / s n) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h₁
        (fun n => div_nonneg (integral_nonneg (hn n)) (hs n).le)
        (fun n => div_le_div_of_nonneg_right (hl n) (hs n).le)
    have hd := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
    rw [sub_zero] at hd
    refine hd.congr' (Eventually.of_forall fun n => ?_)
    rw [sub_eq_iff_eq_add, ← add_div, integral_add_compl (hE n) (hu n), he n, div_self (hs n).ne']

end Rati.SLT
