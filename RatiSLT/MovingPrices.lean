/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical

/-!
# Strict decisions at moving prices

A two-sided order in probability settles all prices separated
from the statistical scale by a diverging factor.
-/

noncomputable section
namespace Rati.SLT.HasRateInProbability

open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {r s : ℕ → ℝ} (h : HasRateInProbability P Y r)

include h

theorem rare_outside {A : ℕ → Set Ω}
    (hA : ∀ c > (0 : ℝ), ∀ C > (0 : ℝ), ∀ᶠ n in atTop, ∀ ω ∈ A n,
      ¬ (c * r n ≤ Y n ω ∧ Y n ω ≤ C * r n)) :
    Tendsto (fun n => P.real (A n)) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ hδ => Eventually.of_forall fun _ =>
    hδ.trans_le measureReal_nonneg,fun ε hε => ?_⟩
  obtain ⟨c,hc,C,hC,he⟩ := h _ (half_pos hε)
  filter_upwards [he,hA c hc C hC] with n hn hr
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (half_pos hε).le] at hn
  exact ((measureReal_mono (fun w hw => hr w hw)).trans hn).trans_lt (half_lt_self hε)

theorem below_moving (hs : ∀ᶠ n in atTop, 0 < s n) (hr : r =o[atTop] s) :
    Tendsto (fun n => P.real {ω | s n ≤ Y n ω}) atTop (𝓝 0) := by
  refine h.rare_outside fun _ _ C hC => ?_
  filter_upwards [hs,hr.def (show (0 : ℝ) < C⁻¹/2 by positivity)] with n hn ht ω hw he
  change s n ≤ Y n ω at hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hn] at ht
  have hu := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht) hC.le
  rw [← mul_assoc,← mul_div_assoc, mul_inv_cancel₀ hC.ne'] at hu
  linarith only [hn,hw,he.2,hu]

theorem above_moving (hr : ∀ᶠ n in atTop, 0 < r n) (hs : s =o[atTop] r) :
    Tendsto (fun n => P.real {ω | Y n ω ≤ s n}) atTop (𝓝 0) := by
  refine h.rare_outside fun c hc _ _ => ?_
  filter_upwards [hr,hs.def (half_pos hc)] with n hn ht ω hw he
  change Y n ω ≤ s n at hw
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos hn] at ht
  linarith only [mul_pos hc hn,hw,he.1,(le_abs_self _).trans ht]

end Rati.SLT.HasRateInProbability
