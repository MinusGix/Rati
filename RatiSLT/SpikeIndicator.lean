/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeRemote

/-! # Approximating a density by a sublevel indicator -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {S : Set W}
  {K f : W → ℝ} {t l u v a b E c : ℝ}

/-- The effective prior keeps the unnormalized alternatives with
population discrepancy at most l log(t)/t. -/
def keep (K : W → ℝ) (l t : ℝ) : W → ℝ :=
  {w | K w ≤ cutoff l t}.indicator (fun _ => 1)

theorem keep_integrable (hν : ν S ≠ ⊤) (hK : Measurable K) (l t : ℝ) :
    IntegrableOn (keep K l t) S ν :=
  (integrableOn_const hν).indicator (measurableSet_le hK measurable_const)

theorem keep_volume (ν : Measure W) (S : Set W) (hK : Measurable K) (l t : ℝ) :
    (∫ w in S, keep K l t w ∂ν) = sublevelVol ν S K (cutoff l t) := by
  rw [keep, setIntegral_indicator (measurableSet_le hK measurable_const), setIntegral_const,
    smul_eq_mul, mul_one]
  rfl

theorem cutoff_mono (ht : 1 < t) (ha : a ≤ b) : cutoff a t ≤ cutoff b t :=
  div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ha (Real.log_pos ht).le)
    (zero_le_one.trans ht.le)

theorem error_bound (hS : MeasurableSet S) (hν : ν S ≠ ⊤) (hK : Measurable K)
    (hi : IntegrableOn f S ν) (hf : ∀ w ∈ S, f w ∈ Icc (0 : ℝ) 1)
    (ht : 1 < t) (ha : a ≤ l) (hb : l ≤ b)
    (he : ∀ w ∈ S, K w ≤ cutoff a t → 1 - f w ≤ E) :
    (∫ w in S, |f w - keep K l t w| ∂ν) ≤ sublevelVol ν S K (cutoff b t) -
      (1 - E) * sublevelVol ν S K (cutoff a t) +
      ∫ w in S \ {w | K w ≤ cutoff b t}, f w ∂ν := by
  let B := {w | K w ≤ cutoff b t}
  have hB : MeasurableSet B := measurableSet_le hK measurable_const
  have ha' := (keep_integrable hν hK a t).const_mul (1 - E)
  have hb' := keep_integrable hν hK b t
  have hi' := hi.indicator hB.compl
  have hp (w : W) (hw : w ∈ S) : |f w - keep K l t w| ≤
      keep K b t w - (1 - E) * keep K a t w + Bᶜ.indicator f w := by
    unfold keep B
    simp only [Set.indicator, mem_ofPred, mem_compl_iff]
    have h₁ := (hf w hw).1
    have h₂ := (hf w hw).2
    by_cases h : K w ≤ cutoff a t
    · have h' := h.trans (cutoff_mono ht ha)
      simp only [h, h', h'.trans (cutoff_mono ht hb), ite_true, not_true, ite_false,
        abs_of_nonpos (sub_nonpos.mpr h₂)]
      linarith only [he w hw h]
    by_cases h' : K w ≤ cutoff l t
    · simp only [h, h', h'.trans (cutoff_mono ht hb), ite_true, not_true, ite_false,
        abs_of_nonpos (sub_nonpos.mpr h₂)]
      linarith
    simp only [h, h', ite_false, mul_zero, sub_zero, abs_of_nonneg h₁]
    split_ifs <;> linarith
  refine (setIntegral_mono_on (hi.sub (keep_integrable hν hK l t)).abs
    ((hb'.sub ha').add hi') hS hp).trans_eq ?_
  have hc : Integrable (fun w => keep K b t w - (1 - E) * keep K a t w) (ν.restrict S) :=
    hb'.sub ha'
  simp only [Pi.add_apply, Pi.sub_apply]
  rw [integral_add hc hi', integral_sub hb' ha', integral_const_mul, keep_volume ν S hK,
    keep_volume ν S hK, setIntegral_indicator hB.compl]
  rfl

theorem volume_limit (hv : HasLLCOn ν S K u v c) (ha : 0 < a) :
    Tendsto (fun t => sublevelVol ν S K (cutoff a t) / laplaceScale u (v + u) t)
      atTop (𝓝 (c * a ^ u)) := by
  refine ((Tendsto.comp hv (cutoff_tendsto ha)).mul (cutoff_scale u v ha)).congr' ?_
  filter_upwards [(cutoff_tendsto ha).eventually (Ioo_mem_nhdsGT zero_lt_one)] with t ht
  exact div_mul_div_cancel₀ (llcScale_pos (lam := u) (theta := v) ht).ne'

end Rati.SLT.Spike
