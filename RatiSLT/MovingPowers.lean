/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingCutoff

/-! # Conditioning on the alternatives after averaging over the data

Measure discrepancy in units of log U / T. The conditional law converges
to Beta(l,1), and every nonnegative order with a finite prior moment
has the corresponding limiting moment.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem probability (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) :
    Tendsto (fun n => R n * (∫ ω, movingCost μ μ S (R n) (F n ω) ∂P) /
      laplaceScale l m (J n)) atTop (𝓝 c) := by
  have he := hm.hasLLCExponentsOn hc
  have hg : weightedPrior μ (fun _ => (1 : ℝ)) = μ := by simp [weightedPrior]
  have hv : HasLLCOn (weightedPrior μ (fun _ => (1 : ℝ))) S K (l + 0) m c := by
    rwa [hg, add_zero]
  simpa only [hg, add_zero] using hw.leading h htest he hl hS hμ hK h₀
    measurable_const (hg.symm ▸ hμ) zero_le_one (fun _ _ => by simp) le_rfl hv

theorem conditional (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    Tendsto (fun n => (∫ ω, movingCost μ (μ.restrict {w | K w ≤ x / J n})
      S (R n) (F n ω) ∂P) / (∫ ω, movingCost μ μ S (R n) (F n ω) ∂P))
      atTop (𝓝 (x ^ l)) := by
  have he := hm.hasLLCExponentsOn hc
  have hg : weightedPrior μ (fun _ => (1 : ℝ)) = μ := by simp [weightedPrior]
  have hv : HasLLCOn (weightedPrior μ (fun _ => (1 : ℝ))) S K (l + 0) m c := by
    rwa [hg, add_zero]
  simpa only [hg, add_zero] using hw.shape h htest he hl hS hμ hK h₀
    measurable_const (hg.symm ▸ hμ) zero_le_one (fun _ _ => by simp) le_rfl hv hc hx

theorem power (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hr : 0 ≤ r)
    (hν : weightedPrior μ (fun w => K w ^ r) S ≠ ⊤) :
    Tendsto (fun n => R n * (∫ ω, movingCost μ (weightedPrior μ (fun w => K w ^ r))
      S (R n) (F n ω) ∂P) / laplaceScale (l + r) m (J n)) atTop (𝓝 (c * (l / (l + r)))) :=
  hw.leading h htest (hm.hasLLCExponentsOn hc) hl hS hμ hK h₀ (hK.pow_const _) hν
    zero_le_one (fun w hw => ⟨Real.rpow_nonneg (h₀ w hw) r, (one_mul _).ge⟩) hr
    (weightedPrior_constant hm hl hS hμ hK h₀ hr)

theorem normalized_power (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCOn μ S K l m c) (hc : 0 < c) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hr : 0 ≤ r)
    (hν : weightedPrior μ (fun w => K w ^ r) S ≠ ⊤) :
    Tendsto (fun n => J n ^ r * (∫ ω, movingCost μ (weightedPrior μ (fun w => K w ^ r))
      S (R n) (F n ω) ∂P) / (∫ ω, movingCost μ μ S (R n) (F n ω) ∂P))
      atTop (𝓝 (l / (l + r))) := by
  have hn := hw.power h htest hm hc hl hS hμ hK h₀ hr hν
  have hd := hw.probability h htest hm hc hl hS hμ hK h₀
  have ht := hn.div hd hc.ne'
  rw [mul_div_cancel_left₀ _ hc.ne'] at ht
  refine ht.congr' ?_
  filter_upwards [hw.basic] with n htn
  have hj := zero_lt_one.trans htn.2.1
  have hv := laplaceScale_pos (lam := l) (theta := m) htn.2.1
  have hR := htn.2.2.2
  rw [Pi.div_apply, window_factor hj, Real.rpow_neg hj.le,
    div_mul_eq_div_div, div_div_div_cancel_right₀ hv.ne', div_inv_eq_mul,
    mul_right_comm, mul_assoc, mul_div_mul_left _ _ hR.ne']

end Window
end Rati.SLT.Spike
