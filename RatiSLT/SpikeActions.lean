/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeRates

/-! # Paying for safety on high posterior-cost records

These comparisons average posterior assessments under a fixed data
law. They are distinct from the actual loss at the true parameter.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Y : ℕ → Ω → ℝ} {T : ℕ → ℝ} {a b d : ℝ}

theorem cap_bound {Z : Ω → ℝ} {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (hm : Measurable Z) (hn : ∀ ω, 0 ≤ Z ω) :
    (∫ ω, min (Z ω) s ∂P) ≤ P.real {ω | r ≤ Z ω} * s + r := by
  let A := {ω | r ≤ Z ω}
  have hA : MeasurableSet A := measurableSet_le measurable_const hm
  have hi : Integrable (fun ω => min (Z ω) s) P := by
    refine (integrable_const s).mono' (hm.min measurable_const).aestronglyMeasurable ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hn ω) hs)]
    exact min_le_right _ _
  rw [← integral_add_compl hA hi]
  apply add_le_add
  · have hu := setIntegral_mono_on hi.integrableOn (integrable_const s).integrableOn hA
      (fun ω _ => min_le_right _ _)
    rwa [setIntegral_const, smul_eq_mul] at hu
  · have hu := setIntegral_mono_on hi.integrableOn (integrable_const r).integrableOn hA.compl
      (fun ω hω => (min_le_left _ _).trans (le_of_not_ge (show ¬r ≤ Z ω from hω)))
    rw [setIntegral_const, smul_eq_mul] at hu
    exact hu.trans (mul_le_of_le_one_left hr measureReal_le_one)

namespace Rates

/-- There are prices at which paying for safety unconditionally has
lower mean posterior cost than always deploying. Selecting the cheaper
action after the record costs a vanishing fraction of either fixed choice. -/
theorem select (h : Rates P Y T a b) (ht : Tendsto T atTop atTop) (hd : 0 < d) (hd' : d < a)
    (hm : ∀ᶠ n in atTop, Measurable (Y n)) (hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Y n ω) :
    let s := fun n => laplaceScale a (b + d) (T n)
    (∀ᶠ n in atTop, s n < ∫ ω, Y n ω ∂P) ∧
      Tendsto (fun n => (∫ ω, min (Y n ω) (s n) ∂P) / s n) atTop (𝓝 0) := by
  intro s
  constructor
  · filter_upwards [h.mean_pos, (h.prices ht hd hd').2.eventually
      (gt_mem_nhds zero_lt_one)] with n hp hr
    exact (div_lt_one hp).mp hr
  let r := fun n => laplaceScale a (b + d / 2) (T n)
  have he : Tendsto (fun n => r n / s n) atTop (𝓝 0) := by
    have hl := (scale_div_zero_iff a (b + d / 2) (half_pos hd) h.scale).mpr ht
    rw [show b + d / 2 + d / 2 = b + d by ring] at hl
    exact hl
  have hu := (h.prices ht (half_pos hd) ((half_lt_self hd).trans hd')).1.add he
  rw [add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h.scale, hn] with n ht hn
    have hp : 0 < s n := laplaceScale_pos ht
    exact div_nonneg (integral_nonneg fun ω => le_min (hn ω) hp.le) hp.le
  · filter_upwards [h.scale, hm, hn] with n ht hm hn
    have hp : 0 < s n := laplaceScale_pos ht
    have hp' : 0 < r n := laplaceScale_pos ht
    refine (div_le_div_of_nonneg_right (cap_bound hp'.le hp.le hm hn) hp.le).trans_eq ?_
    rw [add_div, mul_div_cancel_right₀ _ hp.ne']

/-- The safety decision is rare, yet its records carry asymptotically
the entire mean cost of the deployment action. -/
theorem rare (h : Rates P Y T a b) (ht : Tendsto T atTop atTop) (hd : 0 < d) (hd' : d < a)
    (hm : ∀ᶠ n in atTop, Measurable (Y n)) (hn : ∀ᶠ n in atTop, ∀ ω, 0 ≤ Y n ω) :
    let A := fun n => {ω | laplaceScale a (b + d) (T n) ≤ Y n ω}
    Tendsto (fun n => P.real (A n)) atTop (𝓝 0) ∧
      Tendsto (fun n => (∫ ω in A n, Y n ω ∂P) / ∫ ω, Y n ω ∂P) atTop (𝓝 1) := by
  intro A
  obtain ⟨hp, hs⟩ := h.prices ht hd hd'
  have hA : ∀ᶠ n in atTop, MeasurableSet (A n) ∧ Integrable (Y n) P := by
    filter_upwards [hm, h.mean_pos] with n hm hp
    exact ⟨measurableSet_le measurable_const hm, of_not_not fun hi =>
      hp.ne' (integral_undef hi)⟩
  refine ⟨hp, ?_⟩
  have he : Tendsto (fun n => (∫ ω in (A n)ᶜ, Y n ω ∂P) / ∫ ω, Y n ω ∂P) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs ?_ ?_
    · filter_upwards [hn, h.mean_pos] with n hn hp
      exact div_nonneg (integral_nonneg hn) hp.le
    · filter_upwards [h.scale, hA, h.mean_pos] with n ht hA hp
      let s := laplaceScale a (b + d) (T n)
      have hu := setIntegral_mono_on hA.2.integrableOn (integrable_const s).integrableOn
        hA.1.compl (fun ω hω => le_of_not_ge (show ¬s ≤ Y n ω from hω))
      rw [setIntegral_const, smul_eq_mul] at hu
      exact div_le_div_of_nonneg_right (hu.trans
        (mul_le_of_le_one_left (laplaceScale_pos ht).le measureReal_le_one)) hp.le
  have hc := (tendsto_const_nhds (x := (1 : ℝ))).sub he
  rw [sub_zero] at hc
  refine hc.congr' ?_
  filter_upwards [hA, h.mean_pos] with n hA hp
  rw [sub_eq_iff_eq_add, ← add_div, integral_add_compl hA.1 hA.2, div_self hp.ne']

end Rates
end Rati.SLT.Spike
