/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OddsMeans
import RatiSLT.PriorRecovery

/-! # Complete disagreement between the two averages

When the mean fractional change saturates, the fractional change of
means can still converge to any intermediate value. The mean effects
can even have limits one and zero. Recover the exact range of odds for
each such pair, without presupposing a growing scaled atom.
-/

noncomputable section
namespace Rati.Learning.ScaleCurve
open Filter Set
open scoped Topology

variable {ι : Type*} {L : Filter ι} {F : ι → ℝ → ℝ} {f : ℝ → ℝ} {q v : ι → ℝ} {c : ℝ}

theorem input_top (h : ScaleCurve L F f) (hv : ∀ᶠ i in L, 0 ≤ v i)
    (hq : Tendsto q L atTop) (hc : Tendsto (fun i => q i / f (v i)) L (𝓝 c)) :
    Tendsto v L atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let d := max b 0
  have hd : 0 ≤ d := le_max_right _ _
  have hp : 0 < max (c + 1) 1 := zero_lt_one.trans_le (le_max_right _ _)
  have hh : c < max (c + 1) 1 := (lt_add_one _).trans_le (le_max_left _ _)
  filter_upwards [hv, hq.eventually (eventually_ge_atTop (max (c + 1) 1 * f d)),
    hc.eventually (gt_mem_nhds hh)] with i hi hqi hci
  by_contra! hb
  have hu := h.strict.monotoneOn hi hd (hb.le.trans (le_max_left _ _))
  exact ((div_lt_iff₀ (h.pos hi)).mp hci).not_ge
    ((mul_le_mul_of_nonneg_left hu hp.le).trans hqi)

end Rati.Learning.ScaleCurve

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {B R S : ℕ → ℝ} {c ε : ℝ}

theorem saturation_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hc : 0 ≤ c) :
    let I := fun n => averageEffect P D Y n (R n) (S n)
    let J := fun n => arithmeticEffect P D Y n (R n) (S n)
    let Q := fun n => time (D n) * S n
    let U := atomSize D R
    (Tendsto I atTop (𝓝 1) ∧ Tendsto J atTop (𝓝 (3 * c / (4 + 3 * c)))) ↔
      (Tendsto Q atTop atTop ∧ Tendsto U atTop atTop ∧
        Tendsto (fun n => Q n / Real.log (U n)) atTop (𝓝 c)) := by
  intro I J Q U
  have hi := (relativeMean_calibration hx hd ht (R := fun n _ => R n)
    (fun _ => measurable_const) (h.nonneg.mono fun _ hn _ => hn) hs).2
  change Tendsto I atTop (𝓝 1) ↔ Tendsto Q atTop atTop at hi
  rw [hi, and_congr_right_iff]
  intro hq
  have hu (hg : Tendsto U atTop atTop) : Tendsto J atTop (𝓝 (3 * c / (4 + 3 * c))) ↔
      Tendsto (fun n => Q n / Real.log (U n)) atTop (𝓝 c) := by
    have hd' := h.dominant ht (Eventually.of_forall fun _ => le_add_of_nonneg_left zero_le_one) hg
    refine (moving_limit_iff hx hd ht hd' hs hc).trans (tendsto_congr' ?_)
    refine Eventually.of_forall fun n => ?_
    exact div_mul_eq_mul_div (time (D n)) (Real.log (U n)) (S n)
  refine ⟨fun hj => ?_, fun ⟨hg, hv⟩ => (hu hg).mpr hv⟩
  have hh := arithmetic_profile_iff hx hd ht h hs (c := 3 * c / 2) (by positivity)
  rw [show 3 * c / 2 / (2 + 3 * c / 2) = 3 * c / (4 + 3 * c) by field_simp; ring] at hh
  have hv : ∀ᶠ n in atTop, 0 ≤ U n :=
    h.nonneg.mono fun _ hn => mul_nonneg (root_pos _).le hn
  have hg := (selected_curve hx hd ht).input_top hv hq (hh.mp hj)
  exact ⟨hg, (hu hg).mp hj⟩

theorem maximal_disagreement (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : SubexponentialCap D R) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    (Tendsto (fun n => averageEffect P D Y n (R n) (S n)) atTop (𝓝 1) ∧
      Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 0)) ↔
    (Tendsto (fun n => time (D n) * S n) atTop atTop ∧
      Tendsto (atomSize D R) atTop atTop ∧
      Tendsto (fun n => time (D n) * S n / Real.log (atomSize D R n)) atTop (𝓝 0)) := by
  simpa only [mul_zero, zero_div] using saturation_iff hx hd ht h hs le_rfl

theorem SubexponentialCap.const (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    {r : ℝ} (hr : 0 ≤ r) : SubexponentialCap D (fun _ => r) :=
  ⟨Eventually.of_forall fun _ => hr, tendsto_const_nhds.div_atTop (time_top (n := id) ht)⟩

/-- At the other endpoint, a vanishing mean fractional change forces
the fractional change of means to vanish as well. -/
theorem vanishing_pair (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    (Tendsto (fun n => averageEffect P D Y n (R n) (S n)) atTop (𝓝 0) ∧
      Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop (𝓝 0)) ↔
    Tendsto (fun n => time (D n) * S n) atTop (𝓝 0) := by
  have hi := (relativeMean_calibration hx hd ht (R := fun n _ => R n)
    (fun _ => measurable_const) (hr.mono fun _ hn _ => hn) hs).1 0 le_rfl
  rw [gaussianEffect_zero] at hi
  refine ⟨fun h => hi.mp h.1, fun h => ⟨hi.mpr h, ?_⟩⟩
  have hv : Tendsto (fun n => ModelEffect.fraction (time (D n) * S n)
      (normalSelected (atomSize D R n))) atTop (𝓝 0) := by
    have ht' := h.div_const 2
    rw [zero_div] at ht'
    refine squeeze_zero' ?_ ?_ ht'
    · filter_upwards [hr, hs] with n hn hs'
      exact (ModelEffect.fraction_mem (mul_nonneg (time_pos _).le hs')
        ((selected_curve hx hd ht).pos (mul_nonneg (root_pos _).le hn))).1
    filter_upwards [hr, hs] with n hn hs'
    have hu : 0 ≤ atomSize D R n := mul_nonneg (root_pos _).le hn
    have hp : 0 ≤ time (D n) * S n := mul_nonneg (time_pos _).le hs'
    have hh := normalSelected_strict.monotoneOn self_mem_Ici hu hu
    rw [normalSelected_zero] at hh
    exact div_le_div_of_nonneg_left hp zero_lt_two (by linarith only [hh, hp])
  have hh : Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n) -
      ModelEffect.fraction (time (D n) * S n) (normalSelected (atomSize D R n)))
      atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [arithmetic_uniform hx hd ht zero_lt_one hε, hr, hs,
      h.eventually (gt_mem_nhds zero_lt_one)] with n h₁ h₂ h₃ h₄
    rw [Real.dist_eq, sub_zero]
    exact h₁ _ h₂ _ h₃ h₄.le
  simpa only [sub_add_cancel, add_zero] using hh.add hv

end Rati.SLT.DiscountProbe.Local
