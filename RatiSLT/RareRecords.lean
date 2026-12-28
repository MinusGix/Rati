/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecordCurves
import RatiSLT.NormalThreshold

/-! # Vanishing sets of records carrying asymptotically all of the mean

A threshold on the squared standardized score captures almost all of
every fixed nonnegative direct moment at vanishing sampling probability
exactly when it diverges more slowly than log U.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S : ℕ → ℝ} {p c x : ℝ}
open SingularLearningTheory

variable {B : ℕ → ℝ}

def scoreTail (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool) (n : ℕ) (b : ℝ) :=
  {ω | b < statistic D Y n ω ^ 2}

omit [IsProbabilityMeasure P] in
theorem scoreTail_measurable {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n)) (b : ℝ) :
    MeasurableSet (scoreTail D Y n b) :=
  measurableSet_lt measurable_const
    ((measurable_of_finite fun a => tilt (D n) a ^ 2).comp hx.joint_law.measurable)

theorem scoreTail_rare (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => P.real (scoreTail D Y n (B n))) atTop (𝓝 0) ↔ Tendsto B atTop atTop := by
  have h : NormalBand.IncreasingReport (fun z => z ^ 2) :=
    ⟨by fun_prop, fun {_ _} => sq_lt_sq, tendsto_pow_atTop (by decide : 2 ≠ 0)⟩
  have hw := (clt hx hd ht).continuous_comp (continuous_id.pow 2)
  have hu := h.curve hw
  have he (n) : P.real {ω | statistic D Y n ω ^ 2 ≤ B n} =
      1 - P.real (scoreTail D Y n (B n)) := by
    rw [← probReal_univ (μ := P), ← measureReal_compl (scoreTail_measurable (hx n) (B n))]
    congr 1
    ext ω
    simp [scoreTail]
  constructor
  · intro hv
    have hl := hv.const_sub 1
    rw [sub_zero] at hl
    have hh : Tendsto (fun n => B n + 1) atTop atTop := by
      refine hu.one_iff.mp (tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
        (fun n => ?_) (fun _ => measureReal_le_one))
      rw [← he]
      refine measureReal_mono fun ω hw => ?_
      exact lt_of_le_of_lt (show statistic D Y n ω ^ 2 ≤ B n from hw) (lt_add_one _)
    simpa only [add_assoc, add_neg_cancel, add_zero] using (tendsto_atTop_add_const_right _ (-1) hh)
  intro hv
  have hh := hu.one_iff.mpr hv
  have hl : Tendsto (fun n => 1 - P.real (scoreTail D Y n (B n))) atTop (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hh tendsto_const_nhds (fun n => ?_)
      (fun _ => sub_le_self _ measureReal_nonneg)
    rw [← he]
    refine measureReal_mono fun ω hw => ?_
    exact le_of_lt (show statistic D Y n ω ^ 2 < B n from hw)
  simpa only [sub_self, sub_sub_cancel] using hl.const_sub 1

theorem scoreTail_full (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) :
    Tendsto (fun n => massShare P (momentReport D Y R p n) (scoreTail D Y n (B n)))
        atTop (𝓝 1) ↔
      Tendsto (fun n => B n / Real.log (atomSize D R n)) atTop (𝓝 0) := by
  let z := fun n => B n / (2 * Real.log (atomSize D R n))
  have hg := h.grows.eventually (eventually_gt_atTop 1)
  have hz : ∀ᶠ n in atTop, 0 ≤ z n := (hb.and hg).mono fun _ hn =>
    div_nonneg hn.1 (mul_nonneg zero_le_two (Real.log_pos hn.2).le)
  have hu := (score_distribution hx hd ht h hp).zero_iff hz
  have he : (fun n => massShare P (momentReport D Y R p n) (eventScore D Y R n (z n)))
      =ᶠ[atTop] fun n => 1 - massShare P (momentReport D Y R p n) (scoreTail D Y n (B n)) := by
    filter_upwards [hg, momentReport_valid hx hd ht h hp] with n hn hi
    rw [← massShare_compl hi.1 hi.2.2 (scoreTail_measurable (hx n) (B n))]
    have hl := Real.log_pos hn
    congr 1
    ext ω
    simp only [eventScore, scorePosition, z, scoreTail, mem_compl_iff, mem_ofPred_eq,
      not_lt, div_le_div_iff_of_pos_right (show 0 < 2 * Real.log (atomSize D R n) by positivity)]
  rw [tendsto_congr' he] at hu
  constructor
  · intro ht'
    have hh := (hu.mp (by simpa only [sub_self] using ht'.const_sub 1)).mul_const 2
    rw [zero_mul] at hh
    exact hh.congr fun n => by unfold z; ring
  intro hh
  have hz' : Tendsto z atTop (𝓝 0) := by
    have hl := hh.div_const 2
    rw [zero_div] at hl
    exact hl.congr fun n => by unfold z; ring
  simpa only [sub_zero, sub_sub_cancel] using (hu.mpr hz').const_sub 1

theorem rare_full_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 ≤ p)
    (hb : ∀ᶠ n in atTop, 0 ≤ B n) :
    (Tendsto (fun n => P.real (scoreTail D Y n (B n))) atTop (𝓝 0) ∧
      Tendsto (fun n => massShare P (momentReport D Y R p n) (scoreTail D Y n (B n)))
        atTop (𝓝 1)) ↔
    (Tendsto B atTop atTop ∧
      Tendsto (fun n => B n / Real.log (atomSize D R n)) atTop (𝓝 0)) :=
  and_congr (scoreTail_rare hx hd ht) (scoreTail_full hx hd ht h hp hb)

/-- A single observable sequence captures every fixed moment. -/
theorem rare_full (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) :
    let G := fun n => scoreTail D Y n √(Real.log (atomSize D R n))
    Tendsto (fun n => P.real (G n)) atTop (𝓝 0) ∧
      ∀ p ≥ 0, Tendsto (fun n => massShare P (momentReport D Y R p n) (G n)) atTop (𝓝 1) := by
  intro G
  have hl := Real.tendsto_log_atTop.comp h.grows
  have hu := Real.tendsto_sqrt_atTop.comp hl
  refine ⟨(scoreTail_rare hx hd ht).mpr hu, fun p hp => ?_⟩
  refine (scoreTail_full hx hd ht h hp (Eventually.of_forall fun _ =>
    Real.sqrt_nonneg _)).mpr (hu.inv_tendsto_atTop.congr' ?_)
  filter_upwards [hl.eventually (eventually_gt_atTop 0)] with n hn
  have hh : 0 < Real.log (atomSize D R n) := hn
  change (√(Real.log (atomSize D R n)))⁻¹ = _
  field_simp
  rw [Real.sq_sqrt hh.le]

end Rati.SLT.DiscountProbe.Local
