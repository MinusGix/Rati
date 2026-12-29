/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignedTails
import RatiSLT.ReciprocalTails

/-! # Recovering the signed reward law

The positive tails recover the restriction to positive rewards.
Reflecting all magnitudes onto the nonpositive ray and removing
the known positive contribution then recovers the rest.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c p q ε : ℝ}
variable {g : ℝ → ℝ}

theorem positive_tail_ext [IsFiniteMeasure μ] (hh : ∀ x > (0 : ℝ), μ (Ioi x) = ν (Ioi x)) :
    μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  refine restrict_positive_eq fun r hr => tail_ext fun x => ?_
  rw [Measure.restrict_apply measurableSet_Ioi, Measure.restrict_apply measurableSet_Ioi,
    Ioi_inter_Ioi]
  exact hh _ (hr.trans_le (le_max_right _ _))

theorem ext_by_sign [IsFiniteMeasure μ]
    (hm : μ.map (fun x => |x|) = ν.map (fun x => |x|))
    (hp : μ.restrict (Ioi 0) = ν.restrict (Ioi 0)) : μ = ν := by
  have he (s : Set ℝ) (hs : MeasurableSet s) : μ (s ∩ Ioi 0) = ν (s ∩ Ioi 0) := by
    rw [← Measure.restrict_apply hs, ← Measure.restrict_apply hs, hp]
  ext s hs
  let t := (fun x : ℝ => -|x|) ⁻¹' s
  have ht : MeasurableSet t := measurable_id'.abs.neg hs
  have hh : μ t = ν t := by
    have hs' : MeasurableSet ((fun x : ℝ => -x) ⁻¹' s) := measurable_neg hs
    have he' := congrArg (fun ρ : Measure ℝ => ρ ((fun x : ℝ => -x) ⁻¹' s)) hm
    rw [Measure.map_apply measurable_id'.abs hs', Measure.map_apply measurable_id'.abs hs'] at he'
    exact he'
  have hd : s \ Ioi (0 : ℝ) = t \ Ioi (0 : ℝ) := by
    ext x
    rcases le_or_gt x 0 with hx | hx
    · simp [t, abs_of_nonpos hx]
    simp [hx]
  rw [← measure_inter_add_sdiff t measurableSet_Ioi,
    ← measure_inter_add_sdiff t measurableSet_Ioi,
    ← he t ht, ENNReal.add_right_inj (measure_ne_top _ _)] at hh
  rw [← measure_inter_add_sdiff s measurableSet_Ioi,
    ← measure_inter_add_sdiff s measurableSet_Ioi,
    he s hs, hd, hh]

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]

theorem outside_null (hr : 0 < r) (ho : ¬0 < outerMass μ r) :
    μ.restrict unitInterval (Ioi r) = 0 := by
  rw [Measure.restrict_apply measurableSet_Ioi]
  apply measure_mono_null (t := outside r ∩ unitInterval)
  · exact fun x hx => ⟨lt_of_lt_of_le (show r < x from hx.1) (le_abs_self _), hx.2⟩
  exact of_not_not (fun hh => ho ((outer_pos hr).mpr hh))

theorem reward_law (hm : magnitudeLaw μ = magnitudeLaw ν)
    (he : ∀ r > (0 : ℝ), 0 < outerMass μ r → report μ r id 0 = report ν r id 0) :
    μ.restrict unitInterval = ν.restrict unitInterval := by
  refine ext_by_sign hm (positive_tail_ext fun r hr => ?_)
  by_cases ho : 0 < outerMass μ r
  · exact positive_reward_tail hr ho hm (he r hr ho)
  have hh : outerMass ν r = outerMass μ r := by
    rw [outerMass_integral, outerMass_integral, magnitudeTail, magnitudeTail, hm]
  rw [outside_null hr ho, outside_null hr (show ¬0 < outerMass ν r by rwa [hh])]

theorem reward_law_eq [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hμ : μ unitInterval = 1) (hν : ν unitInterval = 1)
    (hm : magnitudeLaw μ = magnitudeLaw ν)
    (he : ∀ r > (0 : ℝ), 0 < outerMass μ r → report μ r id 0 = report ν r id 0) :
    μ = ν := by
  have hs (ρ : Measure ℝ) [IsProbabilityMeasure ρ] (hρ : ρ unitInterval = 1) :
      ρ.restrict unitInterval = ρ := by
    refine Measure.restrict_eq_self_of_ae_mem ?_
    exact (ae_iff_measure_eq measurableSet_Icc.nullMeasurableSet).mpr
      (hρ.trans measure_univ.symm)
  exact (hs μ hμ).symm.trans ((reward_law hm he).trans (hs ν hν))

end Rati.SLT.ProductModel.Edge
