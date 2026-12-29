/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalSeparation
import RatiSLT.SliceSeparation

/-! # Selecting large feasible rewards, including under misspecification

Compare the integrated likelihood of smaller rewards with that of
every reward reaching a fixed larger radius no greater than the true
signal magnitude. Only the normalized score law is used.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Set Filter BinaryEvidence
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w r b c ε : ℝ}
variable {D : Design} {A : (n : ℕ) → Fin n → Bool}
open ProductModel ScaleIdentity
variable {t x y z : ℝ}

theorem radial_selection (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hx : Tendsto (fun n => score (D n) u (A n) / strength (D n)) atTop (𝓝 0)) :
    RadialSelection (fun n => likelihood (D n) (A n)) |u| := by
  refine ⟨fun _ => continuous_likelihood _ _, fun _ => likelihood_pos _ _,
    fun a b ha hab hb ε he => ?_⟩
  obtain ⟨c, hca, hcb⟩ := exists_between hab
  have hc := ha.trans_lt hca
  have hb' := hb.trans hu
  have hgap := sub_pos.mpr hca
  have ht := likelihood_separation hd hu hB hx hgap
    (show 0 < ε * (b - c) / 2 from by have := sub_pos.mpr hcb; positivity)
  filter_upwards [ht] with n hn x y h₁ h₂ h₃
  have hf := continuous_likelihood (D n) (A n)
  have hp := likelihood_pos (D n) (A n)
  rcases le_total 0 u with h | h
  · rw [abs_of_nonneg h] at hb
    refine slice_from_interval hf hp h₁ h₃ hcb
      (Icc_subset_Icc ((neg_nonpos.mpr (abs_nonneg y)).trans hc.le) h₂) he ?_
    intro v hv w hw
    have hw' : c ≤ w := hw.1
    apply hn v w (hv.trans (hab.le.trans hb')) ?_
      (Or.inl ⟨(le_abs_self _).trans (hv.trans (hca.le.trans hw.1)), hw.2.trans hb⟩)
    · exact le_trans (by linarith only [hw', (le_abs_self _).trans hv] : c - a ≤ -(v - w))
        (neg_le_abs _)
    rw [abs_of_pos (hc.trans_le hw')]
    exact hw.2.trans hb'
  rw [abs_of_nonpos h] at hb
  refine slice_from_interval hf hp h₁ h₃ (neg_lt_neg hcb)
    (Icc_subset_Icc (neg_le_neg h₂) ((neg_nonpos.mpr hc.le).trans (abs_nonneg y))) he ?_
  intro v hv w hw
  rw [show -c - -b = b - c by ring]
  have hv' : -a ≤ v := (abs_le.mp hv).1
  have hw' : w ≤ -c := hw.2
  refine hn v w (hv.trans (hab.le.trans hb')) ?_
    (Or.inr ⟨(by linarith only [hb, hw.1]), hw'.trans ((neg_le_neg hca.le).trans hv')⟩)
    ((show c - a ≤ v - w by linarith only [hv', hw']).trans (le_abs_self _))
  rw [abs_of_neg (hw'.trans_lt (neg_neg_of_pos hc))]
  linarith only [hw.1, hb']

namespace ProbePlan
variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}

theorem SignalPath.radial (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    RadialSelection (fun n => H.signalLikelihood X n ω) |u| :=
  radial_selection (D := H.designs X ω) (A := records X ω)
    (fun _ => h.bounded.probes_le _) hu h.strength_top h.score_strength

end ProbePlan
end Rati.SLT.DiscountProbe
