/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardLaw
import RatiSLT.InitialCost

/-! # Approaching a threshold through rational experiments

All sufficiently close rows above r eventually report a payoff close
to the strict tail mean at r. The required sample size can differ
between rows. Individual rows need not converge.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω Ω' : Type*} {H K : RationalSignal → ProbePlan}
  {X : RationalSignal → ℕ → Ω → Bool} {Y : RationalSignal → ℕ → Ω' → Bool}
  {ω : Ω} {η : Ω'}
variable {g : ℝ → ℝ}

def NormalRows (H : RationalSignal → ProbePlan) (X : RationalSignal → ℕ → Ω → Bool)
    (ω : Ω) : Prop :=
  ∀ q, (H q).NormalSignal (signalValue q) (X q) ω

theorem ae_normal_rows [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : ∀ q, Follows P (H q) (signalValue q) (X q)) (hb : ∀ q, (H q).Bounded) :
    ∀ᵐ ω ∂P, (∀ q, (H q).Growing (X q) ω) → NormalRows H X ω := by
  have he (q) := (hx q).ae_normal_signal (hb q)
    ((abs_of_pos (signalValue_mem q).1).trans_le (signalValue_mem q).2.le)
  filter_upwards [ae_all_iff.mpr he] with ω hh hg q
  exact hh q (hg q)

namespace NormalRows

variable (h : NormalRows H X ω)
include h

theorem costs : IdentifiesCosts H X ω := by
  intro μ hi hm C
  exact forall_congr' fun q => (h q).profile_cluster hm (signalValue_mem q).1.ne' (C q)

variable [IsFiniteMeasure μ] (hr : 0 < r) (ho : 0 < outerMass μ r)
include hr ho

theorem near_report (hg : AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, |g x| ≤ 1) (he : 0 < ε) :
    ∃ b > r, ∀ q, signalValue q ∈ Ioo r b →
      ∀ᶠ n in atTop, |(H q).latentReport (X q) ω μ g n - report μ r g 0| < ε := by
  have hl := (outerMass_right μ hr).eventually (lt_mem_nhds ho)
  obtain ⟨b, h₁, h₂⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hl.and (report_right hr ho (half_pos he)))
  refine ⟨b, h₁, fun q hq => ?_⟩
  obtain ⟨hp, hd⟩ := h₂ hq
  have hs := signalValue_mem q
  have ha := abs_of_pos hs.1
  have hh := (h q).reward_response (ha.trans_lt hs.2) hs.1.ne'
    (μ := μ) (by rwa [ha]) hg hb
  filter_upwards [hh.error.eventually (gt_mem_nhds (half_pos he))] with n hn
  have ht := hd _ (hh.unit n) g hg hb
  rw [Real.dist_eq, ha] at hn
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hn ht).trans_eq (add_halves ε))

theorem near_signed (he : 0 < ε) :
    ∃ b > r, ∀ q, signalValue q ∈ Ioo r b →
      ∀ᶠ n in atTop, |(H q).latentReport (X q) ω μ id n - report μ r id 0| < ε :=
  h.near_report hr ho (by fun_prop) (reward_bound μ) he

end NormalRows
end Rati.SLT.DiscountProbe.ProbePlan
