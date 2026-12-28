/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BranchEnvelope
import RatiSLT.SignalRecords

/-! # The direct share of the full posterior at every power -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

omit [IsProbabilityMeasure P] in
theorem branch_integrable {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (R S : ℕ → ℝ) (p : ℝ) : Integrable (branchWeight D Y R S p n) P :=
  hx.joint_law.integrable_comp_of_integrable
    (g := fun a => R n * branchMoment (R n) (S n) p (likelihood (D n) a)) Integrable.of_finite

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem branch_leading (hp : 0 ≤ p) :
    let V := adjustedAtom D R S
    LeadingWeight P atTop (branchWeight D Y R S p) (directEstimate D V p) ∧
    RelativeL1 P atTop (branchWeight D Y R S p) (directWeight D Y V p)
      (directEstimate D V p) := by
  intro V
  have hf := direct_leading hx hd ht h hp
  have hg := (direct_leading hx hd ht h.relaxed hp).rescale hf.scale (relaxed_scale ht h hp)
  have hh := branch_envelope hd ht h hs hp (hs.mono fun _ hi => adjusted_eq hi R D) Y
  refine hf.sandwich (v := fun _ _ => 0) hg ?_ ?_ ?_ ?_ (outside_small hx ht h hp) ?_
  · filter_upwards [hf.valid, hh] with n hn hi
    exact ⟨branch_integrable (hx n) R S p, fun ω => (hn.2 ω).trans (hi ω).1⟩
  · exact Eventually.of_forall fun _ => ⟨integrable_zero _ _ _, fun _ => le_rfl⟩
  · exact Eventually.of_forall fun n => (hx n).joint_law.integrable_comp_of_integrable
      (g := fun a => directEstimate D V p n *
        (Real.exp (tilt (D n) a ^ 2 / 4) / time (D n))) Integrable.of_finite
  · simp
  simpa only [sub_zero] using hh

theorem branch_equivalent (hp : 0 ≤ p) :
    let w := cutoffWidth D (adjustedAtom D R S)
    Tendsto (fun n => (∫ ω, branchWeight D Y R S p n ω ∂P) /
      (w n * (w n ^ p / (p + 1)))) atTop (𝓝 1) := by
  intro w
  refine (branch_leading hx hd ht h hs hp).1.mean.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  rw [directEstimate, momentScale_eq (zero_lt_one.trans hn.2.1)]
  rfl

theorem branch_retention (hp : 0 ≤ p) {ε : ℝ} (he : 0 < ε) :
    let V := adjustedAtom D R S
    ∀ᶠ n in atTop, ∀ u : Ω → ℝ, Retention u →
      |weightedMean P u (branchWeight D Y R S p n) -
        weightedMean P u (momentReport D Y V p n)| < ε := by
  intro V
  obtain ⟨hf, hh⟩ := branch_leading hx hd ht h hs hp
  filter_upwards [hf.uniform (direct_leading hx hd ht h hp) hh he, h.positive] with n hn hv u hu
  have he' := hn u hu
  unfold directWeight at he'
  rwa [weightedMean_scale P u _ hv.ne'] at he'

theorem branch_score_law (hp : 0 ≤ p) :
    let V := adjustedAtom D R S
    PowerCDF atTop (fun n x => massShare P (branchWeight D Y R S p n) (eventScore D Y V n x))
      ((p + 1) / 2) := by
  intro V
  have hm := (score_tracks hx hd (h.window ht) id (Set.univ : Set ℝ)).measurable
  refine PowerCDF.of_massShare (X := scorePosition D Y (atomSize D V)) (by positivity) ?_ ?_
  · filter_upwards [(branch_leading hx hd ht h hs hp).1.sampling] with n hn
    exact ⟨hn.finite, ae_of_all _ hn.nonneg, hn.pos⟩
  intro x hx'
  have hv := (score_distribution hx hd ht h hp).interior x hx'
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [branch_retention hx hd ht h hs hp (half_pos he),
    Metric.tendsto_nhds.mp hv _ (half_pos he)] with n hn hh
  have hg : MeasurableSet (eventScore D Y V n x) := measurableSet_le (hm n) measurable_const
  have hi := hn _ (Retention.event hg)
  rw [← massShare_eq P _ hg, ← massShare_eq P _ hg] at hi
  rw [Real.dist_eq] at hh ⊢
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add hi hh).trans_eq (add_halves _))

end Rati.SLT.DiscountProbe.Local
