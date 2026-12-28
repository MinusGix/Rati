/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalClasses
import RatiSLTExamples.HistoryChoice

/-!
# Finite information and the behavior of a misspecified learner

All almost sure statements under fair actions extend to every
square-summable truth. In particular an analyst who rules out
speeds above the boundary can learn zero with confidence at a
nonzero truth above the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter BinaryEvidence MeasureTheory Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {X : ℕ → Ω → Bool} {x y b c : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem sameClass.ae (h : sameClass x b y c) :
    ae (streamLaw (path x b)) = ae (streamLaw (path y c)) :=
  same_null_events (difference_iff.mpr h)

theorem finiteEnergy.fair (h : finiteEnergy x b) :
    ae (streamLaw (path x b)) = ae (streamLaw 0) :=
  same_null_events (by simpa only [Pi.zero_apply, zero_sub, neg_sq] using path_summable.mpr h)

variable (hs : IsProbeSample P (fun i : ℕ => decay b (i + 1)) x X)
  (he : finiteEnergy x b)
include hs he

theorem transfer_fair {G : Stream → Prop} (hg : ∀ᵐ s ∂streamLaw 0, G s) :
    ∀ᵐ ω ∂P, G (fun i => X i ω) := by
  have hh : ∀ᵐ s ∂streamLaw (path x b), G s := by rw [he.fair]; exact hg
  exact (stream_preserving hs).quasiMeasurePreserving.ae hh

variable (ha : ∀ᵐ a ∂ν, 0 ≤ a)
include ha

theorem finite_prior_boundary :
    ∀ᵐ ω ∂P,
    (Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 0) ↔
      ν (Ioi (1 / 2)) = 0) ∧
    (Tendsto (fun n => fullLatent ν n (history X n ω)) atTop (𝓝 0) ↔
      ν (Ioi (1 / 2)) = 0) :=
  transfer_fair hs he (boundary_iff BinaryEvidence.fair_sample ha)

theorem finite_prior_tail (ht : 0 < ν (Ioi (1 / 2))) :
    ∀ᵐ ω ∂P, (∃ c > (0 : ℝ), ∃ d > (0 : ℝ),
      Tendsto (fun n => fullDirect ν n (history X n ω)) atTop (𝓝 c) ∧
      Tendsto (fun n => fullLatent ν n (history X n ω)) atTop (𝓝 d)) ∧
      Tendsto (fun n => directMass ν n (history X n ω)) atTop (𝓝 0) ∧
      Tendsto (fun n => latentMass ν n (history X n ω)) atTop (𝓝 0) :=
  transfer_fair hs he (above_boundary BinaryEvidence.fair_sample ha ht)

omit ha in
theorem finite_wrong_model (ht : ∀ᵐ a ∂ν, a ∈ speeds) {t ρ : ℝ} (hp : 0 < t)
    (hρ : 0 < ρ) :
    ∀ᵐ ω ∂P, Tendsto (fun n => modelProb ν ρ n (history X n ω)) atTop (𝓝 0) ∧
      ∀ᶠ n in atTop, fullDirect ν n (history X n ω) < t ∧
        fullLatent ν n (history X n ω) < t ∧ averaged ν ρ n (history X n ω) < t := by
  have h₀ := (ht.mono fun _ h => h.1 : ∀ᵐ a ∂ν, 0 ≤ a)
  have hz : ν (Ioi (1 / 2)) = 0 := measure_eq_zero_iff_ae_notMem.mpr
    (ht.mono fun _ h => not_lt.mpr h.2)
  filter_upwards [finite_prior_boundary hs he h₀,
    transfer_fair hs he (ae_model_choice BinaryEvidence.fair_sample)] with ω hw hw'
  have hd := hw.1.mpr hz
  have hl := hw.2.mpr hz
  have h := (hw' (fun _ => ν) (fun _ => inferInstance) (fun _ => ht)).2.2 ρ hρ
  have hm : Tendsto (fun n => averaged ν ρ n (history X n ω)) atTop (𝓝 0) := by
    have hu := h.1.mul (hd.add (((tendsto_const_nhds (x := (1 : ℝ))).sub hd).const_mul (ρ / 2)))
    rw [zero_mul] at hu
    exact hu.congr' (Eventually.of_forall fun n => (averaging_formula ht ρ (history X n ω)).symm)
  exact ⟨h.1, (hd.eventually (gt_mem_nhds hp)).and
    ((hl.eventually (gt_mem_nhds hp)).and (hm.eventually (gt_mem_nhds hp)))⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
