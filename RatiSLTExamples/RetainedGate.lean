/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportOrders
import RatiSLTExamples.TwoActionGate
import RatiSLTExamples.AdaptiveDeviation

/-!
# One fixed gate for the whole population

Ask everyone whether both signs were positive. In a fresh panel
this loses the second moment. Keeping the replies restores the
whole weak law. One new person per period already suffices with
logarithmic decay.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink MeasureTheory.LevyProkhorov

/-- One person per panel. One noiseless bit from that person. -/
def wire (_ : ℕ) (_ : Fin 1) : Channel Bool Bool ℝ := Channel.ofDet id

theorem wire_total (i : ℕ) : BinaryLink.total (wire i) = 1 := by
  norm_num [BinaryLink.total, strength_formula, wire, Channel.ofDet, ProbDist.dirac_apply]

abbrev stream (d : ℕ → ℝ) (Q : Question) := accumulated (survey wire d Q)

theorem gates_slow (b : Row 2 → Bool) :
    Estimable (stream slowInput (Channel.ofDet b)) (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      IsGate b := by
  rw [stream, archive_deterministic_iff b (N := fun _ => 1) (d := slowInput) (slowInput_vanish 2)]
  apply and_iff_left
  intro j _
  simpa only [Cumulative, wire_total, one_mul] using slowInput_divergence j

theorem gate_slow :
    Estimable (stream slowInput (Channel.ofDet gate))
      (probabilityMeasureHomeomorph (Ω := Signal)) :=
  (gates_slow gate).mpr ((mixed_iff _).mp gate_mixed)

theorem table_power_iff (Q : Question) {α : ℝ} (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    Estimable (stream (fun i => decay α (i+1)) Q) (moment k) ↔
      α * k ≤ 1 / 2 ∧ Visible Q k := by
  have hs : Vanishing (design (fun _ => 1) (fun i => decay α (i+1))) :=
    successivePowers_vanish 2 ha
  rw [stream, archive_moment_iff hs hk, ← cumulative_iff hs]
  have hw : ∀ i, BinaryLink.total (wire i) = ((successivePowers 2 α).N i : ℝ) := by
    intro i
    rw [wire_total]
    norm_num [successivePowers, successive]
  exact and_congr ((retainedOrder_full (S := successivePowers 2 α) (L := wire) hw).trans
    ((successivePowers_order 2 α k).trans (and_iff_right (width_le_two k)))) Iff.rfl

theorem gate_power_iff {α : ℝ} (ha : 0 < α) {k : ℕ} (hk : 0 < k) :
    Estimable (stream (fun i => decay α (i+1)) (Channel.ofDet gate)) (moment k) ↔
      α * k ≤ 1 / 2 :=
  (table_power_iff _ ha hk).trans (and_iff_left (gate_mixed.visible k))

theorem gate_kept {D : Type*} [MetricSpace D] {F : Population → D} (hf : Continuous F) :
    Estimable (accumulated responses) F :=
  (full_retained_iff (S := twoActions) twoActions_vanish direct_strength
    (gate_mixed.covers (N := twoActions.N) (d := twoActions.d) (L := direct) twoActions_vanish)
    hf).mpr ((pooled_estimable_iff twoActions_vanish hf).mpr
      fun μ ν he => congrArg F (probabilityMeasureHomeomorph.injective
        ((pooled_estimable_iff twoActions_vanish probabilityMeasureHomeomorph.continuous).mp
          twoActions_retained μ ν he)))

theorem same_gate :
    (¬ ∃ R, Consistent responses (moment 2) R) ∧
    Estimable (accumulated responses) (probabilityMeasureHomeomorph (Ω := Signal)) ∧
    Estimable (accumulated responses) meanDeviation ∧
    Tendsto (twoActions.minimax meanDeviation) atTop (𝓝 (1 / 64 : ℝ)) :=
  ⟨gate_gap.2.2, gate_kept probabilityMeasureHomeomorph.continuous,
    gate_kept continuous_meanDeviation, deviation_keep_or_forget.1⟩

theorem same_gate_prior {ρ : Measure Population} [IsProbabilityMeasure ρ]
    {g : Population → ℝ} (hg : BoundedReport g) :
    VanishingRisk (archive direct twoActions.d (Channel.ofDet gate)) ρ g := by
  have h := gate_mixed.covers (N := twoActions.N) (d := twoActions.d)
    (L := direct) twoActions_vanish
  exact (full_retained_prior_iff (S := twoActions) twoActions_vanish direct_strength h hg).mpr
    (pooled_prior_all twoActions_vanish ((pooled_full_law_iff twoActions_vanish).mp
      twoActions_retained) hg)

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
