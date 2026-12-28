/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryEvidence

/-!
# Stochastic free energy for the retained-history model

The reference law gives probability 2^(-n) to each observed record.
Here the free energy uses the actual likelihood, with that factor restored.
The remainder is bounded in mean absolute value under fair actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter SingularLearningTheory BinaryEvidence
open scoped ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f : U → ℝ}
  {ν : Measure ℝ} [IsFiniteMeasure ν] {b l m p q : ℝ}

def freeEnergy (μ : Measure U) (S : Set U) (f : U → ℝ) (ν : Measure ℝ)
    (n : ℕ) (a : Row n) :=
  -Real.log (∫ z, model (curve f) n z a ∂joint μ S ν)

def expansion (l m p q b : ℝ) (n : ℕ) :=
  n * Real.log 2 +
    l * Real.log (endpointStrength b n) - (m-1) * Real.log (Real.log (endpointStrength b n)) +
    p * Real.log (Real.log n) - (q-1) * Real.log (Real.log (Real.log n))

omit [IsFiniteMeasure ν] in
theorem free_energy_error {n : ℕ} (a : Row n) (hB : 1 < endpointStrength b n)
    (hL : 1 < Real.log n) (hz : 0 < normalizer μ S f ν n a) :
    freeEnergy μ S f ν n a - expansion l m p q b n =
      Real.log (evidenceScale l m p q b n) - Real.log (normalizer μ S f ν n a) := by
  simp only [normalizer, marginal, relative, weight, Pi.one_apply, one_mul] at hz ⊢
  have hp := right_ne_zero_of_mul hz.ne'
  rw [freeEnergy, expansion, evidenceScale,
    Real.log_mul (laplaceScale_pos hB).ne' (laplaceScale_pos hL).ne',
    log_laplaceScale _ _ hB, log_laplaceScale _ _ hL,
    Real.log_mul (by positivity) hp, Real.log_pow]
  ring

theorem free_energy_expansion
    (h : HasLLCExponentsOn μ S (fun w => f w ^ 2) l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hf : Measurable f)
    (hν : HasLLCExponentsOn ν univ (UnknownSpeed.speedGap b) p q) (hb : b ≤ 1 / 2)
    (hx : ∀ w ∈ S, |f w| ≤ 1) (ha : ∀ᵐ α ∂ν, α ∈ Icc 0 b) :
    ∃ M > (0 : ℝ), ∀ᶠ n in atTop,
      (reference n).expect (fun a => |freeEnergy μ S f ν n a - expansion l m p q b n|) ≤ M := by
  obtain ⟨M, hM, ht⟩ := evidence_log_rate h hl hS hμ hf hν hb hx ha
  refine ⟨M, hM, ?_⟩
  filter_upwards [ht, (endpoint_atTop hb).eventually (eventually_gt_atTop 1),
    log_n_atTop.eventually (eventually_gt_atTop 1)] with n hn hB hL
  refine le_trans ((reference n).expect_mono ?_) hn.2.2
  intro a
  rw [free_energy_error a hB hL (hn.2.1 a), abs_sub_comm]

end Rati.SLT.DiscountProbe.Ages
