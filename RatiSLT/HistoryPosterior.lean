/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ConditionalLawLimit
import RatiSLT.SeparatingHistory

/-! # Posterior distributions along action histories

The parameter space is arbitrary. The target can be any nonempty standard
Borel space. The weak limit is the conditional law given the full stream.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {g : W → T}

theorem records_sup :
    (⨆ n, records (W := W) n) = MeasurableSpace.comap Prod.snd inferInstance := by
  refine le_antisymm (iSup_le fun n => ?_) observed_stream.comap_le
  rintro _ ⟨A, hA, rfl⟩
  exact ⟨history coord n ⁻¹' A, (continuous_history n).measurable hA, rfl⟩

/-- Conditional law given a record. Its value on an impossible record
can depend on the version of the regular conditional distribution. -/
def posteriorLaw (ν : Measure W) [IsProbabilityMeasure ν] (g : W → T)
    (n : ℕ) (a : Row n) : ProbabilityMeasure T :=
  (condDistrib (g ∘ Prod.fst) (history observations n) (M.joint ν) a).toProbabilityMeasure

def pathLaw (ν : Measure W) [IsProbabilityMeasure ν] (g : W → T)
    (n : ℕ) (s : Stream) : ProbabilityMeasure T :=
  M.posteriorLaw ν g n (history coord n s)

def fullLaw (ν : Measure W) [IsProbabilityMeasure ν] (g : W → T)
    (s : Stream) : ProbabilityMeasure T :=
  (condDistrib (g ∘ Prod.fst) Prod.snd (M.joint ν) s).toProbabilityMeasure

theorem measurable_fullLaw (ν : Measure W) [IsProbabilityMeasure ν] (g : W → T) :
    Measurable (M.fullLaw ν g) :=
  (condDistrib (g ∘ Prod.fst) Prod.snd (M.joint ν)).measurable.subtype_mk

/-- Integrating against the finite conditional law gives the ordinary
likelihood-weighted posterior report on the observed histories. -/
theorem pathLaw_integral (hm : Measurable g) {v : T → ℝ}
    (hv : Measurable v) (hi : Integrable (v ∘ g) ν) (n : ℕ) :
    ∀ᵐ p ∂M.joint ν, (∫ t, v t ∂(M.pathLaw ν g n p.2 : Measure T)) =
      M.predict ν (v ∘ g) n p.2 := by
  have h := condExp_ae_eq_integral_condDistrib (μ := M.joint ν) (measurable_observations n)
    (hm.comp measurable_fst).aemeasurable hv.stronglyMeasurable (M.integrable_fst hi)
  exact h.symm.trans (M.posterior_condExp hi n).symm

theorem fullLaw_integral (hm : Measurable g) {v : T → ℝ}
    (hv : Measurable v) (hi : Integrable (v ∘ g) ν) :
    ∀ᵐ p ∂M.joint ν, (∫ t, v t ∂(M.fullLaw ν g p.2 : Measure T)) =
      M.prediction ν (v ∘ g) p.2 := by
  have h := condExp_ae_eq_integral_condDistrib (μ := M.joint ν) measurable_snd
    (hm.comp measurable_fst).aemeasurable hv.stronglyMeasurable (M.integrable_fst hi)
  have he := M.prediction_condExp hi
  rw [records_sup] at he
  exact h.symm.trans he.symm

variable [TopologicalSpace T] [SecondCountableTopology T] [OpensMeasurableSpace T]

/-- Almost sure weak convergence. The exceptional set works for all
bounded continuous test functions simultaneously. -/
theorem ae_weak_limit (hm : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, Tendsto (fun n => M.pathLaw ν g n s) atTop
      (𝓝 (M.fullLaw ν g s)) :=
  Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => Tendsto (fun n => M.pathLaw ν g n p.2) atTop (𝓝 (M.fullLaw ν g p.2)))
    (ae_tendsto_condDistrib records measurable_observations (hm.comp measurable_fst)
      measurable_snd (fun _ => rfl) records_sup)

end Rati.SLT.BinaryEvidence.HistoryModel
