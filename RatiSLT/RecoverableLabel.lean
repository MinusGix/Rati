/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorRecovery

/-! # Identifying the recoverable statistics for a general prior

A measurable reference experiment indexed by an observable label
certifies necessity. When the reference is absolutely continuous under
the true experiment, every exact readout agrees with its reference mean.
This bypasses any choice of a representative in the prior's support.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {L : W → T}

/-- The statistic agrees almost everywhere with a measurable function of a label.
This allows dependence between parameters under the prior. -/
def Factors (ν : Measure W) (L : W → T) (g : W → U) : Prop :=
  ∃ f : T → U, Measurable f ∧ g =ᵐ[ν] f ∘ L

/-- A recoverable label sufficient to determine every exactly recoverable
real statistic. It need not preserve every piece of noisy evidence. -/
def Identifies (ν : Measure W) (L : W → T) : Prop :=
  M.Reveals ν L ∧ ∀ g : W → ℝ, M.Reveals ν g → Factors ν L g

variable {M}

omit [IsProbabilityMeasure ν] in
theorem Reveals.of_factors {h : W → U} (hL : M.Reveals ν L) (hh : Factors ν L h) :
    M.Reveals ν h := by
  obtain ⟨f, hf, he⟩ := hh
  exact (hL.comp hf).congr he.symm

omit [IsProbabilityMeasure ν] in
theorem Reveals.factors (h : M.Reveals ν g) (K : Kernel T Stream) [IsMarkovKernel K]
    (hK : ∀ᵐ w ∂ν, K (L w) ≪ M.stream w) : Factors ν L g := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨fun t => ∫ s, R s ∂K t,
    (hR.stronglyMeasurable.integral_kernel (κ := K)).measurable, ?_⟩
  filter_upwards [h, hK] with w hw hk
  have he : R =ᵐ[K (L w)] (fun _ => g w) := hk.ae_le hw
  change g w = ∫ s, R s ∂K (L w)
  rw [integral_congr_ae he]
  simp

omit [IsProbabilityMeasure ν] in
theorem Reveals.identifies (h : M.Reveals ν L) (K : Kernel T Stream) [IsMarkovKernel K]
    (hK : ∀ᵐ w ∂ν, K (L w) ≪ M.stream w) : M.Identifies ν L :=
  ⟨h, fun _ hg => hg.factors K hK⟩

omit [IsProbabilityMeasure ν] in
theorem Identifies.reveals_iff (h : M.Identifies ν L) :
    M.Reveals ν g ↔ Factors ν L g :=
  ⟨h.2 _, h.1.of_factors⟩

theorem Identifies.learns_iff (h : M.Identifies ν L) (hm : Measurable g)
    (hg : Integrable g ν) : M.Learns ν g ↔ Factors ν L g :=
  (M.learns_iff_reveals hm hg).trans h.reveals_iff

omit [IsProbabilityMeasure ν] in
theorem Factors.trans {S : Type*} [MeasurableSpace S] {k : W → S} {u : W → U}
    (hk : Factors ν L k) (hu : Factors ν k u) : Factors ν L u := by
  obtain ⟨f, hf, he⟩ := hk
  obtain ⟨r, hr, hr'⟩ := hu
  exact ⟨r ∘ f, hr.comp hf, hr'.trans (he.fun_comp r)⟩

omit [IsProbabilityMeasure ν] in
theorem Identifies.change_label {K : W → U} (h : M.Identifies ν L)
    (hK : Factors ν L K) (hL : Factors ν K L) : M.Identifies ν K :=
  ⟨h.1.of_factors hK, fun _ hg => hL.trans (h.2 _ hg)⟩

omit [IsProbabilityMeasure ν] in
theorem factors_const_iff (t : T) :
    Factors ν (fun _ => t) g ↔ ∃ c, ∀ᵐ w ∂ν, g w = c := by
  constructor
  · rintro ⟨f, _, h⟩
    exact ⟨f t, h⟩
  · rintro ⟨c, h⟩
    exact ⟨fun _ => c, measurable_const, h⟩

end Rati.SLT.BinaryEvidence.HistoryModel
