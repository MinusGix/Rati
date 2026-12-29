/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryModel

/-! # Posterior consistency and what a single history reveals

The full stream, without the hidden parameter, generates the limiting
observation sigma algebra. A statistic can therefore be recovered exactly
from the stream iff its posterior mean is consistent at prior-almost every
truth. Neither discreteness nor a positive prior atom is needed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} {g : W → ℝ} {n : ℕ}

variable {T U : Type*} [MeasurableSpace T] [MeasurableSpace U] {L : W → T}

/-- A single measurable readout works for prior-almost every parameter. -/
def Reveals (ν : Measure W) (L : W → T) : Prop :=
  ∃ R : Stream → T, Measurable R ∧ ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, R s = L w

/-- The finite posterior, evaluated on the first n actions. -/
def predict (ν : Measure W) (g : W → ℝ) (n : ℕ) (s : Stream) : ℝ :=
  (M.rows n).posterior ν g (history coord n s)

theorem measurable_predict (ν : Measure W) (g : W → ℝ) (n : ℕ) :
    Measurable (M.predict ν g n) :=
  (measurable_of_finite _).comp (continuous_history n).measurable

/-- A canonical readout, defined also off the set of convergence. -/
def prediction (ν : Measure W) (g : W → ℝ) (s : Stream) :=
  limsup (fun n => M.predict ν g n s) atTop

theorem measurable_prediction (ν : Measure W) (g : W → ℝ) :
    Measurable (M.prediction ν g) := Measurable.limsup (M.measurable_predict ν g)

/-- Almost sure posterior consistency at almost every truth drawn from ν. -/
def Learns (ν : Measure W) (g : W → ℝ) : Prop :=
  ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, Tendsto (fun n => M.predict ν g n s) atTop (𝓝 (g w))

variable {M}

theorem Reveals.comp (h : M.Reveals ν L) {f : T → U} (hf : Measurable f) :
    M.Reveals ν (f ∘ L) := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨f ∘ R, hf.comp hR, h.mono fun _ hw => hw.mono fun _ hs => congrArg f hs⟩

theorem Reveals.congr (h : M.Reveals ν L) {K : W → T} (hK : L =ᵐ[ν] K) :
    M.Reveals ν K := by
  obtain ⟨R, hR, h⟩ := h
  exact ⟨R, hR, (h.and hK).mono fun _ hw => hw.1.mono fun _ hs => hs.trans hw.2⟩

theorem Reveals.prod (h : M.Reveals ν L) {K : W → U} (hK : M.Reveals ν K) :
    M.Reveals ν (fun w => (L w, K w)) := by
  obtain ⟨R, hR, h⟩ := h
  obtain ⟨S, hS, hK⟩ := hK
  refine ⟨fun s => (R s, S s), hR.prodMk hS, ?_⟩
  filter_upwards [h, hK] with w hw hw'
  filter_upwards [hw, hw'] with s hs hs'
  exact Prod.ext hs hs'

theorem reveals_pi {ι : Type*} [Countable ι] {F : W → ι → T}
    (h : ∀ i, M.Reveals ν (fun w => F w i)) : M.Reveals ν F := by
  unfold Reveals at h
  choose R hR h using h
  refine ⟨fun s i => R i s, Measurable.of_eval hR, ?_⟩
  filter_upwards [ae_all_iff.mpr h] with w hw
  filter_upwards [ae_all_iff.mpr hw] with s hs
  exact funext hs

theorem reveals_of_estimator (f : (n : ℕ) → Row n → ℝ)
    (h : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => f n (history coord n s)) atTop (𝓝 (g w))) : M.Reveals ν g := by
  refine ⟨fun s => limsup (fun n => f n (history coord n s)) atTop,
    Measurable.limsup (fun n =>
      (measurable_of_finite (f n)).comp (continuous_history n).measurable), ?_⟩
  exact h.mono fun _ hw => hw.mono fun _ hs => hs.limsup_eq

theorem Learns.reveals (h : M.Learns ν g) : M.Reveals ν g :=
  ⟨M.prediction ν g, M.measurable_prediction ν g,
    h.mono fun _ hw => hw.mono fun _ hs => hs.limsup_eq⟩

theorem reveals_const (M : HistoryModel W) (ν : Measure W) (t : T) :
    M.Reveals ν (fun _ => t) :=
  ⟨fun _ => t, measurable_const, .of_forall fun _ => .of_forall fun _ => rfl⟩

theorem Reveals.joint_eq (h : M.Reveals ν g) (hm : Measurable g) :
    ∃ R : Stream → ℝ, Measurable R ∧ g ∘ Prod.fst =ᵐ[M.joint ν] R ∘ Prod.snd := by
  obtain ⟨R, hR, h⟩ := h
  refine ⟨R, hR, Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hm.comp measurable_fst) (hR.comp measurable_snd)) ?_⟩
  exact h.mono fun _ hw => hw.mono fun _ hs => hs.symm

variable [IsProbabilityMeasure ν]

theorem Reveals.learns (h : M.Reveals ν g) (hm : Measurable g) (hg : Integrable g ν) :
    M.Learns ν g := by
  obtain ⟨R, hR, he⟩ := h.joint_eq hm
  have hi := (M.integrable_fst hg).congr he
  have ht := hi.tendsto_ae_condExp (ℱ := records) (hR.comp observed_stream).stronglyMeasurable
  have hs (n : ℕ) := (M.posterior_condExp hg n).trans (condExp_congr_ae he)
  apply Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => Tendsto (fun n => M.predict ν g n p.2) atTop (𝓝 (g p.1)))
  filter_upwards [ht, ae_all_iff.mpr hs, he] with p hp hpe heq
  rw [← heq] at hp
  exact hp.congr fun n => (hpe n).symm

theorem learns_iff_reveals (M : HistoryModel W) (hm : Measurable g) (hg : Integrable g ν) :
    M.Learns ν g ↔ M.Reveals ν g :=
  ⟨Learns.reveals, fun h => h.learns hm hg⟩


/-- There is always a limiting prediction. It can still depend on the
particular sample even after infinitely many observations. -/
theorem joint_predict_limit (M : HistoryModel W) (hg : Integrable g ν) :
    ∀ᵐ p ∂M.joint ν,
      Tendsto (fun n => M.predict ν g n p.2) atTop
        (𝓝 ((M.joint ν)[g ∘ Prod.fst | ⨆ n, records n] p)) := by
  filter_upwards [tendsto_ae_condExp (μ := M.joint ν) (ℱ := records) (g ∘ Prod.fst),
    ae_all_iff.mpr (M.posterior_condExp hg)] with p hp hpe
  exact hp.congr fun n => (hpe n).symm

theorem prediction_condExp (M : HistoryModel W) (hg : Integrable g ν) :
    M.prediction ν g ∘ Prod.snd =ᵐ[M.joint ν]
      (M.joint ν)[g ∘ Prod.fst | ⨆ n, records n] :=
  (M.joint_predict_limit hg).mono fun _ hp => hp.limsup_eq

theorem ae_predict_limit (M : HistoryModel W) (hg : Integrable g ν) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => M.predict ν g n s) atTop (𝓝 (M.prediction ν g s)) := by
  apply Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => Tendsto (fun n => M.predict ν g n p.2) atTop (𝓝 (M.prediction ν g p.2)))
  filter_upwards [M.joint_predict_limit hg] with p hp
  unfold prediction
  rw [hp.limsup_eq]
  exact hp

theorem predict_limit_L1 (M : HistoryModel W) (hg : Integrable g ν) :
    Tendsto (fun n => eLpNorm (M.predict ν g n ∘ Prod.snd - M.prediction ν g ∘ Prod.snd)
      1 (M.joint ν)) atTop (𝓝 0) := by
  refine (tendsto_eLpNorm_condExp (μ := M.joint ν) (ℱ := records) (g ∘ Prod.fst)).congr
    fun n => eLpNorm_congr_ae ?_
  exact ((M.posterior_condExp hg n).sub (M.prediction_condExp hg)).symm

theorem Learns.L1 (h : M.Learns ν g) (hm : Measurable g) (hg : Integrable g ν) :
    Tendsto (fun n => eLpNorm (M.predict ν g n ∘ Prod.snd - g ∘ Prod.fst)
      1 (M.joint ν)) atTop (𝓝 0) := by
  have he : M.prediction ν g ∘ Prod.snd =ᵐ[M.joint ν] g ∘ Prod.fst :=
    Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun ((M.measurable_prediction ν g).comp measurable_snd)
        (hm.comp measurable_fst)) (h.mono fun _ hw => hw.mono fun _ hs => hs.limsup_eq)
  refine (M.predict_limit_L1 hg).congr fun n => eLpNorm_congr_ae ?_
  exact EventuallyEq.rfl.sub he

end Rati.SLT.BinaryEvidence.HistoryModel
