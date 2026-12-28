/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DecisionBoundary
import Rati.Learning.HighProbability
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! # Uniform convergence of reversal probabilities in the price

Pointwise weak convergence of a joint report with atomless limiting
costs suffices. The arctangent puts every price in one compact interval.
-/

noncomputable section
namespace Rati.Learning
open Filter MeasureTheory Set
open scoped Topology

variable {ι Ω Ω' E : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  [MeasurableSpace E] [NormedAddCommGroup E] [SecondCountableTopology E] [BorelSpace E]
  {L : Filter ι} [L.IsCountablyGenerated] {Y : ι → Ω → E} {X : Ω' → E}
  {f g : E → ℝ}

def straddle (P : Measure Ω) (Y : Ω → E) (f g : E → ℝ) (s : ℝ) :=
  P.real {ω | f (Y ω) < s ∧ s < g (Y ω)}

theorem moving_straddle (h : TendstoInDistribution Y L X (fun _ => P) Q)
    (hf : Continuous f) (hg : Continuous g) {p : ι → ℝ} {s : ℝ} (hp : Tendsto p L (𝓝 s))
    (h₁ : Q {z | f (X z) = s} = 0) (h₂ : Q {z | g (X z) = s} = 0) :
    Tendsto (fun i => straddle P (Y i) f g (p i)) L (𝓝 (straddle Q X f g s)) := by
  have ht : TendstoInMeasure P (fun i _ => p i) L (fun _ => s) :=
    highProbability.constant.mpr (hp.comp (highProbability.fst P L))
  have he : TendstoInDistribution (fun i ω => (Y i ω, p i)) L
      (fun z => (X z, s)) (fun _ => P) Q :=
    h.prodMk_of_tendstoInMeasure_const Y (fun i _ => p i) X ht (fun _ => aemeasurable_const)
  exact straddle_probability (f := fun y => f y.1) (p := Prod.snd) (g := fun y => g y.1)
    he (hf.comp continuous_fst) continuous_snd (hg.comp continuous_fst) h₁ h₂

theorem continuous_straddle (h : AEMeasurable X Q) (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t, Q {z | f (X z) = t} = 0) (h₂ : ∀ t, Q {z | g (X z) = t} = 0) :
    Continuous (straddle Q X f g) :=
  continuous_iff_continuousAt.mpr fun s =>
    moving_straddle (tendstoInDistribution_const h) hf hg tendsto_id (h₁ s) (h₂ s)

theorem local_straddle (h : TendstoInDistribution Y L X (fun _ => P) Q)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t, Q {z | f (X z) = t} = 0) (h₂ : ∀ t, Q {z | g (X z) = t} = 0) :
    TendstoLocallyUniformly (fun i => straddle P (Y i) f g) (straddle Q X f g) L := by
  refine tendstoLocallyUniformly_iff_forall_tendsto.mpr fun s => ?_
  have ht : TendstoInDistribution (fun i : ι × ℝ => Y i.1) (L ×ˢ 𝓝 s) X (fun _ => P) Q :=
    ⟨fun i => h.forall_aemeasurable i.1, h.aemeasurable_limit, h.tendsto.comp tendsto_fst⟩
  have he := moving_straddle ht hf hg tendsto_snd (h₁ s) (h₂ s)
  have hc := continuous_straddle h.aemeasurable_limit hf hg h₁ h₂
  exact (((hc.tendsto s).comp tendsto_snd).prodMk_nhds he).mono_right (nhds_le_uniformity _)

theorem atomless_arctan {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {T : Ω → ℝ}
    (h : ∀ t, P {z | T z = t} = 0) (s : ℝ) :
    P {z | Real.arctan (T z) = s} = 0 := by
  rcases eq_empty_or_nonempty {z | Real.arctan (T z) = s} with he | ⟨x, hx⟩
  · rw [he, measure_empty]
  exact measure_mono_null (fun _ hz => Real.arctan_injective (Eq.trans hz (Eq.symm hx))) (h (T x))

theorem uniform_straddle (h : TendstoInDistribution Y L X (fun _ => P) Q)
    (hf : Continuous f) (hg : Continuous g)
    (h₁ : ∀ t, Q {z | f (X z) = t} = 0) (h₂ : ∀ t, Q {z | g (X z) = t} = 0) :
    TendstoUniformly (fun i => straddle P (Y i) f g) (straddle Q X f g) L := by
  have ht := local_straddle h (Real.continuous_arctan.comp hf)
    (Real.continuous_arctan.comp hg)
    (atomless_arctan (T := f ∘ X) h₁) (atomless_arctan (T := g ∘ X) h₂)
  have hu := tendstoLocallyUniformly_iff_forall_isCompact.mp ht
    (Icc (-(Real.pi / 2)) (Real.pi / 2)) isCompact_Icc
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hu ε hε] with i hi
  intro s
  have hs := hi (Real.arctan s)
    ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  simpa only [straddle, Function.comp_apply, Real.arctan_lt_arctan_iff] using hs

end Rati.Learning
