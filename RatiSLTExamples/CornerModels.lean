/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerRates
import RatiSLTExamples.SignalAverages

/-!
# Evidence and decisions at maximal signals with a speed floor

The direct and product models both learn the signal at the ordinary
noise scale. Their evidence ratio, and the cost gaps, now use this
scale as well. The argument also allows an atom at the true speed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence ProbeRates Asymptotics

variable {U : Type*} [MeasurableSpace U]

structure SignalAtNoise (μ : Measure U) (f : U → ℝ) (ν : Measure ℝ)
    (x b : ℝ) (r : ℕ → ℝ) : Prop where
  evidence : HasLogRate (truth (path x b)) (evidenceAt (μ.prod ν) (path x b) (curve f)) r
  signal : HasLogRate (truth (path x b)) (signalMSE μ f ν x) (fun n => noise b n ^ 2)
  mean : (fun n => (truth (path x b) n).expect (signalMSE μ f ν x n)) =Θ[atTop]
    (fun n => noise b n ^ 2)
  endpoint : |x| = 1 → ∀ g, EndpointCost g →
    ResidualRate x b (noise b) (report (μ.prod ν) (curve f) (fun w => g (f w.1)))

variable {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure ℝ}
  {x b : ℝ} {k q : ℕ} {f : U → ℝ} {M : ℝ → ℝ} {T : ℕ → Set (U × ℝ)}

theorem signal_at_noise [IsFiniteMeasure ν] (hf : SignalMass μ f x k)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hs : ∀ᵐ α ∂ν, constrained x b α) (ht : inwardRegion f x b T)
    {r : ℕ → ℝ} (h : LocalRates (μ.prod ν) (path x b) (curve f) (pair b)
      (fun n => 10 * info b n) (discrepancy f x b) T r) :
    SignalAtNoise μ f ν x b r := by
  have hl := constrained_signal_bounds hf hx hx' hb hs ht
  obtain ⟨hr,hm⟩ := h.risk hl
  refine ⟨h.evidence,hr,hm,fun he g hg => ?_⟩
  have hi := endpoint_of_signal hf hg he hb
    ((eventually_valid hb).mono fun _ h => h.noise_pos) hl
  have hu : ∃ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ w ∂(μ.prod ν).restrict (T n),
      d * noise b n ≤ 1 - |f w.1| := by
    refine ⟨1/2,by norm_num,?_⟩
    filter_upwards [eventually_valid hb,ht] with n hn ht'
    filter_upwards [ae_restrict_mem ht'.1] with w hw
    simpa only [he] using (hn.inward_bounds hx (ht'.2 hw).1).1
  obtain ⟨hl',hm'⟩ := h.complement (g := fun w => g (f w.1)) (hi hu)
  exact ⟨hl',hm'⟩

def BothAtNoise (ν : Measure ℝ) (x b : ℝ) (M : ℝ → ℝ) :=
  SignalAtNoise flat id ν x b (cornerScale b 0 M) ∧
  SignalAtNoise cube productSignal ν x b (cornerScale b (productOrder x) M)

variable [IsProbabilityMeasure ν]

theorem BothAtNoise.factor (h : BothAtNoise ν x b M) :
    HasLogRate (truth (path x b)) (fullFactor ν) (fun n => noise b n ^ productOrder x) := by
  have hd := h.1.evidence
  refine ((h.2.evidence.div hd).const_mul (by norm_num : (0 : ℝ) < 1/2)).congr
    (Eventually.of_forall fun _ a => (pairFactor_eq _ a).symm) ?_
  obtain ⟨_,_,he⟩ := hd
  filter_upwards [he] with n hn
  rw [div_eq_iff hn.1.ne']
  unfold cornerScale
  ring

theorem BothAtNoise.decisions (h : BothAtNoise ν x b M) (hx : |x| = 1) :
    ResidualRate x b (noise b) (fullDirect ν) ∧
      ResidualRate x b (noise b) (fullLatent ν) := by
  have he : fullLatent ν = report (cube.prod ν) (curve productSignal)
      (fun w => ProductDecision.cost (productSignal w.1)) :=
    funext fun _ => funext fun a => latent_report a
  have hd : fullDirect ν = report (flat.prod ν) (curve id) (fun w => (id w.1)^2) := rfl
  rw [he,hd]
  exact ⟨h.1.endpoint hx _ square_endpoint,h.2.endpoint hx _ product_endpoint⟩

variable (hν : FasterMass ν b q M) (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2))
  (ha : ∀ᵐ α ∂ν, b ≤ α)

include hν hx hb ha

theorem corner_both :
    SharpRates flat id ν x b (cornerScale b 0 M) (noise b) (cornerWidth b) ∧
      SharpRates cube productSignal ν x b (cornerScale b 1 M) (noise b) (cornerWidth b) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  have hx' := abs_pos.mp (zero_lt_one.trans_eq hx.symm)
  have hs : ∀ᵐ α ∂ν, constrained x b α := ha.mono fun _ h => Or.inr ⟨hx,h⟩
  have hf : SignalMass cube productSignal x 1 := by
    simpa [productOrder,hx] using latent_mass hx.le hx'
  exact ⟨corner_rates (direct_mass hx.le) hν hx.le hx' hb hs,corner_rates hf hν hx.le hx' hb hs⟩

theorem corner_models : BothAtNoise ν x b M := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  have hx' := abs_pos.mp (zero_lt_one.trans_eq hx.symm)
  have hs : ∀ᵐ α ∂ν, constrained x b α := ha.mono fun _ h => Or.inr ⟨hx,h⟩
  have H {V : Type} [MeasurableSpace V] {m : Measure V} [IsFiniteMeasure m]
      {z : V → ℝ} {d : ℕ} (hz : SignalMass m z x d) :=
    signal_at_noise hz hx.le hx' hb hs (rectangle_region hz.measurable x hb)
      (corner_local hz hν hx.le hx' hb hs)
  exact ⟨H (direct_mass hx.le),H (latent_mass hx.le hx')⟩

theorem corner_factor : HasLogRate (truth (path x b)) (fullFactor ν) (noise b) := by
  simpa only [show productOrder x = 1 by simp [productOrder,hx],pow_one] using
    (corner_models hν hx hb ha).factor

theorem corner_average (ρ : Weight) (hρ : ∀ n a, 0 ≤ ρ n a) :
    ResidualRate x b (noise b) (fun n a => ProductModel.rewardCost (ρ n a) 2
      (fullLikelihood ν a)) := by
  obtain ⟨hd,hl⟩ := (corner_models hν hx hb ha).decisions hx
  exact hd.average hl ρ hρ

end Rati.SLT.DiscountProbe.Ages.SpeedBand
