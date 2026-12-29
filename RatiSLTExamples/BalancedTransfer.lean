/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePreference
import RatiSLTExamples.SignedTransfer

/-! # Identical magnitude evidence, different one-step decisions

The priors assign the same total mass to each sign and have the
same distribution of absolute reward. All orders of cancellation
occur under one observation law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {D L : ℝ → ℕ → Prop} {φ : ℕ → ℕ} {F G : ℝ → ℝ}
variable {r s : ℝ}
variable {N : ℝ → ℕ → Prop} {w : ℝ → ℝ}
open ScaleIdentity ProductModel

def latentGap (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool)
    (w : ℝ → ℝ) (i : ℕ) :=
  posteriorMean (weightedPrior volume w) ProductModel.unitInterval (immediateGap s)
    (slice (H.signalLikelihood X i ω))

theorem latentGap_eq (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool)
    (hw : Continuous w) (hn : ∀ x ∈ ProductModel.unitInterval, 0 ≤ w x) (i : ℕ) :
    H.latentGap X ω s w i = 4 * H.latentValue X ω w i := by
  rw [latentGap, latentValue, preference_eq hw hn]
  simp only [posteriorMean, immediateGap_eq, id_eq, mul_assoc, integral_const_mul, mul_div_assoc]

theorem mirrored_positive (m : ℕ) {x : ℝ} (hx : x ∈ ProductModel.unitInterval) :
    0 < mirror (balancedDensity m) x := by
  apply balanced_positive
  rw [ProductModel.unitInterval, mem_Icc] at hx ⊢
  constructor <;> linarith only [hx.1, hx.2]

theorem same_evidence (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (m i : ℕ) :
    let f := H.signalLikelihood X i ω
    let w := balancedDensity m
    latent f w = latent f 1 ∧ latent f (mirror w) = latent f 1 ∧
    ∀ g, Continuous g → (∀ x, g (-x) = g x) →
      H.latentReward X ω w g i = latentMean f g ∧
      H.latentReward X ω (mirror w) g i = latentMean f g := by
  intro f w
  have hc : Continuous f := continuous_likelihood _ _
  have hp : ∀ x, 0 < f x := likelihood_pos _ _
  have he := balanced_evidence hc hp m
  exact ⟨he.1, he.2, fun _ hg hh => balanced_payoffs hc hp m hg hh⟩

theorem opposite_actions (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (s : Bool) (m i : ℕ) :
    let w := balancedDensity m
    H.latentGap X ω s w i < 0 ∧
      H.latentGap X ω s (mirror w) i = -H.latentGap X ω s w i := by
  intro w
  have hc : Continuous (H.signalLikelihood X i ω) := continuous_likelihood _ _
  have hp : ∀ x, 0 < H.signalLikelihood X i ω x := likelihood_pos _ _
  have hw : Continuous w := balanced_continuous _
  have hm : Continuous (mirror w) := hw.comp continuous_neg
  rw [latentGap_eq H X ω s hw (fun _ hx => (balanced_positive m hx).le),
    latentGap_eq H X ω s hm (fun _ hx => (mirrored_positive m hx).le)]
  refine ⟨mul_neg_of_pos_of_neg (by norm_num) (balanced_negative hc hp m), ?_⟩
  change 4 * rewardMean (mirror w) (slice (H.signalLikelihood X i ω)) id = _
  rw [rewardMean_mirror_id hc hp, mul_neg]
  rfl

theorem Typical.transfer_scale (ht : H.Typical X ω) (m : ℕ) (s : Bool) :
    Tendsto (fun i => H.cancelledScale X ω m i * H.latentGap X ω s (balancedDensity m) i)
      atTop (𝓝 (-(4 / (m + 3 : ℝ)))) := by
  have hh := (ht.balanced_family m).const_mul 4
  rw [mul_neg, ← mul_div_assoc, mul_one] at hh
  refine hh.congr fun i => ?_
  rw [latentGap_eq _ _ _ _ (balanced_continuous m) (fun _ hx => (balanced_positive m hx).le),
    mul_left_comm]

open SingularLearningTheory ProbabilityTheory
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem adaptive_balance (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ (m : ℕ) (s : Bool),
      Tendsto (fun i => H.cancelledScale X ω m i * H.latentGap X ω s (balancedDensity m) i)
        atTop (𝓝 (-(4 / (m + 3 : ℝ)))) := by
  filter_upwards [hx.ae_typical hb] with _ ht hg using (ht hg).transfer_scale

theorem critical_balance (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ (m : ℕ) (s : Bool),
      Tendsto (fun i => criticalPlan.cancelledScale X ω m i *
        criticalPlan.latentGap X ω s (balancedDensity m) i) atTop (𝓝 (-(4 / (m + 3 : ℝ)))) := by
  filter_upwards [critical_origin hiid] with _ ht using ht.toTypical.transfer_scale

end Rati.SLT.DiscountProbe.ProbePlan
