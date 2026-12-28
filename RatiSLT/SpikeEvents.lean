/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeCutoff

/-! # Uniform event estimates and exact constants for the mean cost -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S : Set W}
  {K g : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ} {l m u v a b B : ℝ}
variable {c r : ℝ}

section
variable {t c' C p M : ℝ} {D : Ω → ℝ} {L : Ω → W → ℝ}

theorem Experiment.event (h : Experiment P S K t c' C p M L D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hν : ν S ≠ ⊤) (hK : Measurable K)
    (A : Set W) (l : ℝ) :
    |(∫ ω, cost μ (ν.restrict A) S (L ω) ∂P) - sublevelVol (ν.restrict A) S K (cutoff l t)| ≤
      ∫ w in S, |density P μ S L w - keep K l t w| ∂ν := by
  have hν' : ν.restrict A S ≠ ⊤ := ne_top_of_le_ne_top hν (Measure.restrict_le_self S)
  have hi := h.integrable_density hS hμ hν
  have hj := keep_integrable hν hK l t
  rw [h.mean_eq hS hμ hν', ← keep_volume _ _ hK, Measure.restrict_restrict hS,
    ← integral_sub (hi.mono_set inter_subset_left) (hj.mono_set inter_subset_left)]
  refine le_trans ?_ (setIntegral_mono_set (s := S ∩ A) (f := fun w =>
    |density P μ S L w - keep K l t w|) (hi.sub hj).abs
    (ae_of_all _ fun _ => abs_nonneg _) (ae_of_all _ fun _ => @inter_subset_left W S A _))
  simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
    (μ := ν.restrict (S ∩ A)) (fun w => density P μ S L w - keep K l t w)

end

namespace Regular

/-- The error is uniform over all decision regions. Only the numerator
is restricted, so the data still update the full alternative prior. -/
theorem events (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hv : HasLLCOn (weightedPrior μ g) S K u v c) (hc : 0 < c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (hu : u ≤ l + r) :
    let ν := weightedPrior μ g
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ A : Set W,
      |(∫ ω, cost μ (ν.restrict A) S (F n ω) ∂P) -
        sublevelVol (ν.restrict A) S K (cutoff l (T n))| ≤
          E n * laplaceScale u (v + u) (T n) := by
  intro ν
  have hν : ν S ≠ ⊤ := weightedPrior_finite hS hμ fun w hw => (hb w hw).2.1
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  refine ⟨_, h.cutoff_l1 hm hv hc hl hS hμ hK h₀ hg hB hb hr hu, ?_⟩
  filter_upwards [he, h.grows.eventually (eventually_gt_atTop 1)] with n hn ht
  obtain ⟨D, hf⟩ := hn
  intro A
  rw [div_mul_cancel₀ _ (laplaceScale_pos ht).ne']
  exact hf.event hS hμ hν hK A l

theorem event_limit (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hv : HasLLCOn (weightedPrior μ g) S K u v c) (hc : 0 < c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (hu : u ≤ l + r)
    {A : ℕ → Set W} {z : ℝ}
    (ha : Tendsto (fun n => sublevelVol ((weightedPrior μ g).restrict (A n)) S K
      (cutoff l (T n)) / laplaceScale u (v + u) (T n)) atTop (𝓝 z)) :
    Tendsto (fun n => (∫ ω, cost μ ((weightedPrior μ g).restrict (A n)) S (F n ω) ∂P) /
      laplaceScale u (v + u) (T n)) atTop (𝓝 z) := by
  obtain ⟨E, hE, he⟩ := h.events hm hv hc hl hS hμ hK h₀ hg hB hb hr hu
  have hlo := ha.sub hE
  have hhi := ha.add hE
  rw [sub_zero] at hlo
  rw [add_zero] at hhi
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
  all_goals
    filter_upwards [he, h.grows.eventually (eventually_gt_atTop 1)] with n hn ht
    have hstep := hn (A n)
    rw [← div_le_iff₀ (laplaceScale_pos ht), ← abs_of_pos (laplaceScale_pos ht),
      ← abs_div, sub_div] at hstep
    obtain ⟨hl', hu'⟩ := abs_le.mp hstep
    linarith only [hl', hu']

/-- Integrating the cutoff gives the leading constant c l^u, with l
from the alternative prior and u from the decision-weighted volume. -/
theorem leading (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hv : HasLLCOn (weightedPrior μ g) S K u v c) (hc : 0 < c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (hu : u ≤ l + r) :
    Tendsto (fun n => (∫ ω, cost μ (weightedPrior μ g) S (F n ω) ∂P) /
      laplaceScale u (v + u) (T n)) atTop (𝓝 (c * l ^ u)) := by
  simpa only [Measure.restrict_univ] using
    h.event_limit hm hv hc hl hS hμ hK h₀ hg hB hb hr hu (A := fun _ => univ)
      (z := c * l ^ u) (by
        simp only [Measure.restrict_univ]
        exact (volume_limit hv hl).comp h.grows)

/-- The cost-weighted distribution of K divided by its cutoff.
The numerator counts only the indicated region. This is a ratio
of two means, with the same full posterior denominator in each. -/
theorem shape (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hv : HasLLCOn (weightedPrior μ g) S K u v c) (hc : 0 < c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (hu : u ≤ l + r)
    {x : ℝ} (hx : x ∈ Ioc (0 : ℝ) 1) :
    let ν := weightedPrior μ g
    Tendsto (fun n => (∫ ω, cost μ (ν.restrict {w | K w ≤ x * cutoff l (T n)}) S (F n ω) ∂P) /
      (∫ ω, cost μ ν S (F n ω) ∂P)) atTop (𝓝 (x ^ u)) := by
  intro ν
  let A (n : ℕ) := {w | K w ≤ x * cutoff l (T n)}
  have hx' := mul_pos hx.1 hl
  have hv' : Tendsto (fun n => sublevelVol (ν.restrict (A n)) S K
      (cutoff l (T n)) / laplaceScale u (v + u) (T n)) atTop (𝓝 (c * (x * l) ^ u)) := by
    refine ((volume_limit hv hx').comp h.grows).congr' ?_
    filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n ht
    have he : cutoff (x * l) (T n) = x * cutoff l (T n) := by unfold cutoff; ring
    have hle : A n ⊆ {w | K w ≤ cutoff l (T n)} := fun w hw =>
      (show K w ≤ x * cutoff l (T n) from hw).trans
        (he ▸ cutoff_mono ht (mul_le_of_le_one_left hl.le hx.2))
    simp only [Function.comp_apply, sublevelVol, Measure.restrict_apply
      (hS.inter (measurableSet_le hK measurable_const)), he, inter_assoc,
      inter_eq_right.mpr hle]
    rfl
  have hm' := h.leading hm hv hc hl hS hμ hK h₀ hg hB hb hr hu
  have he := (h.event_limit hm hv hc hl hS hμ hK h₀ hg hB hb hr hu hv').div hm'
    (mul_pos hc (Real.rpow_pos_of_pos hl _)).ne'
  rw [Real.mul_rpow hx.1.le hl.le, mul_left_comm, mul_div_cancel_right₀ _
    (mul_pos hc (Real.rpow_pos_of_pos hl _)).ne'] at he
  refine he.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n ht
  exact div_div_div_cancel_right₀ (laplaceScale_pos ht).ne' _ _

end Regular
end Rati.SLT.Spike
