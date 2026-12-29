/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BayesConsistency
import Rati.Learning.AlmostEstimation

/-! # Bayes consistency and identification on a set of prior probability one

Consider continuous features which are uniformly estimable. Assume
that any two truths with the same features have data laws with an
overlap bounded below, where the bound may depend on the pair.
Then a bounded measurable answer can be learned under a given prior
exactly when the features determine it off a single prior-null set.
Failure leaves a positive lower bound at every sample size.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {π : Measure W} [IsProbabilityMeasure π]
    {g : W → ℝ} {I : Type*} {f : I → W → ℝ}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}

/-- Extract a single sequence converging pointwise almost everywhere
when nonnegative integrals can be made arbitrarily small. -/
theorem ae_sequence_of_small_integrals {r : ℕ → W → ℝ}
    (hn : ∀ i w, 0 ≤ r i w) (hi : ∀ i, Integrable (r i) π)
    (h : ∀ ε > 0, ∃ n, (∫ w, r n w ∂π) < ε) :
    ∃ u : ℕ → ℕ, ∀ᵐ w ∂π, Tendsto (fun n => r (u n) w) atTop (𝓝 0) := by
  choose v hv using fun i : ℕ => h (1 / ((i : ℝ) + 1)) (by positivity)
  have ht : Tendsto (fun i => ∫ w, r (v i) w ∂π) atTop (𝓝 0) :=
    squeeze_zero (fun i => integral_nonneg (hn _)) (fun i => (hv i).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hu : TendstoInMeasure π (r ∘ v) atTop 0 := by
    refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
    have he := ht.div_const ε
    rw [zero_div] at he
    refine squeeze_zero (fun _ => measureReal_nonneg) (fun i => ?_) he
    simp only [Function.comp_apply, Pi.zero_apply, sub_zero, Real.norm_of_nonneg (hn _ _)]
    rw [le_div_iff₀ hε, mul_comm]
    exact mul_meas_ge_le_integral_of_nonneg (.of_forall (hn _)) (hi _) ε
  obtain ⟨u, _, ha⟩ := hu.exists_seq_tendsto_ae
  exact ⟨v ∘ u, ha⟩

/-- Arbitrarily small Bayes risk implies simultaneous convergence
of conditional risks along one sequence on a set of full prior mass. -/
theorem ae_risk_subsequence (hg : BoundedReport g)
    (h : ∀ ε > 0, ∃ n, (P n).bayesLoss π g < ε) :
    ∃ u : ℕ → ℕ, ∀ᵐ w ∂π, Tendsto
      (fun n => (P (u n)).riskAt g ((P (u n)).posterior π g) w) atTop (𝓝 0) := by
  refine ae_sequence_of_small_integrals (π := π)
    (r := fun i => (P i).riskAt g ((P i).posterior π g)) (fun i => (P i).riskAt_nonneg _ _)
    (fun i => (P i).riskAt_integrable hg _) ?_
  intro ε hε
  obtain ⟨n, hn⟩ := h ε hε
  refine ⟨n, ?_⟩
  rwa [bayesLoss, squareLoss_eq] at hn

/-- Positive overlap within each feature fiber forbids a common
sequence of successful estimates at two truths with different answers. -/
def OverlapWithin (P : ∀ i, LawFamily W (A i)) (f : I → W → ℝ) : Prop :=
  ∀ x y, (∀ j, f j x = f j y) → ∃ c > 0, ∀ n,
    c ≤ 1 - tvDist ((P n).law x) ((P n).law y)

theorem OverlapWithin.determined (ho : OverlapWithin P f) (hg : BoundedReport g)
    (h : ∀ ε > 0, ∃ n, (P n).bayesLoss π g < ε) : AEDetermined π f g := by
  obtain ⟨u, hu⟩ := ae_risk_subsequence hg h
  obtain ⟨s, hs, hm, hz⟩ := exists_measurable_superset_of_null (ae_iff.mp hu)
  refine ⟨sᶜ, hm.compl, by rwa [compl_compl], ?_⟩
  intro x hx y hy he
  by_contra hn
  obtain ⟨c, hc, h'⟩ := ho x y he
  have hp : 0 < (g x - g y) ^ 2 / 4 * c :=
    mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hn)) (by norm_num)) hc
  have ht (w) (hw : w ∈ sᶜ) : Tendsto
      (fun n => (P (u n)).riskAt g ((P (u n)).posterior π g) w) atTop (𝓝 0) :=
    by_contra fun hw' => hw (hs hw')
  obtain ⟨n, hx', hy'⟩ := (((ht x hx).eventually (gt_mem_nhds hp)).and
    ((ht y hy).eventually (gt_mem_nhds hp))).exists
  exact (max_lt hx' hy').not_ge ((mul_le_mul_of_nonneg_left (h' (u n))
    (by positivity : 0 ≤ (g x - g y)^2 / 4)).trans (two_point_square_loss _ _ _ _ _))

theorem OverlapWithin.floor (ho : OverlapWithin P f) (hg : BoundedReport g)
    (hn : ¬ AEDetermined π f g) :
    ∃ c > 0, ∀ n, c ≤ (P n).bayesLoss π g := by
  by_contra! h
  exact hn (ho.determined hg h)

variable [TopologicalSpace W] [T2Space W] [OpensMeasurableSpace (W × ℝ)]
    [(π.map (fun x => (x, g x))).InnerRegularCompactLTTop]

theorem risk_of_determined (hg : BoundedReport g)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun i => (P i).law) (f j))
    (h : AEDetermined π f g) : VanishingRisk P π g := by
  obtain ⟨_, ha⟩ := h.consistent hf he hg.measurable
  exact vanishingRisk_of_ae hg ha

theorem vanishingRisk_iff_determined (ho : OverlapWithin P f) (hg : BoundedReport g)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable (fun i => (P i).law) (f j)) :
    VanishingRisk P π g ↔ AEDetermined π f g :=
  ⟨fun h => ho.determined hg fun _ hε => (h.eventually (gt_mem_nhds hε)).exists,
    risk_of_determined hg hf he⟩

end Rati.SLT.LawFamily
