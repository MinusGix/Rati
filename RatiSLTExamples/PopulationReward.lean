/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeatureRisk
import RatiSLT.PriorSeparation
import RatiSLT.SaturatingTests
import RatiSLTExamples.SaturatingPosterior

/-! # Identifying populations of rewards and discount errors

At every positive power, the family of action-record distributions
determines the joint distribution of the two response coefficients.
The prior can contain atoms, including the zero-product degeneracy.
This is a statement about laws of experiments across independently
sampled demonstrators, distinct from recovery on one action stream.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} {α : ℝ}
    {u : ℝ × ℝ → ℝ}
open LawFamily
variable {μ : Measure (ℝ × ℝ)}

/-- No separate compactness assumption on the parameters. -/
structure BoundedResponse (ν : Measure (ℝ × ℝ)) : Prop where
  nonneg : ∀ᵐ w ∂ν, 0 ≤ w.2
  bound : ∃ B, ∀ᵐ w ∂ν, |leading w| ≤ B ∧ |leading w * w.2| ≤ B

theorem BoundedResponse.add (hμ : BoundedResponse μ) (hν : BoundedResponse ν) :
    BoundedResponse (μ + ν) := by
  obtain ⟨C, hC⟩ := hμ.bound
  obtain ⟨D, hD⟩ := hν.bound
  exact ⟨ae_add_measure_iff.mpr ⟨hμ.nonneg, hν.nonneg⟩,
    max C D, ae_add_measure_iff.mpr
      ⟨hC.mono fun _ h => ⟨h.1.trans (le_max_left _ _), h.2.trans (le_max_left _ _)⟩,
        hD.mono fun _ h => ⟨h.1.trans (le_max_right _ _), h.2.trans (le_max_right _ _)⟩⟩⟩

theorem BoundedResponse.compact (h : BoundedResponse ν) :
    ∃ K, IsCompact K ∧ ∀ᵐ w ∂ν, coefficients w ∈ K := by
  obtain ⟨B, hb⟩ := h.bound
  refine ⟨_, isCompact_closedBall (0 : ℝ × ℝ) B, ?_⟩
  filter_upwards [hb] with w hw
  simpa only [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs,
    coefficients, max_le_iff] using hw

theorem BoundedResponse.separates (h : BoundedResponse ν) (ha : 0 < α) :
    ((model α).multipliers ν coefficients).SeparatesPoints := by
  obtain ⟨B, hb⟩ := h.bound
  have hd : Tendsto (fun n => decay α (n + 1)) atTop (𝓝 0) :=
    power_inputs ha coord (fun _ => false)
  have hz (n : ℕ) : decay α (n + 1) ∈ Ioc (0 : ℝ) 1 := by
    refine ⟨by unfold decay; positivity, (le_abs_self _).trans
      (abs_decay_le_one ha.le (Nat.succ_pos n))⟩
  exact separates_coefficients measurable_leading measurable_snd h.nonneg hb hd hz
    (fixed_means _ measurable_response)

/-- Canonical parameter pair. The entire zero-product class is sent
to the origin. -/
def representative (c : ℝ × ℝ) := (c.1 ^ 2 / c.2, c.2 / c.1)

theorem measurable_representative : Measurable representative := by
  unfold representative
  fun_prop

theorem representative_pair {w : ℝ × ℝ} (hp : leading w ≠ 0) :
    representative (coefficients w) = w := by
  have hy : w.2 ≠ 0 := right_ne_zero_of_mul hp
  apply Prod.ext
  · change leading w ^ 2 / (leading w * w.2) = w.1
    field_simp
    exact mul_comm _ _
  · exact mul_div_cancel_left₀ _ hp

theorem representative_reward {w : ℝ × ℝ} (hy : w.2 ≠ 0) :
    (representative (coefficients w)).1 = w.1 := by
  by_cases hx : w.1 = 0
  · simp [representative, coefficients, leading, hx]
  rw [representative_pair (mul_ne_zero hx hy)]

theorem representative_response (w : ℝ × ℝ) :
    response w = response (representative (coefficients w)) := by
  by_cases hp : leading w = 0
  · change w.1 * w.2 = 0 at hp
    ext z
    simp [representative, coefficients, leading, hp, response, curve]
  rw [representative_pair hp]

theorem row_coefficients (α : ℝ) (n : ℕ) (a : Row n) :
    ∃ r, Measurable r ∧ ∀ w, ((model α).rows n).law w a = r (coefficients w) := by
  refine ⟨_, (((model α).rows n).measurable a).comp measurable_representative, fun w => ?_⟩
  change ((powerPlan α).readout (response w)).law 1 n a =
    ((powerPlan α).readout (response (representative (coefficients w)))).law 1 n a
  rw [representative_response w]

theorem model_factors (α : ℝ) (ν : Measure (ℝ × ℝ)) : (model α).LawFactors ν coefficients := by
  intro n a
  obtain ⟨r, hr, he⟩ := row_coefficients α n a
  exact ⟨r, hr, .of_forall he⟩

variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

/-- Knowing all the prefix distributions is equivalent to knowing
the joint coefficient law, even above the fast decay threshold. -/
theorem population_iff (ha : 0 < α) (hμ : BoundedResponse μ) (hν : BoundedResponse ν) :
    (∀ n, ((model α).rows n).average μ = ((model α).rows n).average ν) ↔
      μ.map coefficients = ν.map coefficients := by
  obtain ⟨_, hK, hs⟩ := (hμ.add hν).compact
  exact ⟨(model α).prior_separation measurable_coefficients hK hs ((hμ.add hν).separates ha),
    (model α).equal_records_of_map measurable_coefficients (row_coefficients α)⟩

/-- With strictly positive amplitude, the population reward law is
identifiable even if the prior charges reward zero. -/
theorem population_reward (ha : 0 < α) (hμ : BoundedResponse μ) (hν : BoundedResponse ν)
    (hy : ∀ᵐ w ∂μ, w.2 ≠ 0) (hy' : ∀ᵐ w ∂ν, w.2 ≠ 0)
    (he : ∀ n, ((model α).rows n).average μ = ((model α).rows n).average ν) :
    μ.map Prod.fst = ν.map Prod.fst := by
  have h := congrArg (Measure.map (Prod.fst ∘ representative)) ((population_iff ha hμ hν).mp he)
  rw [Measure.map_map (measurable_fst.comp measurable_representative) measurable_coefficients,
    Measure.map_map (measurable_fst.comp measurable_representative) measurable_coefficients] at h
  exact (Measure.map_congr (hy.mono fun _ hw => (representative_reward hw).symm)).trans
    (h.trans (Measure.map_congr (hy'.mono fun _ hw => representative_reward hw)))

/-- Away from the axes, any two distinct populations are distinguished
by a finite experiment at every positive power. -/
theorem population_pair (ha : 0 < α) (hμ : BoundedResponse μ) (hν : BoundedResponse ν)
    (hp : ∀ᵐ w ∂μ, leading w ≠ 0) (hp' : ∀ᵐ w ∂ν, leading w ≠ 0) :
    (∀ n, ((model α).rows n).average μ = ((model α).rows n).average ν) ↔ μ = ν := by
  refine ⟨fun he => ?_, fun h => by subst ν; exact fun _ => rfl⟩
  have h := congrArg (Measure.map representative) ((population_iff ha hμ hν).mp he)
  rw [Measure.map_map measurable_representative measurable_coefficients,
    Measure.map_map measurable_representative measurable_coefficients] at h
  have h₁ : representative ∘ coefficients =ᵐ[μ] id :=
    hp.mono fun _ hw => representative_pair hw
  have h₂ : representative ∘ coefficients =ᵐ[ν] id :=
    hp'.mono fun _ hw => representative_pair hw
  rwa [Measure.map_congr h₁, Measure.map_congr h₂, Measure.map_id, Measure.map_id] at h

theorem finite_population_witness (ha : 0 < α) (hμ : BoundedResponse μ) (hν : BoundedResponse ν)
    (hp : ∀ᵐ w ∂μ, leading w ≠ 0) (hp' : ∀ᵐ w ∂ν, leading w ≠ 0)
    (hne : μ ≠ ν) :
    ∃ n, ∃ a : Row n, ((model α).rows n).average μ a ≠ ((model α).rows n).average ν a := by
  by_contra! h
  apply hne
  apply (population_pair ha hμ hν hp hp').mp
  intro n
  ext a
  exact h n a

end Rati.SLT.DiscountProbe.Saturating
