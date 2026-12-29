/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EstimableFeatures
import Rati.Math.CompactExhaustion

/-! # Estimation at almost every parameter

Uniformly estimable continuous features can recover a measurable
answer determined by them on a common set of prior probability one.
Apply compact recovery to pieces of the graph of the answer. This
allows a discontinuous answer and avoids assuming that a decoder
from the feature space is already given.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set MeasureTheory
open scoped ENNReal Topology

variable {Θ D I : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {P : Sequence Θ A} {F : Θ → D} {f : I → Θ → ℝ}

/-- A diagonal choice of precisions for a sequence of eventual guarantees. -/
theorem slow_selection {G : ℕ → ℕ → Prop} (h : ∀ j, ∀ᶠ n in atTop, G n j) :
    ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧ ∀ᶠ n in atTop, G n (u n) := by
  classical
  refine ⟨fun n => Nat.findGreatest (G n) n, tendsto_atTop.mpr fun j => ?_, ?_⟩
  · filter_upwards [eventually_ge_atTop j, h j] with n hn hn' using Nat.le_findGreatest hn hn'
  filter_upwards [h 0] with n hn using Nat.findGreatest_spec (Nat.zero_le n) hn

section
variable [TopologicalSpace Θ] [MetricSpace D] [Nonempty D]

/-- Uniform estimation on a compact relation between truth and answer. -/
theorem graph_rule {K : Set (Θ × D)} (hk : IsCompact K)
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable P (f j))
    (h : ∀ x ∈ K, ∀ y ∈ K, (∀ j, f j x.1 = f j y.1) → x.2 = y.2) :
    ∃ R : Rule A D, ∀ ε > 0, ∀ δ > 0, ∀ᶠ i in atTop, ∀ z ∈ K,
      (P i z.1).chance (fun w => ε ≤ dist (R i w) z.2) ≤ δ := by
  rcases K.eq_empty_or_nonempty with rfl | hn
  · inhabit D
    exact ⟨fun _ _ => default, fun _ _ _ _ => .of_forall fun _ _ h => h.elim⟩
  have : Nonempty K := hn.to_subtype
  have : CompactSpace K := isCompact_iff_compactSpace.mp hk
  let Q : Sequence K A := fun n z => P n z.val.1
  have hu (j) : Estimable Q (fun z => f j z.val.1) := by
    obtain ⟨R, hR⟩ := he j
    exact ⟨R, fun ε hε δ hδ => (hR ε hε δ hδ).mono fun i hi z => hi z.val.1⟩
  obtain ⟨R, hR⟩ := Estimable.of_tests
    (fun j => (hf j).comp continuous_subtype_val.fst) hu continuous_subtype_val.snd
    (fun x y => h x x.property y y.property)
  exact ⟨R, fun ε hε δ hδ => (hR ε hε δ hδ).mono fun i hi z hz => hi ⟨z, hz⟩⟩

/-- Graph pieces may vary with the required precision. Every
parameter whose graph point eventually belongs is learned. -/
theorem graph_sequence {K : ℕ → Set (Θ × D)} (hk : ∀ j, IsCompact (K j))
    (hf : ∀ j, Continuous (f j)) (he : ∀ j, Estimable P (f j))
    (h : ∀ n, ∀ x ∈ K n, ∀ y ∈ K n, (∀ j, f j x.1 = f j y.1) → x.2 = y.2) :
    ∃ R : Rule A D, ∀ z : Θ × D, (∀ᶠ n in atTop, z ∈ K n) →
      ∀ ε > 0, Tendsto (fun i => (P i z.1).chance (fun w => ε ≤ dist (R i w) z.2))
        atTop (𝓝 0) := by
  choose R hR using fun n => graph_rule (hk n) hf he (h n)
  let r (j : ℕ) := 1 / ((j : ℝ) + 1)
  have hp (j) : 0 < r j := by unfold r; positivity
  obtain ⟨u, hu, h'⟩ := slow_selection (fun j => hR j _ (hp j) _ (hp j))
  refine ⟨fun i => R (u i) i, fun z hz ε hε => ?_⟩
  have ht : Tendsto (fun i => r (u i)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat.comp hu
  refine squeeze_zero' (.of_forall fun _ => ProbDist.chance_nonneg _ _) ?_ ht
  filter_upwards [h', hu.eventually hz, ht.eventually (gt_mem_nhds hε)] with i hi hi' hr
  exact (ProbDist.chance_mono _ (fun _ ha => hr.le.trans ha)).trans (hi z hi')
end

variable [MeasurableSpace Θ] {π : Measure Θ}

/-- One common set of probability one is required. Excluding
a null set of pairs from the product measure would be weaker. -/
def AEDetermined (π : Measure Θ) (f : I → Θ → ℝ) (F : Θ → D) : Prop :=
  ∃ s : Set Θ, MeasurableSet s ∧ π sᶜ = 0 ∧
    ∀ x ∈ s, ∀ y ∈ s, (∀ j, f j x = f j y) → F x = F y

variable [TopologicalSpace Θ] [T2Space Θ] [MeasurableSpace D] [MetricSpace D] [Nonempty D]
    [MeasurableEq D] [OpensMeasurableSpace (Θ × D)] [IsFiniteMeasure π]

omit [Nonempty D] in
/-- Compact pieces of a measurable graph over a common set of full
mass. Almost every graph point belongs to all sufficiently late pieces. -/
theorem graph_exhaustion [(π.map (fun x => (x, F x))).InnerRegularCompactLTTop]
    (hm : Measurable F) {s : Set Θ} (hs : MeasurableSet s) (hs' : π sᶜ = 0) :
    ∃ K : ℕ → Set (Θ × D), (∀ j, IsCompact (K j)) ∧
      (∀ j, ∀ z ∈ K j, z.1 ∈ s ∧ z.2 = F z.1) ∧
      ∀ᵐ x ∂π, ∀ᶠ j in atTop, (x, F x) ∈ K j := by
  let m (x : Θ) := (x, F x)
  let T := {z : Θ × D | z.1 ∈ s ∧ z.2 = F z.1}
  have ht : MeasurableSet T := (measurable_fst hs).inter
    (measurableSet_eq_fun measurable_snd (hm.comp measurable_fst))
  have hx : Measurable m := measurable_id.prodMk hm
  obtain ⟨K, hk, he'⟩ := Math.compact_exhaustion (π.map m) ht (measure_ne_top _ _)
  have ha : ∀ᵐ x ∂π, x ∈ s := ae_iff.mpr hs'
  refine ⟨K, fun j => (hk j).2, fun j _ h => (hk j).1 h, ?_⟩
  filter_upwards [ha, ae_of_ae_map hx.aemeasurable he'] with x hxs hx'
  exact hx' ⟨hxs, rfl⟩

theorem AEDetermined.consistent
    [(π.map (fun x => (x, F x))).InnerRegularCompactLTTop]
    (h : AEDetermined π f F) (hf : ∀ j, Continuous (f j))
    (he : ∀ j, Estimable P (f j)) (hm : Measurable F) :
    ∃ R : Rule A D, ∀ᵐ x ∂π, ∀ ε > 0, Tendsto (fun i => error P F R i x ε) atTop (𝓝 0) := by
  obtain ⟨s, hs, hs', h⟩ := h
  obtain ⟨K, hk, hz, ha⟩ := graph_exhaustion hm hs hs'
  obtain ⟨R, hr⟩ := graph_sequence hk hf he (by
    intro n x hx y hy hw
    obtain ⟨hx₁, hx₂⟩ := hz n x hx
    obtain ⟨hy₁, hy₂⟩ := hz n y hy
    exact hx₂.trans ((h x.1 hx₁ y.1 hy₁ hw).trans hy₂.symm))
  exact ⟨R, ha.mono fun x hx => hr (x, F x) hx⟩

end Rati.Learning.Experiments
