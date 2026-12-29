/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AnchorCoordinates
import RatiSLT.CommonData
import RatiSLT.AnchorChannel

/-! # Fixed population priors whose predictions merge on short records

Suppose two populations agree through order k-1. In arbitrarily
small neighborhoods of them we can place two fixed priors. At
stages with fewer than k actions per person even the predictions
for the entire panel approach one another in total variation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
variable {a : Fin k → Signal} {s t : Fin k → ℝ}
open Metric
variable {l r : ℝ} {U : Set (Fin k → ℝ)} {π ρ : ProbabilityMeasure Population}

/-- The prior predictive distribution of the whole panel, with
the population drawn once for all the people at a stage. -/
def Schedule.predictive (S : Schedule) (i : ℕ) (π : ProbabilityMeasure Population) :=
  (S.family i).population π

def ShortMerge (S : Schedule) (k : ℕ) (π ρ : ProbabilityMeasure Population) : Prop :=
  ∀ ε > 0, ∀ᶠ i in atTop, S.m i < k →
    tvDist (S.predictive i π) (S.predictive i ρ) < ε

theorem ShortMerge.limit (h : ShortMerge S k π ρ) (hm : ∀ᶠ i in atTop, S.m i < k) :
    Tendsto (fun i => tvDist (S.predictive i π) (S.predictive i ρ)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h ε hε, hm] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (tvDist_nonneg _ _)]
  exact hi hi'

theorem weight_neighborhoods (a : Fin k → Signal) {V Z : Set Population}
    (hV : IsOpen V) (hZ : IsOpen Z) (hv : μ ∈ V) (hz : ν ∈ Z) :
    ∃ U : Set (Fin k → ℝ), IsOpen U ∧ volume U ≠ 0 ∧ volume U ≠ ∞ ∧
      (∀ t ∈ U, ∀ j, 0 < t j) ∧ MapsTo (withWeights a μ) U V ∧ MapsTo (withWeights a ν) U Z := by
  obtain ⟨b, h₁, h₂⟩ := (((anchored_tendsto a μ).eventually (hV.mem_nhds hv)).and
    ((anchored_tendsto a ν).eventually (hZ.mem_nhds hz))).exists
  let x := fun _ : Fin k => Real.exp b
  have hx (j) : 0 < x j := Real.exp_pos _
  have hw (ρ : Population) : withWeights a ρ x = anchored a ρ (fun _ => b) := by
    simp [withWeights, x]
  have ht : ∀ᶠ t in 𝓝 x, (∀ j, 0 < t j) ∧ withWeights a μ t ∈ V ∧ withWeights a ν t ∈ Z := by
    refine (eventually_all.mpr fun j =>
      (continuous_apply j).continuousAt.eventually (lt_mem_nhds (hx j))).and ?_
    exact ((continuousAt_withWeights a μ hx).eventually
      (show V ∈ 𝓝 (withWeights a μ x) by rw [hw]; exact hV.mem_nhds h₁)).and
        ((continuousAt_withWeights a ν hx).eventually
          (show Z ∈ 𝓝 (withWeights a ν x) by rw [hw]; exact hZ.mem_nhds h₂))
  obtain ⟨d, hd, hu⟩ := Metric.eventually_nhds_iff.mp ht
  exact ⟨ball x d, isOpen_ball, (measure_ball_pos _ _ hd).ne', measure_ball_ne_top,
    fun _ h => (hu h).1, fun _ h => (hu h).2.1, fun _ h => (hu h).2.2⟩

def weightPrior (a : Fin k → Signal) (μ : Population) (hp : volume U ≠ 0)
    (ht : volume U ≠ ∞) : ProbabilityMeasure Population :=
  let γ : ProbabilityMeasure (Fin k → ℝ) := ⟨cond volume U, Math.cond_probability hp ht⟩
  γ.map (withWeights a μ)

theorem weightPrior_mem (hU : MeasurableSet U) (hp : volume U ≠ 0)
    (ht : volume U ≠ ∞) {V : Set Population} (hv : MeasurableSet V)
    (h : MapsTo (withWeights a μ) U V) :
    ∀ᵐ w ∂(weightPrior a μ hp ht : Measure Population), w ∈ V :=
  (ae_map_iff (measurable_withWeights a μ).aemeasurable hv).mpr
    ((Math.cond_mem hU hp ht).mono fun _ hw => h hw)

theorem weightPrior_diffuse (hk : 0 < k) (ha : Function.Injective a)
    (hz : ∀ j, (μ : Measure Signal) {a j} = 0)
    (hU : MeasurableSet U) (hp : volume U ≠ 0) (ht : volume U ≠ ∞)
    (hu : ∀ t ∈ U, ∀ j, 0 < t j) :
    NullSingletonClass (weightPrior a μ hp ht : Measure Population) := by
  have : NeZero k := ⟨hk.ne'⟩
  exact Math.cond_map_diffuse hU (measurable_withWeights a μ)
    ((withWeights_injOn ha hz).mono fun _ h => hu _ h)

theorem MatchBelow.weight_priors (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    (ha : Function.Injective a) (hU : IsOpen U) (hp : volume U ≠ 0) (ht : volume U ≠ ∞)
    (hu : ∀ t ∈ U, ∀ j, 0 < t j) :
    ShortMerge S k (weightPrior a μ hp ht) (weightPrior a ν hp ht) := by
  obtain ⟨c, hc, he⟩ := h.weight_shift hk hs ha
  refine translated_limit (P := S.family) (short := fun i => S.m i < k) hU hp ht
    (measurable_withWeights a μ) (measurable_withWeights a ν) rfl rfl hc ?_
  filter_upwards [he] with i hi hm t ht ht'
  have heq := hi (fun j => Real.log (t j)) (fun j => Real.log ((t + c i) j)) (fun j => by
    rw [Real.exp_log (hu _ ht' j), Real.exp_log (hu _ ht j)]
    rfl) _ hm
  exact congrArg (fun p => ProbDist.iid p (S.N i)) heq

/-- For every record length, the priors have no more predictive
separation than the two original populations. -/
theorem weightPrior_tv (S : Schedule) (a : Fin k → Signal) (μ ν : Population)
    (hp : volume U ≠ 0) (ht : volume U ≠ ∞) (i : ℕ) :
    tvDist (S.predictive i (weightPrior a μ hp ht)) (S.predictive i (weightPrior a ν hp ht)) ≤
      tvDist (S.experiments i μ) (S.experiments i ν) := by
  have := Math.cond_probability hp ht
  refine (S.family i).predictive_tv_le (μ := cond volume U) (measurable_withWeights a μ)
    (measurable_withWeights a ν) rfl rfl fun t => ?_
  exact (records (S.m i) (S.d i)).anchored_tv a (fun j => Real.log (t j)) μ ν (S.N i)

/-- The neighborhoods are arbitrary. Both priors can be chosen
atomless, and they are fixed across all sample sizes. -/
theorem MatchBelow.local_priors (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    {V Z : Set Population} (hV : IsOpen V) (hZ : IsOpen Z) (hv : μ ∈ V) (hz : ν ∈ Z) :
    ∃ π ρ : ProbabilityMeasure Population,
      NullSingletonClass (π : Measure Population) ∧ NullSingletonClass (ρ : Measure Population) ∧
      (∀ᵐ w ∂(π : Measure Population), w ∈ V) ∧ (∀ᵐ w ∂(ρ : Measure Population), w ∈ Z) ∧
      ShortMerge S k π ρ ∧ ∀ i, tvDist (S.predictive i π) (S.predictive i ρ) ≤
        tvDist (S.experiments i μ) (S.experiments i ν) := by
  obtain ⟨a, ha, hz₁, hz₂⟩ := fresh_anchors k μ ν
  obtain ⟨U, hU, hp, ht, hu, hv', hz'⟩ := weight_neighborhoods a hV hZ hv hz
  exact ⟨_, _, weightPrior_diffuse hk ha hz₁ hU.measurableSet hp ht hu,
    weightPrior_diffuse hk ha hz₂ hU.measurableSet hp ht hu,
    weightPrior_mem hU.measurableSet hp ht hV.measurableSet hv',
    weightPrior_mem hU.measurableSet hp ht hZ.measurableSet hz',
    h.weight_priors hk hs ha hU hp ht hu, weightPrior_tv S a μ ν hp ht⟩

end Rati.SLT.DiscountProbe.FreshPanel
