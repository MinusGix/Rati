/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EstimableFeatures
import RatiSLT.MomentDegree
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # Which decisions can a fresh panel inform consistently?

For growing record length, the consistently estimable continuous
targets are precisely the functions of the available population
moments. Equality of all moments determines the whole population.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {D : Type*} [MetricSpace D]
    {F : Population → D} {R : Rule S.Data D}
open MeasureTheory.LevyProkhorov

theorem moment_zero (μ : Population) : moment 0 μ = 1 := by
  simp [moment, populationMean, power]

private theorem polynomial_mean (p : Polynomial ℝ) (μ : Population) :
    (∫ x, p.eval x.val ∂(μ : Measure Signal)) =
      ∑ j ∈ Finset.range (p.natDegree + 1), p.coeff j * moment j μ := by
  simp_rw [Polynomial.eval_eq_sum_range]
  rw [integral_finsetSum _ (f := fun j (x : Signal) => p.coeff j * x.val ^ j)
    (fun j _ => (power_integrable j μ).const_mul _)]
  simp_rw [integral_const_mul]
  rfl

/-- For signals on the closed unit interval centered at zero,
the entire sequence of moments determines the population law. -/
theorem population_ext (h : ∀ j, moment j μ = moment j ν) : μ = ν := by
  apply ProbabilityMeasure.toMeasure_injective
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  by_contra hn
  let δ := |populationMean f μ - populationMean f ν|
  have hd : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hn)
  obtain ⟨p, hp⟩ := exists_polynomial_near_continuousMap (-1) 1 f.toContinuousMap
    (δ / 4) (by positivity)
  let q := fun x : Signal => p.eval x.val
  have hh (x : Signal) : ‖q x - f x‖ ≤ δ / 4 :=
    (ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn _ - f.toContinuousMap) x).trans hp.le
  have he (ρ : Population) : |populationMean q ρ - populationMean f ρ| ≤ δ / 4 := by
    have hq : Continuous q := p.continuous.comp continuous_subtype_val
    rw [populationMean, populationMean, ← integral_sub
      (hq.integrable_of_hasCompactSupport (.of_compactSpace _)) (f.integrable _),
      ← Real.norm_eq_abs]
    simpa only [probReal_univ, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (ρ : Measure Signal)) (.of_forall hh)
  have heq : populationMean q μ = populationMean q ν := by
    simp only [q, populationMean, polynomial_mean, h]
  have h₁ := he μ
  have h₂ := he ν
  rw [abs_le] at h₁ h₂
  have ht : |populationMean f μ - populationMean f ν| ≤ δ / 2 := by
    rw [abs_le]
    constructor <;> linarith
  exact (half_lt_self hd).not_ge ht

/-- The list of estimable orders depends on the schedule. The
zeroth moment is always one and carries no information. -/
def Determined (S : Schedule) (F : Population → D) : Prop :=
  ∀ μ ν, (∀ j, 0 < j → Enough S j → moment j μ = moment j ν) → F μ = F ν

theorem determined_of_consistent (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 0 < S.m i)
    (hf : Continuous F) (hc : Consistent S.experiments F R) : Determined S F := by
  intro μ ν h
  by_contra hn
  have hx : ∃ j, moment j μ ≠ moment j ν :=
    by_contra fun he => hn (congrArg F (population_ext
      (fun j => by_contra fun h => he ⟨j, h⟩)))
  have hk : 0 < Nat.find hx := Nat.pos_of_ne_zero fun hz => Nat.find_spec hx
    (by rw [hz, moment_zero, moment_zero])
  have ha : MatchBelow (Nat.find hx) μ ν := fun j hj => not_not.mp (Nat.find_min hx hj)
  exact Nat.find_spec hx (h _ hk (necessary hs hm hc hf ha hn))

theorem Determined.estimable (h : Determined S F) (hs : Vanishing S)
    (hm : Tendsto S.m atTop atTop) (hf : Continuous F) :
    Estimable S.experiments F := by
  let I := {j : ℕ // 0 < j ∧ Enough S j}
  have : Nonempty Population := ⟨neutral⟩
  refine Estimable.of_tests (g := fun j : I => moment j.val)
    (fun j => continuous_moment _) (fun j => estimable_moment hs j.property.1
      (hm.eventually (eventually_ge_atTop _)) j.property.2) hf ?_
  exact fun μ ν he => h μ ν fun j hj h' => he ⟨j, hj, h'⟩

theorem estimable_iff (hs : Vanishing S) (hm : Tendsto S.m atTop atTop)
    (hf : Continuous F) :
    Estimable S.experiments F ↔ Determined S F :=
  ⟨fun ⟨_, hu⟩ => determined_of_consistent hs (hm.eventually (eventually_gt_atTop 0))
    hf hu.consistent, fun h => h.estimable hs hm hf⟩

theorem consistent_iff (hs : Vanishing S) (hm : Tendsto S.m atTop atTop)
    (hf : Continuous F) :
    (∃ R, Consistent S.experiments F R) ↔ Determined S F := by
  refine ⟨fun ⟨_, h⟩ => determined_of_consistent hs
    (hm.eventually (eventually_gt_atTop 0)) hf h, fun h => ?_⟩
  obtain ⟨_, hu⟩ := h.estimable hs hm hf
  exact ⟨_, hu.consistent⟩

omit [MetricSpace D] in
theorem determined_iff {l : ℕ} (hlo : ∀ j, 0 < j → j < l → Enough S j)
    (hhi : ¬ Enough S l) : Determined S F ↔
      ∀ μ ν, MatchBelow l μ ν → F μ = F ν := by
  constructor
  · intro h μ ν he
    exact h μ ν fun j _ hj => he j (lt_of_not_ge fun hle => hhi (hj.lower hle))
  intro h μ ν he
  apply h μ ν
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · rw [moment_zero, moment_zero]
  exact he j hp (hlo _ hp hj)

theorem mean_iff (hs : Vanishing S) (hm : Tendsto S.m atTop atTop)
    (hlo : ∀ j, 0 < j → j < k → Enough S j) (hhi : ¬ Enough S k)
    {g : Signal → ℝ} (hg : Continuous g) :
    Estimable S.experiments (populationMean g) ↔ Below k g := by
  rw [estimable_iff hs hm (continuous_populationMean hg),
    determined_iff hlo hhi, below_iff k hg]

/-- Weak recovery of the entire population is possible precisely
when every positive order is available. -/
theorem full_law_iff (hs : Vanishing S) (hm : Tendsto S.m atTop atTop) :
    Estimable S.experiments (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      ∀ j, 0 < j → Enough S j := by
  rw [estimable_iff hs hm probabilityMeasureHomeomorph.continuous]
  constructor
  · intro h j hj
    obtain ⟨μ, ν, he, hn⟩ := moment_pair hj
    by_contra hx
    have heq := h μ ν fun l _ hl => he l (lt_of_not_ge fun hle => hx (hl.lower hle))
    exact hn (congrArg (moment j) (probabilityMeasureHomeomorph.injective heq))
  intro h μ ν he
  apply congrArg
  apply population_ext
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  exact he j hj (h j hj)

theorem enough_iff (S : Schedule) (k : ℕ) :
    Enough S k ↔ Tendsto S.N atTop atTop ∧
      Tendsto (fun i => (S.N i : ℝ) * info (S.m i) (S.d i) ^ k) atTop atTop := by
  constructor
  · intro h
    refine ⟨h.people, tendsto_atTop_mono (fun i => ?_) h⟩
    have hp : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (le_min zero_le_one hp) (min_le_right _ _) k) (by positivity)
  rintro ⟨hN, h⟩
  have ht := (tendsto_natCast_atTop_atTop (R := ℝ)).comp hN
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [ht.eventually (eventually_ge_atTop b), h.eventually (eventually_ge_atTop b)]
    with i hi hi'
  unfold effective
  rcases le_total 1 (info (S.m i) (S.d i)) with hu | hu
  · rw [min_eq_left hu, one_pow, mul_one]
    exact hi
  rw [min_eq_right hu]
  exact hi'

end Rati.SLT.DiscountProbe.FreshPanel
