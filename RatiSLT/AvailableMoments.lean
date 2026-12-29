/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EstimableFeatures
import RatiSLT.MomentDegree
import RatiSLT.ShortRecords
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! # The exact decision criterion for arbitrary fresh panels

A positive moment order needs both enough actions on one person
and enough effective observations across people. Neither the
number of actions nor the number of people needs to be monotone.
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

/-- The two independent conditions on a positive order k. -/
def Available (S : Schedule) (k : ℕ) : Prop :=
  (∀ᶠ i in atTop, k ≤ S.m i) ∧ Enough S k

theorem Available.lower (ha : Available S k) (hj : j ≤ k) : Available S j :=
  ⟨ha.1.mono fun _ h => hj.trans h, ha.2.lower hj⟩

theorem available_of_consistent (hs : Vanishing S) (hc : Consistent S.experiments F R)
    (hf : Continuous F) (hk : 0 < k) (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) :
    Available S k := by
  have hm := record_length hs hc hf ha h
  exact ⟨hm, necessary hs (hm.mono fun _ hi => hk.trans_le hi) hc hf ha h⟩

theorem available_iff_consistent_moment (hs : Vanishing S) (hk : 0 < k) :
    Available S k ↔ ∃ R, Consistent S.experiments (moment k) R := by
  refine ⟨fun h => (moment_iff hs hk h.1).mpr h.2, ?_⟩
  rintro ⟨_, hc⟩
  obtain ⟨μ, ν, ha, h⟩ := moment_pair hk
  exact available_of_consistent hs hc (continuous_moment k) hk ha h

theorem available_iff_estimable_moment (hs : Vanishing S) (hk : 0 < k) :
    Available S k ↔ Estimable S.experiments (moment k) :=
  ⟨fun h => estimable_moment hs hk h.1 h.2, fun ⟨_, hu⟩ =>
    (available_iff_consistent_moment hs hk).mpr ⟨_, hu.consistent⟩⟩

/-- The positive orders in P suffice to determine the target.
The zeroth moment is always one. -/
def FromMoments (P : ℕ → Prop) (F : Population → D) : Prop :=
  ∀ μ ν, (∀ j, 0 < j → P j → moment j μ = moment j ν) → F μ = F ν

theorem first_difference (hn : μ ≠ ν) :
    ∃ k, 0 < k ∧ MatchBelow k μ ν ∧ moment k μ ≠ moment k ν := by
  have hx : ∃ j, moment j μ ≠ moment j ν :=
    by_contra fun he => hn (population_ext (fun j => by_contra fun h => he ⟨j, h⟩))
  have hk : 0 < Nat.find hx := Nat.pos_of_ne_zero fun hz => Nat.find_spec hx
    (by rw [hz, moment_zero, moment_zero])
  exact ⟨_, hk, fun j hj => not_not.mp (Nat.find_min hx hj), Nat.find_spec hx⟩

omit [MetricSpace D] in
/-- To certify a set of orders it suffices to include the first
discrepancy of every pair separated by the target. -/
theorem fromMoments_of_separation {P : ℕ → Prop}
    (hp : ∀ {j μ ν}, 0 < j → MatchBelow j μ ν → F μ ≠ F ν → P j) :
    FromMoments P F := by
  intro μ ν h
  by_contra hn
  obtain ⟨k, hk, ha, he⟩ := first_difference (fun h => hn (congrArg F h))
  exact he (h k hk (hp hk ha hn))

theorem from_available (hs : Vanishing S) (hf : Continuous F)
    (hc : Consistent S.experiments F R) : FromMoments (Available S) F :=
  fromMoments_of_separation fun hk ha hn => available_of_consistent hs hc hf hk ha hn

theorem FromMoments.estimable (h : FromMoments (Available S) F)
    (hs : Vanishing S) (hf : Continuous F) : Estimable S.experiments F := by
  let I := {j : ℕ // 0 < j ∧ Available S j}
  have : Nonempty Population := ⟨neutral⟩
  refine Estimable.of_tests (g := fun j : I => moment j.val)
    (fun j => continuous_moment _) (fun j =>
      (available_iff_estimable_moment hs j.property.1).mp j.property.2) hf ?_
  exact fun μ ν he => h μ ν fun j hj h' => he ⟨j, hj, h'⟩

theorem estimable_iff_available (hs : Vanishing S) (hf : Continuous F) :
    Estimable S.experiments F ↔ FromMoments (Available S) F :=
  ⟨fun ⟨_, hu⟩ => from_available hs hf hu.consistent, fun h => h.estimable hs hf⟩

theorem consistent_iff_available (hs : Vanishing S) (hf : Continuous F) :
    (∃ R, Consistent S.experiments F R) ↔ FromMoments (Available S) F := by
  refine ⟨fun ⟨_, hc⟩ => from_available hs hf hc, fun h => ?_⟩
  obtain ⟨_, hu⟩ := h.estimable hs hf
  exact ⟨_, hu.consistent⟩

omit [MetricSpace D] in
theorem fromMoments_iff {P : ℕ → Prop} (hl : ∀ {i j}, P i → j ≤ i → P j)
    (hlo : ∀ j, 0 < j → j < k → P j) (hhi : ¬ P k) :
    FromMoments P F ↔ ∀ μ ν, MatchBelow k μ ν → F μ = F ν := by
  constructor
  · intro h μ ν he
    exact h μ ν fun j _ hj => he j (lt_of_not_ge fun hle => hhi (hl hj hle))
  intro h μ ν he
  apply h μ ν
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hp
  · rw [moment_zero, moment_zero]
  exact he j hp (hlo _ hp hj)

theorem mean_iff_available (hs : Vanishing S) (hlo : ∀ j, 0 < j → j < k → Available S j)
    (hhi : ¬ Available S k) {g : Signal → ℝ} (hg : Continuous g) :
    Estimable S.experiments (populationMean g) ↔ Below k g := by
  rw [estimable_iff_available hs (continuous_populationMean hg),
    fromMoments_iff (fun hi hj => hi.lower hj) hlo hhi, below_iff k hg]

theorem fromMoments_law_iff {P : ℕ → Prop} (hl : ∀ {i j}, P i → j ≤ i → P j) :
    FromMoments P (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      ∀ j, 0 < j → P j := by
  constructor
  · intro h j hj
    obtain ⟨μ, ν, he, hn⟩ := moment_pair hj
    by_contra hx
    have heq := h μ ν fun l _ ht => he l (lt_of_not_ge fun hle => hx (hl ht hle))
    exact hn (congrArg (moment j) (probabilityMeasureHomeomorph.injective heq))
  intro h μ ν he
  apply congrArg
  apply population_ext
  intro j
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [moment_zero, moment_zero]
  exact he j hj (h j hj)

theorem all_orders_iff {P : ℕ → Prop} :
    (∀ j, 0 < j → (∀ᶠ i in atTop, j ≤ S.m i) ∧ P j) ↔
      Tendsto S.m atTop atTop ∧ ∀ j, 0 < j → P j := by
  refine ⟨fun h => ⟨tendsto_atTop.mpr fun j => ?_, fun j hj => (h j hj).2⟩,
    fun ⟨hm, hp⟩ j hj => ⟨hm.eventually (eventually_ge_atTop _), hp j hj⟩⟩
  exact (h (j+1) (by omega)).1.mono fun _ h => (Nat.le_succ j).trans h

theorem full_law_iff_available (hs : Vanishing S) :
    Estimable S.experiments (probabilityMeasureHomeomorph (Ω := Signal)) ↔
      Tendsto S.m atTop atTop ∧ ∀ j, 0 < j → Enough S j := by
  rw [estimable_iff_available hs probabilityMeasureHomeomorph.continuous,
    fromMoments_law_iff (fun hi hj => hi.lower hj)]
  exact all_orders_iff (P := Enough S)

end Rati.SLT.DiscountProbe.FreshPanel
