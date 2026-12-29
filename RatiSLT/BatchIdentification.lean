/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AvailableMoments

/-! # Decision criterion when records grow unboundedly

For growing record length, each fixed length requirement is
automatically satisfied. Only the effective panel sizes remain.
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

/-- Sufficient effective panel size at the relevant orders. -/
def Determined (S : Schedule) (F : Population → D) : Prop :=
  FromMoments (Enough S) F

theorem determined_of_separation (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 0 < S.m i)
    (hf : Continuous F) (hc : Separates S.experiments F) : Determined S F := by
  intro μ ν h
  by_contra hn
  obtain ⟨k, hk, ha, he⟩ := first_difference (fun h => hn (congrArg F h))
  exact he (h k hk (necessary_of_separation hs hm hc hf ha hn))

theorem determined_of_consistent (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 0 < S.m i)
    (hf : Continuous F) (hc : Consistent S.experiments F R) : Determined S F :=
  determined_of_separation hs hm hf hc.pairwise

theorem Determined.estimable (h : Determined S F) (hs : Vanishing S)
    (hm : Tendsto S.m atTop atTop) (hf : Continuous F) : Estimable S.experiments F :=
  (estimable_iff_available hs hf).mpr fun μ ν he =>
    h μ ν fun j hj hj' => he j hj ⟨hm.eventually (eventually_ge_atTop _), hj'⟩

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
      ∀ μ ν, MatchBelow l μ ν → F μ = F ν :=
  fromMoments_iff (fun hi hj => hi.lower hj) hlo hhi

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
  rw [full_law_iff_available hs, and_iff_right hm]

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
