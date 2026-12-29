/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionRadius
import RatiSLT.DiffuseRisk

/-! # Sharp minimax risk for short records

If every lower moment is estimable and records stop below order k,
the limiting minimax squared loss is the squared radius of the
remaining decisions. Each smaller bound is violated by a fixed
atomless prior, uniformly over all sufficiently late short stages.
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
open Experiments
variable {R b : ℝ}

theorem minimax_lower (hs : Vanishing S) (hg : Continuous g) (hk : 0 < k)
    (hb : b < decisionRadius k g ^ 2) :
    ∀ᶠ i in atTop, S.m i < k → b ≤ S.minimax g i := by
  by_cases hp : 0 < decisionRadius k g
  · obtain ⟨μ, ν, ha, he⟩ := decisionRadius_attained k hg
    have hx : b < (g ν - g μ) ^ 2 / 4 := by rw [he] at hb; linarith
    obtain ⟨π, _, ht⟩ := ha.short_risk hk hs hg (by linarith) hx
    filter_upwards [ht] with i hi hm
    exact (hi hm).trans ((S.family i).bayesLoss_le_minimaxMSE (.of_continuous hg))
  have hz := le_antisymm (not_lt.mp hp) (decisionRadius_nonneg k hg)
  rw [hz, zero_pow (by decide)] at hb
  exact Eventually.of_forall fun i _ => hb.le.trans (minimax_nonneg S hg i)

/-- The lengths may vary across several thresholds at which the
radius is constant. Only the smallest list of moments needs to be
estimated, and only the longest list needs a matching pair. -/
theorem minimax_between (hs : Vanishing S) (hg : Continuous g) (hk : 0 < k)
    (ha : ∀ l, 0 < l → l < j → Available S l) (hm : ∀ᶠ i in atTop, S.m i < k)
    (he : decisionRadius j g = decisionRadius k g) :
    Tendsto (S.minimax g) atTop (𝓝 (decisionRadius k g ^ 2)) := by
  refine tendsto_order.mpr ⟨fun b hb => ?_, fun b hb => ?_⟩
  · obtain ⟨c, hc, hc'⟩ := exists_between hb
    filter_upwards [minimax_lower hs hg hk hc', hm] with i hi hi'
    exact hc.trans_le (hi hi')
  obtain ⟨c, hc, hc'⟩ := exists_between hb
  rw [← he] at hc
  filter_upwards [minimax_upper hs hg ha hc] with i hi
  exact hi.trans_lt hc'

/-- No monotonicity or regular variation assumption on the
sample sizes is needed. -/
theorem minimax_limit (hs : Vanishing S) (hg : Continuous g) (hk : 0 < k)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hm : ∀ᶠ i in atTop, S.m i < k) :
    Tendsto (S.minimax g) atTop (𝓝 (decisionRadius k g ^ 2)) :=
  minimax_between hs hg hk ha hm rfl

theorem minimax_limsup (hs : Vanishing S) (hg : Continuous g) (hk : 0 < k)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hm : ∃ᶠ i in atTop, S.m i < k) :
    limsup (S.minimax g) atTop = decisionRadius k g ^ 2 := by
  have hl : IsBoundedUnder (· ≥ ·) atTop (S.minimax g) :=
    isBoundedUnder_of_eventually_ge (.of_forall (minimax_nonneg S hg))
  have hu := isBoundedUnder_of_eventually_le
    (minimax_upper hs hg ha (lt_add_one (decisionRadius k g ^ 2)))
  refine le_antisymm ((limsup_le_iff' hl.isCoboundedUnder_le hu).mpr
    fun _ h => minimax_upper hs hg ha h)
    ((le_limsup_iff' hl.isCoboundedUnder_le hu).mpr fun _ h => ?_)
  exact (hm.and_eventually (minimax_lower hs hg hk h)).mono fun _ h => h.2 h.1

theorem bayes_upper (hs : Vanishing S) (hg : Continuous g)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hb : decisionRadius k g ^ 2 < b) :
    ∀ᶠ i in atTop, ∀ π : Measure Population, IsProbabilityMeasure π →
      (S.family i).bayesLoss π g ≤ b := by
  filter_upwards [minimax_upper hs hg ha hb] with i hi π hπ
  exact ((S.family i).bayesLoss_le_minimaxMSE (.of_continuous hg)).trans hi

/-- Each prior is held fixed through its own limit superior. The
worst risk across those limits equals the minimax limit superior.
There need not be one maximizer. -/
theorem diffuse_limsup (hs : Vanishing S) (hg : Continuous g) (hk : 0 < k)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hm : ∃ᶠ i in atTop, S.m i < k) :
    IsLUB {d | ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      d = limsup (fun i => (S.family i).bayesLoss (π : Measure Population) g) atTop}
        (decisionRadius k g ^ 2) := by
  let L := fun (π : ProbabilityMeasure Population) i =>
    (S.family i).bayesLoss (π : Measure Population) g
  have hl (π) : IsBoundedUnder (· ≥ ·) atTop (L π) :=
    isBoundedUnder_of_eventually_ge (.of_forall fun i => (S.family i).bayesLoss_nonneg _ _)
  have hu (π) : IsBoundedUnder (· ≤ ·) atTop (L π) := isBoundedUnder_of_eventually_le
    ((bayes_upper hs hg ha (lt_add_one (decisionRadius k g ^ 2))).mono
      fun _ h => h (π : Measure Population) inferInstance)
  constructor
  · rintro d ⟨π, _, rfl⟩
    exact (limsup_le_iff' (hl π).isCoboundedUnder_le (hu π)).mpr fun _ hb =>
      (bayes_upper hs hg ha hb).mono fun _ h => h _ inferInstance
  intro b hb
  rw [← forall_lt_iff_le]
  intro c hc
  obtain ⟨d, hd, hd'⟩ := exists_between hc
  obtain ⟨μ, ν, he, hR⟩ := decisionRadius_attained k hg
  have hπ : ∃ π : ProbabilityMeasure Population,
      NullSingletonClass (π : Measure Population) ∧ d ≤ limsup (L π) atTop := by
    by_cases hp : 0 < decisionRadius k g
    · have hx : d < (g ν - g μ) ^ 2 / 4 := by rw [hR] at hd'; linarith
      obtain ⟨π, hπ, ht⟩ := he.short_risk hk hs hg (by linarith) hx
      exact ⟨π, hπ, le_limsup_of_frequently_le
        ((hm.and_eventually ht).mono fun _ h => h.2 h.1) (hu π)⟩
    obtain ⟨π, _, hπ, _⟩ := he.local_priors hk hs isOpen_univ isOpen_univ
      (mem_univ _) (mem_univ _)
    have hz := le_antisymm (not_lt.mp hp) (decisionRadius_nonneg k hg)
    rw [hz, zero_pow (by decide)] at hd'
    exact ⟨π, hπ, le_limsup_of_frequently_le (Eventually.of_forall fun i =>
      hd'.le.trans ((S.family i).bayesLoss_nonneg _ _)).frequently (hu π)⟩
  obtain ⟨π, hπ, hn⟩ := hπ
  exact hd.trans_le (hn.trans (hb ⟨π, hπ, rfl⟩))

end Rati.SLT.DiscountProbe.FreshPanel
