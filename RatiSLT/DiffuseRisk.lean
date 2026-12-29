/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorGap
import RatiSLT.WeightPriors

/-! # A fixed atomless prior obstructing posterior learning

The two types of obstruction hold for the same prior. Its Bayes
risk is bounded below by a constant times the testing overlap of
the original pair at every sample size. Along the short stages,
the risk can be forced arbitrarily close to the two-point guessing
bound even if testing the original pair is easy.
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
variable {l r : ℝ} {π ρ : ProbabilityMeasure Population}

/-- A quantitative bound for a single prior at all stages, and
a stronger guarantee on the short stages alone. -/
theorem MatchBelow.diffuse_lower (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    (hg : Continuous g) (hl : g μ < l) (hlr : l < r) (hr : r < g ν) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      (∀ i, (r - l) ^ 2 / 4 * (1 - tvDist (S.experiments i μ) (S.experiments i ν)) ≤
        (S.family i).bayesLoss (π : Measure Population) g) ∧
      ∀ c < (r - l) ^ 2 / 4, ∀ᶠ i in atTop, S.m i < k →
        c ≤ (S.family i).bayesLoss (π : Measure Population) g := by
  obtain ⟨π, ρ, hπ, hρ, hv, hz, hm, ht⟩ := h.local_priors hk hs
    (isOpen_lt hg continuous_const) (isOpen_lt continuous_const hg) hl hr
  have hh (i) : (r - l) ^ 2 / 4 * (1 - tvDist (S.predictive i π) (S.predictive i ρ)) ≤
      (S.family i).bayesLoss (equalPrior π ρ : Measure Population) g :=
    (S.family i).predictive_bayes_lower (.of_continuous hg) hlr.le
      (hv.mono fun _ h => le_of_lt h) (hz.mono fun _ h => le_of_lt h)
  refine ⟨equalPrior π ρ, equalPrior_diffuse hπ hρ, fun i =>
    le_trans (mul_le_mul_of_nonneg_left (sub_le_sub le_rfl (ht i)) (by positivity)) (hh i),
    fun c hc => ?_⟩
  have hp : 0 < (r - l) ^ 2 / 4 := by have := sub_pos.mpr hlr; positivity
  filter_upwards [hm (1 - c / ((r - l) ^ 2 / 4)) (sub_pos.mpr ((div_lt_one hp).mpr hc))]
    with i hi hshort
  apply le_trans _ (hh i)
  rw [mul_comm, ← div_le_iff₀ hp]
  linarith only [hi hshort]

/-- The upper bound d²/4 for guessing between two numbers a
distance d apart may be approached by one fixed atomless prior
even though the neighborhoods themselves can be made arbitrarily
small. The prior may depend on the desired accuracy. -/
theorem MatchBelow.short_risk (h : MatchBelow k μ ν) (hk : 0 < k) (hs : Vanishing S)
    (hg : Continuous g) (hn : g μ < g ν) {c : ℝ} (hc : c < (g ν - g μ) ^ 2 / 4) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ∀ᶠ i in atTop, S.m i < k → c ≤ (S.family i).bayesLoss (π : Measure Population) g := by
  have hz : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds
    tendsto_id
  have ht := (hz.const_sub (g ν)).sub (hz.const_add (g μ))
  rw [sub_zero, add_zero] at ht
  have hi : ∀ᶠ x : ℝ in 𝓝[>] 0, 0 < x := self_mem_nhdsWithin
  obtain ⟨x, hx, hl, hr⟩ := (hi.and
    ((ht.eventually (lt_mem_nhds (sub_pos.mpr hn))).and
      (((ht.pow 2).div_const 4).eventually (lt_mem_nhds hc)))).exists
  have hp : 0 < x := hx
  obtain ⟨π, hπ, _, hb⟩ := h.diffuse_lower hk hs hg (lt_add_of_pos_right _ hp)
    (sub_pos.mp hl) (sub_lt_self _ hp)
  exact ⟨π, hπ, hb c hr⟩

end Rati.SLT.DiscountProbe.FreshPanel
