/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledOrders
import RatiSLT.OddContrast

/-! # Separating a moment through a short record

Any difference at an odd order k gives a first-action mean gap of
at least a constant times d^k near zero. A difference at an even
order gives the corresponding gap for the two-action product.
Lower moments may differ too.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}

theorem symmetric_even_moment (he : Even k) (μ : Population) :
    moment k (oddMix μ μ) = moment k μ := by
  rw [oddMix_moment, he.neg_one_pow]
  ring

theorem symmetric_odd_moment (ho : Odd k) (μ : Population) :
    moment k (oddMix μ μ) = 0 := by
  rw [oddMix_moment, ho.neg_one_pow]
  ring

theorem symmetric_even_link (he : Even j) (d : ℝ) (μ : Population) :
    linkedMoment d j (oddMix μ μ) = linkedMoment d j μ := by
  let f := fun x : Signal => tanh (d * x.val) ^ j
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
  have hf : Continuous f :=
    (ht.comp (continuous_const.mul continuous_subtype_val)).pow j
  have hr : f ∘ reflectSignal = f := by
    funext x
    simp only [Function.comp_apply, f, reflectSignal, mul_neg, tanh_neg, he.neg_pow]
  change populationMean f _ = populationMean f _
  rw [oddMix_mean hf, hr]
  ring

private theorem short_gap (hn : moment k μ ≠ moment k ν) :
    ∃ j ≤ k, ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      c * d ^ j ≤ |linkedMoment d (width k) μ - linkedMoment d (width k) ν| := by
  rcases Nat.even_or_odd k with he | ho
  · have hd : moment k (oddMix μ μ) ≠ moment k (oddMix ν ν) := by
      rwa [symmetric_even_moment he, symmetric_even_moment he]
    obtain ⟨j, hj, ha, hb⟩ := first_difference (μ := oddMix μ μ) (ν := oddMix ν ν)
      (fun h => hd (congrArg (moment k) h))
    obtain ⟨l, hl, hl', c, hc, ht⟩ := ha.short_contrast hj hb
    refine ⟨j, le_of_not_gt fun h => hd (ha k h), c, hc, ?_⟩
    rw [width_even he]
    interval_cases l
    · have he' (i) (hi : Odd i) : moment i (oddMix μ μ) = moment i (oddMix ν ν) := by
        rw [symmetric_odd_moment hi, symmetric_odd_moment hi]
      obtain ⟨d, hd, hd'⟩ := (ht.and self_mem_nhdsWithin).exists
      rw [odd_link_eq he', sub_self, abs_zero] at hd
      exact ((mul_pos hc (pow_pos hd' j)).not_ge hd).elim
    simpa only [symmetric_even_link (by decide : Even 2)] using ht
  obtain ⟨j, hj, ha, hb⟩ := first_odd_difference (μ := μ) (ν := ν) ⟨k, ho, hn⟩
  rw [width_odd ho]
  exact ⟨j, le_of_not_gt fun h => hn (ha k h ho), ha.single_contrast hj hb⟩

theorem parity_contrast (hn : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      c * d ^ k ≤ |linkedMoment d (width k) μ - linkedMoment d (width k) ν| := by
  obtain ⟨j, hj, c, hc, ht⟩ := short_gap hn
  refine ⟨c, hc, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)] with d hi hd hd'
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one
    (le_of_lt hd) (le_of_lt hd') hj) hc.le) hi

end Rati.SLT.DiscountProbe.FreshPanel
