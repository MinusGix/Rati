/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OneActionLaw
import RatiSLT.ShortContrast
import RatiSLT.BlockContrast

/-! # The first differing odd moment controls a one-action test -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

theorem oddMix_even_link (hj : Even j) (d : ℝ) (μ ν : Population) :
    linkedMoment d j (oddMix μ ν) = linkedMoment d j (oddMix ν μ) := by
  let f := fun x : Signal => tanh (d * x.val) ^ j
  have ht : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
  have hf : Continuous f :=
    (ht.comp (continuous_const.mul continuous_subtype_val)).pow j
  have he : f ∘ reflectSignal = f := by
    funext x
    simp only [Function.comp_apply, f, reflectSignal, mul_neg, tanh_neg, hj.neg_pow]
  change populationMean f _ = populationMean f _
  rw [oddMix_mean hf, oddMix_mean hf, he, add_comm]

theorem MatchOddBelow.single_contrast (h : MatchOddBelow k μ ν)
    (hk : Odd k) (hne : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      c * d ^ k ≤ |linkedMoment d 1 μ - linkedMoment d 1 ν| := by
  have hh : moment k (oddMix μ ν) ≠ moment k (oddMix ν μ) :=
    fun he => hne (sub_eq_zero.mp ((oddMix_odd hk μ ν).symm.trans (sub_eq_zero.mpr he)))
  obtain ⟨j, hj, hj', c, hc, he⟩ := h.mixed.short_contrast hk.pos hh
  refine ⟨c, hc, ?_⟩
  interval_cases j
  · simpa only [oddMix_link] using he
  obtain ⟨d, hd, hd'⟩ := (he.and self_mem_nhdsWithin).exists
  rw [oddMix_even_link (by decide : Even 2), sub_self, abs_zero] at hd
  exact ((mul_pos hc (pow_pos hd' k)).not_ge hd).elim

theorem MatchOddBelow.single_discrepancy (h : MatchOddBelow k μ ν)
    (hk : Odd k) (hne : moment k μ ≠ moment k ν) :
    ∃ c > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m : ℕ, 0 < m →
      c * (d ^ 2) ^ k ≤ discrepancy m d μ ν := by
  obtain ⟨c, hc, ht⟩ := h.single_contrast hk hne
  refine ⟨c^2 / 12, by positivity, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with d hi hd hd' m hm
  change 0 < d at hd
  have hh := linked_contrast (by decide : 0 < 1) hm hd (le_of_lt hd') μ ν
  norm_num at hh
  have he := (sq_le_sq.mpr ((abs_of_pos (mul_pos hc (pow_pos hd _))).trans_le hi)).trans hh
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at he
  rw [div_mul_eq_mul_div, div_le_iff₀ (by norm_num)]
  exact he

end Rati.SLT.DiscountProbe.FreshPanel
