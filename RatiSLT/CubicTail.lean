/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreShift

/-! # Truncating a profile with inverse cubic tails

The bound does not depend on the length or the asymmetry
of the interval carrying the profile.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}

theorem cubic_tail {r : ℝ → ℝ} (hr : Continuous r) (hm : 0 < M) (hu : M ≤ u)
    (hk : 0 ≤ K) (ht : ∀ t ∈ Icc M u, r t * t ^ 3 ≤ K) :
    (∫ t in M..u, r t) ≤ K / (2 * M ^ 2) := by
  have hp (t : ℝ) (ht : t ∈ uIcc M u) : 0 < t := by
    rw [uIcc_of_le hu] at ht
    exact hm.trans_le ht.1
  have hi : IntervalIntegrable (fun t => K / t ^ 3) volume M u :=
    (continuousOn_const.div (continuousOn_id.pow 3)
      (fun t ht => pow_ne_zero 3 (hp t ht).ne')).intervalIntegrable
  have hd (t : ℝ) (h : t ∈ uIcc M u) :
      HasDerivAt (fun x => -K / (2 * x ^ 2)) (K / t ^ 3) t := by
    have hf := hp t h
    convert (hasDerivAt_const t (-K)).div (((hasDerivAt_id' t).pow 2).const_mul 2)
      (by change 2 * t ^ 2 ≠ 0; positivity) using 1
    norm_num
    field_simp
  refine (intervalIntegral.integral_mono_on hu (hr.intervalIntegrable _ _) hi
    (fun t h => (le_div_iff₀ (pow_pos (hm.trans_le h.1) 3)).mpr (ht t h))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi, neg_div, neg_div]
  linarith only [div_nonneg hk (show 0 ≤ 2 * u ^ 2 by positivity)]

theorem truncate_profile {r : ℝ → ℝ} (hr : Continuous r) (hm : 0 < M)
    (ha : M ≤ a) (hu : M ≤ u) (hk : 0 ≤ K)
    (ht : ∀ t ∈ Icc (-a) u, M ≤ |t| → r t * |t| ^ 3 ≤ K) :
    (∫ t in -a..u, r t) ≤ (∫ t in -M..M, r t) + K / M ^ 2 := by
  have hl := cubic_tail (hr.comp continuous_neg) hm ha hk (by
    intro t h
    have he := ht (-t) ⟨neg_le_neg h.2, by linarith [h.1]⟩
    rw [abs_neg, abs_of_pos (hm.trans_le h.1)] at he
    exact he h.1)
  change (∫ t in M..a, r (-t)) ≤ _ at hl
  rw [intervalIntegral.integral_comp_neg] at hl
  have hu' := cubic_tail hr hm hu hk (by
    intro t h
    have he := ht t ⟨by linarith [h.1], h.2⟩
    rw [abs_of_pos (hm.trans_le h.1)] at he
    exact he h.1)
  rw [← intervalIntegral.integral_add_adjacent_intervals (hr.intervalIntegrable _ M)
    (hr.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals
    (hr.intervalIntegrable _ (-M)) (hr.intervalIntegrable _ _)]
  rw [show K / (2 * M ^ 2) = K / M ^ 2 / 2 by ring] at hl hu'
  linarith only [hl, hu']

end Rati.SLT.Switch
