/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesRatios

/-!
# The final heavy reply needs the longest schedule
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Disclosure
namespace Uncertain

theorem last_rate : rate heavy.limit = heavy.limit.p := by
  rw [after (order_limits.1.trans (order_limits.2.1.trans order_limits.2.2.1)).le]
  exact sub_eq_zero.mp heavy.zero

theorem last_thresholds :
    longRatio heavy.limit.p ∈ Ioo (40 : ℝ) 41 ∧
    shortRatio heavy.limit.p ∈ Ioo (21 : ℝ) 22 := by
  have v := heavy.bracket
  norm_num [Disclosure.lo,Disclosure.hi] at v
  have a := ratios_strict (q := 0.1446) (by norm_num)
    (show 0.1446 < heavy.limit.p by linarith only [v.1])
    (heavy.limit.small.trans (by norm_num))
  have b := ratios_strict heavy.limit.pos
    (show heavy.limit.p < 0.14461 by linarith only [v.2]) (by norm_num)
  refine ⟨⟨lt_trans ?_ b.1,a.1.trans ?_⟩,⟨lt_trans ?_ b.2,a.2.trans ?_⟩⟩ <;>
    norm_num [longRatio,shortRatio]

variable {n : Noise} {t d : ℝ} (z : Disclosure.bit.limit.p < n.p)

include z

/-- Both extreme ratios in the middle phase are bounded above
by their value at the last admissible heavy reply. -/
theorem peak (l : n.p ≤ heavy.limit.p) :
    threshold n (total 0) (disagreement n 0) ≤ longRatio heavy.limit.p ∧
    threshold n (total 1) (disagreement n 1) ≤ shortRatio heavy.limit.p := by
  rw [threshold_noisy,threshold_all,ite_eq_left l,ite_eq_left l]
  rcases l.eq_or_lt with r|r
  · rw [Noise.p_injective r,last_rate]
    exact ⟨le_rfl,le_rfl⟩
  have u : heavy.limit.p < rate n := by
    rw [after (order_limits.1.trans (order_limits.2.1.trans z)).le]
    exact (show balanced heavy.limit = heavy.limit.p from sub_eq_zero.mp heavy.zero) ▸
      balanced_strict n r
  have v := ratios_strict heavy.limit.pos u ((rate_mem n).2.trans (by norm_num))
  exact ⟨v.1.le,v.2.le⟩

theorem universal_bound (x : 0 < t) (y : 0 < d) :
    threshold n t d ≤ longRatio heavy.limit.p := by
  rcases le_or_gt n.p heavy.limit.p with l|l
  · exact (extremes x y).2.trans (peak z l).1
  exact (late_two x y l).le.trans ((by norm_num : (2 : ℝ) ≤ 40).trans last_thresholds.1.1.le)

theorem all_bound : threshold n (total 1) (disagreement n 1) ≤ shortRatio heavy.limit.p := by
  rcases le_or_gt n.p heavy.limit.p with l|l
  · exact (peak z l).2
  rw [threshold_all,ite_eq_right l.not_ge]
  exact (by norm_num : (1 : ℝ) ≤ 21).trans last_thresholds.2.1.le

omit z in
/-- Sharp uniform schedule lengths for strict improvement. The
first comparison requires every contamination fraction to work,
the second only the full family of priors. -/
theorem uniform_lengths (N : ℕ) :
    ((∀ m : Noise, Disclosure.bit.limit.p < m.p → ∀ c ∈ Icc (0 : ℝ) 1,
      threshold m (total c) (disagreement m c) < N) ↔ 41 ≤ N) ∧
    ((∀ m : Noise, Disclosure.bit.limit.p < m.p →
      threshold m (total 1) (disagreement m 1) < N) ↔ 22 ≤ N) := by
  obtain ⟨a,b⟩ := last_thresholds
  refine ⟨⟨fun r => ?_,fun h m u c v => ?_⟩,⟨fun r => ?_,fun h m u => ?_⟩⟩
  · have e := r heavy.limit order_limits.2.2.1 0 (by norm_num)
    rw [threshold_noisy,ite_eq_left le_rfl,last_rate] at e
    have t : 40 < N := by exact_mod_cast a.1.trans e
    exact t
  · have i := contaminated m (true,true) v
    exact (universal_bound u i.pos i.positive).trans_lt (a.2.trans_le (by exact_mod_cast h))
  · have e := r heavy.limit order_limits.2.2.1
    rw [threshold_all,ite_eq_left le_rfl,last_rate] at e
    have t : 21 < N := by exact_mod_cast b.1.trans e
    exact t
  exact (all_bound u).trans_lt (b.2.trans_le (by exact_mod_cast h))

end Uncertain

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
