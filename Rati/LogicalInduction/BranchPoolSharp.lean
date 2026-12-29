/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPoolSharpBalance

/-!
# The reciprocal prior penalty is sharp

On the all-false history the left expert's least uniform gross wealth
bound is six. Giving it prior share `p` increases this to exactly
`6 / p`. The lower bound uses an entire sequence of finite horizons.
With zero prior on the left expert, no uniform bound survives.
-/

namespace Rati.LogicalInduction.Branching.Pool.Sharp

open Universal Universal.Interval Odds

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {p G : R}

/-- Each horizon already forces the left expert's full wealth bound. -/
theorem left_gross (n : ℕ) (G : R) :
    GrossAt (stream R down) payoff (expert R false down) n G ↔ 6 ≤ G := by
  have deep := strict down (expert R false down)
  have mem := Pool.inside down (expert R false down)
  rw [repair_expert] at deep mem
  rw [gross_iff deep mem]
  norm_num [standing, balance_expert, frac_expert]

theorem left_wealth (G : R) :
    WealthAt (stream R down) payoff (expert R false down) 0 (G - 1) ↔ 6 ≤ G := by
  refine ⟨fun h => (left_gross 0 G).mp (h.gross 0), fun h T _ n risk w hw => ?_⟩
  rw [le_sub_iff_add_le, add_comm]
  exact (left_gross n G).mpr h T risk w hw

/-- Only the lower bound uses the Archimedean hypothesis. If the prior
share is zero this would force six to be nonpositive. -/
theorem necessary [Archimedean R] (lo : 0 ≤ p) (hi : p ≤ 1)
    (cap : WealthAt (stream R down) payoff (learner p) 0 (G - 1)) :
    6 ≤ G * p := by
  have pos (n) : 0 < min (5 * p + residual p n) (p + 5 * residual p n) := by
    have h := total_pos lo hi n
    unfold total at h
    exact lt_min (by linarith) (by linarith [residual_nonneg hi n])
  have lower (n) := (div_le_iff₀ (pos n)).mp ((gross_learner lo hi n G).mp (cap.gross n))
  have hg : 0 < G :=
    pos_of_mul_pos_left (lt_of_lt_of_le (by norm_num) (lower 0)) (pos 0).le
  by_contra! under
  have nn := sub_nonneg.mpr hi
  have large : 0 < 5 * G * (1 - p) + 1 := by positivity
  obtain ⟨n, small⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.mpr under) large)
    (show (1/4 : R) < 1 by norm_num)
  rw [lt_div_iff₀ large] at small
  have lim := (lower n).trans (mul_le_mul_of_nonneg_left (min_le_right ..) hg.le)
  unfold residual at lim
  linarith [pow_pos (show (0 : R) < 1/4 by norm_num) n]

/-- With no share for the left expert the pool is the right expert alone. -/
theorem right_unbounded [Archimedean R] (G : R) :
    ¬ WealthAt (stream R down) payoff (expert R true down) 0 (G - 1) := by
  have eq : learner (0 : R) = expert R true down := by
    funext n u
    cases u
    rw [quote]
    simp only [total, zero_mul, zero_add]
    exact mul_div_cancel_left₀ _ (by norm_num [residual])
  rw [← eq]
  intro h
  have bad := necessary le_rfl zero_le_one h
  norm_num at bad

/-- The generic single-expert competition bound is optimal for this pool
at every positive prior, despite strict interiority of both experts. -/
theorem wealth_iff [Archimedean R] (lo : 0 < p) (hi : p ≤ 1) (G : R) :
    WealthAt (stream R down) payoff (market (expert R) (prior p) down) 0 (G - 1) ↔
      6 / p ≤ G := by
  refine ⟨fun cap => (div_le_iff₀ lo).mpr (necessary lo.le hi cap), ?_⟩
  intro six
  have cap : WealthAt (stream R down) payoff (learner p) 0 (6 / p - 1) :=
    Pool.one (j := false) (prior_nonneg lo.le hi) (prior_sum p) lo (by norm_num)
      ((left_wealth 6).mpr le_rfl)
  exact fun T wait n risk w hw => (cap T wait n risk w hw).trans (sub_le_sub six le_rfl)

end Rati.LogicalInduction.Branching.Pool.Sharp
