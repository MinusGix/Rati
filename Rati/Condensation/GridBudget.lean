/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FilterBounds
import Rati.Condensation.MomentRounding
import Rati.Condensation.TrimScores

/-!
# A binomial test for fitting all the small moments into the precision budget
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

namespace BitMoments

theorem of_binomial {σ : Law Bool} {n r t : ℕ} {C z : ℝ}
    (c : 1 ≤ C) (u : ∀ a, 1 ≤ C * σ.p a) (h : z ∈ Ioc (0 : ℝ) 1)
    (p : 0 < t) (k : r ≤ t) (g : (1 + 2 * C * z) ^ n ≤ 2 ^ t * z ^ r) : Budget σ n r t := by
  refine ⟨p,k,?_,C,zero_le_one.trans c,u,?_⟩
  · have w := h.1
    have o := SignedFilter.small_bound h r n
    rw [Fintype.card_coe]
    refine le_of_mul_le_mul_right (o.trans (le_trans ?_ g)) (pow_pos w r)
    exact pow_le_pow_left₀ (by positivity) (by nlinarith only [c,w]) _
  exact le_of_mul_le_mul_right ((count_bound (by linarith only [c] : 0 ≤ 2*C) h).trans
    g) (pow_pos h.1 r)

end BitMoments

end Rati.Condensation.Law.Marginal
