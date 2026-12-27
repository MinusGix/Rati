/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrderLog
import Rati.Condensation.DivergenceWindow
import Rati.Condensation.ParityRigidityStability

/-!
# Likelihood windows for arbitrary orientations of a block
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative Marginal

variable (p : Noise) {n : ℕ}

theorem lower_peak :
    Peak (raised p false) (fun x => -(log ((raised p false).p x / (square p).p x) - common p))
      (common p - lowInfo p) (maxInfo p - common p) (p.p / 2) (boundLog p) := by
  refine ⟨?_,?_,fun x => ?_,(true,true),?_,le_rfl⟩
  · simpa only [ProbDist.expect,mul_neg,Finset.sum_neg_distrib,neg_eq_zero] using
      (peak_score p false).mean
  · simpa only [neg_sq] using (peak_score p false).variance
  · obtain ⟨l,h⟩ := density_bounds p false x
    exact ⟨by linarith only [h],by linarith only [l]⟩
  change -(log (p.p / 2 / ((1-p.p)/2)) - common p) = _
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),neg_sub]
  rfl

theorem low_lt_common : lowInfo p < common p := by
  refine lt_of_le_of_lt (log_nonpos ?_ ?_) (common_pos p)
  · exact (div_pos p.pos (by linarith only [p.small])).le
  exact (div_le_one (by linarith only [p.small])).mpr (by linarith only [p.small])

def windowFactor := twoPeaks (maxInfo p - common p) (common p - lowInfo p)
  (1 - 3 * p.p / 2) (p.p / 2) (boundLog p)

theorem windowFactor_pos : 0 < windowFactor p :=
  twoPeaks_pos (sub_pos.mpr (common_lt_maxInfo p)) (sub_pos.mpr (low_lt_common p))
    (by linarith only [p.small]) (by linarith only [p.pos]) _

theorem window_le (t : 0 < n) (α : ℝ) :
    √n / windowFactor p * windowMass ((raised p false).iid n) ((square p).iid n) α ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_one (windowFactor_pos p)]
  exact window_product t (peak_score p false) (lower_peak p)
    (sub_pos.mpr (common_lt_maxInfo p)) (sub_pos.mpr (low_lt_common p))
    (by linarith only [p.small]) (by linarith only [p.pos]) _

end Rati.Condensation.NoisyParity.Words.Rigidity
