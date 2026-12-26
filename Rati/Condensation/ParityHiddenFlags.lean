/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilenceRows
import Rati.Condensation.ParityFlagCost
import Rati.Condensation.ParityCollisionEntropy

/-!
# The singleton cost can only be helped by hidden flags

The two directions use disjoint parts of the erasure event. This is
important when the singleton prices are no longer negligible.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

theorem hidden_mean :
    E.x.marginal.p.expect (fun i => (E.cond i).expect (fun j => E.hidden (i,j))) =
      E.hiddenMass := (E.mean_row _).symm

namespace Observation
variable {E} (f : E.Observation)

theorem hidden_mean :
    E.x.marginal.p.expect (fun i => (E.cond i).expect (fun j => f.hidden (i,j))) =
      f.hiddenMass := (E.mean_row _).symm

theorem unflagged_cost (h : High n) (hy : E.swap.size ∈ Ioc (0 : ℝ) 0.14)
    (i : I) (off : f.freq i < 1 / 2) :
    binEntropy (E.chance i) - lossFactor E.swap.size *
      (E.cond i).expect (fun j => f.hidden (i,j)) ≤ binEntropy (f.freq i) := by
  have a : E.majority i = 0 := (f.flag _).trans (ite_eq_right off.not_ge)
  have p := mul_pos (sub_pos.mpr (corr_lt n)) hy.1
  have lo := p.trans_le (E.chance_mem i).1
  have hi := (E.chance_le i).trans (by linarith only [hy.2] : 2*E.swap.size ≤ 1/2)
  have pos : 0 ≤ lossFactor E.swap.size := by
    unfold lossFactor
    linarith only [log_small hy.1 (by linarith [hy.2])]
  have r := mean_nonneg (E.cond i) (fun j => f.hidden_nonneg (i,j))
  rcases le_total (E.chance i) (f.freq i) with e | e
  · exact (sub_le_self _ (mul_nonneg pos r)).trans
      (binEntropy_strictMonoOn.monotoneOn ⟨lo.le,by linarith⟩
        ⟨(f.freq_mem i).1,by linarith⟩ e)
  have l := log_le_log p (E.chance_mem i).1
  rw [log_mul (sub_pos.mpr (corr_lt n)).ne' hy.1.ne'] at l
  have up : binEntropy (E.chance i) ≤ E.chance i * lossFactor E.swap.size := by
    apply (entropy_bounds ⟨lo.le,by linarith⟩).2.trans
    rw [envelope_eq,lossFactor]
    exact mul_le_mul_of_nonneg_left (by linarith only [l,h.log_minus]) lo.le
  have m := f.unflagged_diff i a
  have d : 0 ≤ (E.cond i).expect (fun j => f.d (i,j) * (1-E.union (i,j))) :=
    mean_nonneg _ (fun j => mul_nonneg (f.d_mem _).1 (sub_nonneg.mpr (E.ideal.d_mem _).2))
  have g := entropy_remainder lo (by linarith) (f.freq_mem i).1 e
  apply le_of_mul_le_mul_left _ lo
  linarith only [g,mul_nonneg (f.freq_mem i).1 (sub_nonneg.mpr e),
    mul_le_mul_of_nonneg_left up (sub_nonneg.mpr e),
    mul_le_mul_of_nonneg_left (show E.chance i - f.freq i ≤
      (E.cond i).expect (fun j => f.hidden (i,j)) by linarith only [m,d]) (mul_nonneg lo.le pos)]

end Observation

theorem unflagged_cost (h : High n) (hy : E.swap.size ∈ Ioc (0 : ℝ) 0.14)
    (i : I) (off : E.freq i < 1 / 2) :
    binEntropy (E.chance i) - lossFactor E.swap.size *
      (E.cond i).expect (fun j => E.hidden (i,j)) ≤ binEntropy (E.freq i) :=
  E.observed.unflagged_cost h hy i off

theorem singleton_cost (h : High n) (hy : E.swap.size ∈ Ioc (0 : ℝ) 0.14) :
    side n.p (2*E.swap.size) - E.size * markCost n E.swap.size -
      lossFactor E.swap.size * E.hiddenMass ≤ E.singleton := by
  have g := E.chance_entropy (by linarith only [hy.2])
  apply le_trans (sub_le_sub_right (sub_le_sub_right g (E.size * markCost n E.swap.size))
    (lossFactor E.swap.size * E.hiddenMass))
  rw [← hidden_mean,size,← ProbDist.expect_const_mul,← ProbDist.expect_mul_const,
    ← ProbDist.expect_sub,← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro i
  rcases lt_or_ge (E.freq i) (1/2) with off | on
  · rw [show E.majority i = 0 from ite_eq_right off.not_ge,zero_mul,sub_zero]
    exact E.unflagged_cost h hy i off
  have a : E.majority i = 1 := ite_eq_left on
  have c := (E.chance_mem i).2
  have b : binEntropy (E.chance i) ≤ markCost n E.swap.size :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨E.chance_nonneg i,by linarith only [E.chance_le i,hy.2]⟩
      ⟨(E.chance_nonneg i).trans c,by
        linarith only [hy.2,mul_le_mul_of_nonneg_right h.bound hy.1.le]⟩ c
  simp only [hidden,a,sub_self,mul_zero,zero_mul,ProbDist.expect_const,one_mul,sub_zero]
  exact (sub_nonpos.mpr b).trans (binEntropy_nonneg (E.freq_mem i).1 (E.freq_mem i).2)

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
