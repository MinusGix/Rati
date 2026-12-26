/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagLocation
import Rati.Condensation.ParityLocalFlags

/-!
# The ideal union of the two majority flags

Replacing the rare event by this union leaves a rectangular silent
event. The probability of disagreement controls the change in its
unnormalized joint law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Rati.Learning Cells

namespace RareEvent
variable {n : Noise} {I J : Type} [Fintype I] [Fintype J] (E : RareEvent n I J)

/-- The event that at least one majority flag fires. -/
def ideal : RareEvent n I J where
  x := E.x
  y := E.y
  d := E.union
  binary w := by
    rcases E.majority_binary w.1 with h | h <;> rcases E.swap.majority_binary w.2 with k | k <;>
      simp [union,h,k]

theorem ideal_swap : E.swap.ideal = E.ideal.swap := by
  have h : E.swap.union = fun w => E.union w.swap := funext (fun w => E.union_swap w.swap)
  simp only [ideal,swap] at *
  congr 1

theorem ideal_small : E.ideal.mass ≤ E.size + E.swap.size := by
  change E.P.expect E.union ≤ _
  rw [size,size,← E.mean_fst E.majority,show E.swap.x.marginal.p.expect E.swap.majority =
    E.P.expect (fun w => E.swap.majority w.2) from (E.mean_snd _).symm,← ProbDist.expect_add]
  exact E.P.expect_mono (fun w => sub_le_self _
    (mul_nonneg (E.majority_mem w.1).1 (E.swap.majority_mem w.2).1))

theorem change_mass : (∑ w, |E.retained w - E.ideal.retained w|) = E.error := by
  apply Finset.sum_congr rfl
  intro w _
  change |E.P w * (1-E.d w) - E.P w * (1-E.union w)| = E.P w * |E.d w - E.union w|
  rw [← mul_sub,abs_mul,abs_of_nonneg (E.P.nonneg _),abs_sub_comm (E.d w)]
  congr 2
  ring

theorem ideal_miss (i : I) :
    1 - E.ideal.freq i = (1 - E.majority i) * (1 - E.chance i) := by
  change 1 - (E.cond i).expect (fun j => E.union (i,j)) = _
  rw [chance]
  simp only [union,ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_const]
  ring

theorem chance_mem (i : I) :
    E.chance i ∈ Icc ((1 - corr n) * E.swap.size) ((1 + corr n) * E.swap.size) := by
  obtain ⟨l,u⟩ := abs_le.mp (E.chance_drift i)
  constructor <;> linarith

theorem chance_le (i : I) : E.chance i ≤ 2 * E.swap.size := E.cond_upper i
  (fun j => (E.swap.majority_mem j).1)

theorem chance_nonneg (i : I) : 0 ≤ E.chance i :=
  mean_nonneg _ (fun j => (E.swap.majority_mem j).1)

theorem chance_upper (h : VeryHigh n) (hy : Close n E.swap.size) (i : I) :
    E.chance i ≤ 1/2048 := by
  linarith only [E.chance_le i,hy.upper,h.small]

/-- Boolean version of the flag for applying the local rule comparison. -/
def marked (i : I) : Bool := decide (1 / 2 ≤ E.freq i)

theorem majority_eq (i : I) : E.majority i = if E.marked i then 1 else 0 := by
  simp [majority,marked]

def rate (b : Bool) := Local.rate E.x E.marked b

theorem rate_pos (b : Bool) : 0 ≤ E.rate b := (Local.rate_mem _ _ _).1

theorem rates : E.rate false + E.rate true = 2 * E.size := by
  have h := Local.average E.x E.marked (fun _ => 1)
  simp only [mul_one] at h
  unfold size rate
  simp only [ProbDist.expect,majority_eq,mul_ite,mul_one,mul_zero]
  linarith only [h]

theorem chance_eq (i : I) :
    E.chance i = Local.chance n E.y E.swap.marked (E.x.bit i) := by
  rw [← Local.chance_sum]
  simp only [chance,ProbDist.expect,cond_eq,majority_eq,mul_ite,mul_one,mul_zero,ratio]

theorem chance_entropy (hy : E.swap.size ≤ 1 / 2) :
    side n.p (2 * E.swap.size) ≤ E.x.marginal.p.expect (fun i => binEntropy (E.chance i)) := by
  have step := Local.single_floor n (E.swap.rate_pos false) (E.swap.rate_pos true)
    (by rw [E.swap.rates]; linarith only [hy])
  rw [E.swap.rates] at step
  simp only [chance_eq]
  rw [fair_mean E.x (fun b => binEntropy (Local.chance n E.y E.swap.marked b))]
  exact step

theorem flag_singleton (h : VeryHigh n) (hy : Close n E.swap.size) :
    side n.p (2 * E.swap.size) ≤ E.x.marginal.p.expect (fun i => binEntropy (E.chance i)) :=
  E.chance_entropy (by linarith only [hy.upper,h.small])

end RareEvent
end Rati.Condensation.NoisyParity.Masks.Weak
