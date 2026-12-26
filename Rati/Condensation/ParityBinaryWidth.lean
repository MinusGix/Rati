/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryObservation

/-!
# Small majority flags at high noise

A majority decision predicts silence incorrectly with probability
at most its singleton entropy divided by twice log two. The two
decisions also have to agree with each other.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

private def mistake (w : I × J) :=
  T.d w * (1 - T.tag w.1) + (1 - T.d w) * T.tag w.1

private theorem mistakes : 2 * log 2 * T.P.expect T.mistake ≤ T.cost := by
  rw [T.grid.mean_row,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro i
  apply le_trans _ (show binEntropy (T.freq i) ≤ entropy (T.line i) from freq_le _ _)
  simp only [mistake,ProbDist.expect_add,ProbDist.expect_mul_const,ProbDist.expect_sub,
    ProbDist.expect_const,T.cond_d]
  rw [mul_right_comm]
  by_cases h : 1/2 ≤ T.freq i
  · rw [show T.tag i = 1 from ite_eq_left h,sub_self,mul_zero,zero_add,mul_one]
    rw [← binEntropy_one_sub (T.freq i)]
    exact binary_chord (sub_nonneg.mpr (T.freq_mem i).2) (by linarith only [h])
  rw [show T.tag i = 0 from ite_eq_right h,sub_zero,mul_zero,add_zero,mul_one]
  exact binary_chord (T.freq_mem i).1 (not_le.mp h).le

theorem mass_le_size (h : High n) (a : T.cost ≤ information n) :
    T.mass ≤ T.size + 0.061 := by
  have d : T.mass ≤ T.size + T.P.expect T.mistake := by
    rw [← T.mean_d,show T.size = _ from (T.grid.mean_fst T.tag).symm,← ProbDist.expect_add]
    apply ProbDist.expect_mono
    intro w
    change T.d w ≤ T.tag w.1 + _
    rcases T.tag_cases w.1 with r|r <;> rw [mistake,r] <;> linarith only [(T.d_mem w).2]
  by_contra! lt
  linarith only [d,lt,T.mistakes,a,h.cap,
    mul_le_mul_of_nonneg_right ln_two.1 (show 0 ≤ T.P.expect T.mistake by linarith)]

private theorem disagreement :
    T.size + T.swap.size - 2 * (1 + corr n) * T.size * T.swap.size ≤
      T.P.expect T.mistake + T.swap.P.expect T.swap.mistake := by
  have b : T.P.expect (fun w => T.tag w.1 * T.swap.tag w.2) ≤
      (1 + corr n) * T.size * T.swap.size := by
    rw [T.grid.mean_row,mul_right_comm,mul_assoc,mul_comm T.swap.size T.size,
      mul_left_comm,size,width,← ProbDist.expect_mul_const]
    apply ProbDist.expect_mono
    intro i
    simp only [ProbDist.expect_const_mul]
    exact mul_le_mul_of_nonneg_left (T.chance_cap i) (T.mark_mem _ i).1
  have a (w : I × J) : T.tag w.1 + T.swap.tag w.2 - 2 * (T.tag w.1 * T.swap.tag w.2) ≤
      T.mistake w + T.swap.mistake w.swap := by
    simp only [mistake,Prod.fst_swap,show T.swap.d w.swap = T.d w by rfl]
    rcases T.tag_cases w.1 with u|u <;> rcases T.swap.tag_cases w.2 with v|v <;>
      rw [u,v] <;> linarith only [(T.d_mem w).1,(T.d_mem w).2]
  have l := T.P.expect_mono a
  simp only [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const_mul,
    T.grid.mean_fst,T.grid.mean_snd] at l
  rw [show T.swap.P.expect T.swap.mistake = _ from T.grid.mean_swap T.swap.mistake]
  change T.size + T.swap.size - 2 * T.P.expect (fun w => T.tag w.1 * T.swap.tag w.2) ≤ _ at l
  linarith only [b,l]

theorem sum_cap (h : High n) (m : T.mass ≤ 2 * information n)
    (a : T.cost ≤ information n) (b : T.swap.cost ≤ information n) :
    T.size + T.swap.size ≤ 0.14 := by
  have d : T.P.expect T.mistake + T.swap.P.expect T.swap.mistake ≤ 0.121 := by
    by_contra! lt
    have pos : 0 ≤ T.P.expect T.mistake + T.swap.P.expect T.swap.mistake := by linarith
    linarith only [T.mistakes,T.swap.mistakes,a,b,h.cap,lt,
      mul_le_mul_of_nonneg_right ln_two.1 pos]
  have s : T.size + T.swap.size ≤ 2/3 := by
    linarith only [T.size_le,T.swap.size_le,T.swap_mass,m,h.cap]
  have u := mul_le_mul_of_nonneg_right h.bound (mul_nonneg T.size_nn T.swap.size_nn)
  by_contra! lt
  linarith only [T.disagreement,d,u,sq_nonneg (T.size - T.swap.size),
    mul_nonneg (sub_nonneg.mpr lt.le) (sub_nonneg.mpr s),lt]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
