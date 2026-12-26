/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryWidth

/-!
# Only erased flags can reduce singleton costs

Credit a line with the entropy of the opposite flag. For marked
lines also keep their actual entropy. This term will be essential
when the flags meet in a single cell.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

def loss :=
  T.P.expect (fun w => (1 - T.d w) * (1 - T.tag w.1) * T.swap.tag w.2)

theorem loss_nn : 0 ≤ T.loss :=
  mean_nonneg _ fun w => mul_nonneg (mul_nonneg (sub_nonneg.mpr (T.d_mem w).2)
    (sub_nonneg.mpr (T.mark_mem _ w.1).2)) (T.swap.mark_mem _ w.2).1

def averageFlag := T.x.marginal.p.expect (fun i => binEntropy (T.chance i))

def markedCost := T.x.marginal.p.expect (fun i => T.tag i * entropy (T.line i))

def markedFlag := T.x.marginal.p.expect (fun i => T.tag i * binEntropy (T.chance i))

theorem markedCost_nn : 0 ≤ T.markedCost := mean_nonneg _ fun i =>
  mul_nonneg (T.mark_mem _ i).1 ((binEntropy_nonneg (T.freq_mem i).1
    (T.freq_mem i).2).trans (freq_le _ _))

variable (s : T.size + T.swap.size ≤ 0.14)
include s

theorem loss_eq : (T.reading s).hiddenMass = T.loss := by
  apply congrArg T.P.expect
  funext w
  rw [RareEvent.Observation.hidden,T.tag_eq s,T.col_eq s]
  rfl

theorem both_losses : T.loss + T.swap.loss ≤ (T.reading s).erasure := by
  have e : (T.reading s).swap.hiddenMass = T.swap.loss := by
    apply congrArg T.swap.P.expect
    funext w
    rw [RareEvent.Observation.hidden,show T.kept.swap.swap = T.kept by rfl,
      T.tag_eq s,T.col_eq s]
    rfl
  rw [← T.loss_eq s,← e]
  exact (T.reading s).hidden_total

theorem side_le_average : side n.p (2 * T.swap.size) ≤ T.averageFlag := by
  have r := T.kept.chance_entropy (by rw [T.col_size_eq s]; linarith only [s,T.size_nn])
  simp only [T.chance_eq s,T.col_size_eq s] at r
  exact r

theorem flag_cost (h : High n) (pos : 0 < T.swap.size) :
    T.averageFlag + T.markedCost ≤ T.cost + T.markedFlag + lossFactor T.swap.size * T.loss := by
  have hy : T.kept.swap.size ∈ Ioc (0 : ℝ) 0.14 := by
    rw [T.col_size_eq s]
    exact ⟨pos,by linarith only [s,T.size_nn]⟩
  rw [← T.loss_eq s,← RareEvent.Observation.hidden_mean]
  change _ ≤ _ + _ + lossFactor T.swap.size *
    T.x.marginal.p.expect (fun i => (T.grid.cond i).expect (fun j => (T.reading s).hidden (i,j)))
  unfold averageFlag markedCost cost markedFlag
  rw [← ProbDist.expect_const_mul,← ProbDist.expect_add,← ProbDist.expect_add,← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro i
  rcases lt_or_ge (T.freq i) (1/2) with off|on
  · have r := (T.reading s).unflagged_cost h hy i (by rw [T.reading_freq s]; exact off)
    rw [T.chance_eq s,T.col_size_eq s,T.reading_freq s] at r
    simp only [show T.tag i = 0 from ite_eq_right off.not_ge,zero_mul,add_zero]
    exact sub_le_iff_le_add.mp (r.trans (freq_le _ _))
  simp only [RareEvent.Observation.hidden,T.tag_eq s,show T.tag i = 1 from ite_eq_left on,
    sub_self,mul_zero,zero_mul,ProbDist.expect_const,one_mul,add_zero]
  exact le_of_eq (add_comm _ _)

theorem coarse_cost (h : High n) (pos : 0 < T.swap.size) :
    side n.p (2 * T.swap.size) - T.size * markCost n T.swap.size -
      lossFactor T.swap.size * T.loss ≤ T.cost := by
  have b : T.markedFlag ≤ T.size * markCost n T.swap.size := by
    rw [size,width,← ProbDist.expect_mul_const]
    apply ProbDist.expect_mono
    intro i
    apply mul_le_mul_of_nonneg_left _ (T.mark_mem _ i).1
    have d : 0 ≤ T.chance i := mean_nonneg _ (fun j => (T.swap.mark_mem _ j).1)
    have c := T.chance_cap i
    have lo : (1 + corr n) * T.swap.size ≤ 2⁻¹ := by
      linarith only [s,T.size_nn,mul_le_mul_of_nonneg_right h.bound pos.le]
    exact binEntropy_strictMonoOn.monotoneOn ⟨d,c.trans lo⟩ ⟨d.trans c,lo⟩ c
  linarith only [T.flag_cost s h pos,T.markedCost_nn,T.side_le_average s,b]

theorem penalty (h : High n) {c : ℝ} (nn : 0 ≤ c)
    (le : c ≤ 1 / 2 + log (1 - (T.size + T.swap.size))) :
    Priority.joint n.p (2 * T.size) (2 * T.swap.size) + c * (T.loss + T.swap.loss) +
      T.room ≤ T.joint := by
  have a := (T.reading s).silence_penalty h
    (by rw [T.size_eq s,T.col_size_eq s]; exact s)
  rw [T.size_eq s,T.col_size_eq s] at a
  linarith only [a,T.reading_room s,(T.reading s).stray_nonneg,
    mul_le_mul_of_nonneg_left (T.both_losses s) nn,
    mul_le_mul_of_nonneg_right le (T.reading s).erasure_nonneg]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
