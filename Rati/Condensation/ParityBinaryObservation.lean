/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryQuiet
import Rati.Condensation.ParitySilencePenalty
import Rati.Condensation.ParityHiddenFlags

/-!
# Recovering the majority flags of a stochastic label

Keep the two sets of marked lines as an ordinary rare event. With
small widths its own majority flags are exactly the original decisions.
The actual label probabilities are an observation of those flags.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
    (T : Channel n I J S)

abbrev tag := T.mark (1/2)
abbrev size := T.width (1/2)

theorem tag_cases (i : I) : T.tag i = 0 ∨ T.tag i = 1 := by
  unfold tag mark
  split <;> simp

theorem size_nn : 0 ≤ T.size := T.width_nn _

theorem size_le : T.size ≤ 2 * T.mass := by
  rw [← mean_freq,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro i
  unfold mark
  split <;> linarith [(T.freq_mem i).1]

def kept : RareEvent n I J where
  x := T.x
  y := T.y
  d w := T.tag w.1 + T.swap.tag w.2 - T.tag w.1 * T.swap.tag w.2
  binary w := by
    rcases T.tag_cases w.1 with h|h <;> rcases T.swap.tag_cases w.2 with k|k <;> simp [h,k]

theorem kept_swap : T.swap.kept = T.kept.swap := by
  unfold kept RareEvent.swap
  congr 1
  funext w
  change T.swap.tag w.1 + T.tag w.2 - T.swap.tag w.1 * T.tag w.2 =
    T.tag w.2 + T.swap.tag w.1 - T.tag w.2 * T.swap.tag w.1
  ring

def chance (i : I) := (T.grid.cond i).expect T.swap.tag

theorem chance_cap (i : I) : T.chance i ≤ (1 + corr n) * T.swap.size := by
  rw [chance,size,width,← ProbDist.expect_const_mul]
  apply Finset.sum_le_sum
  intro j _
  rw [RareEvent.cond_eq,mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (T.grid.ratio_mem (i,j)).2 (T.swap.mark_mem _ j).1) (T.y.marginal.p.nonneg j)

theorem tag_eq_of_small (s : T.swap.size < 1 / 4) (i : I) : T.kept.majority i = T.tag i := by
  have h := T.grid.cond_upper i (fun j => (T.swap.mark_mem (1/2) j).1)
  change T.chance i ≤ 2 * T.swap.size at h
  have f : T.kept.freq i = T.tag i + T.chance i - T.tag i * T.chance i := by
    change (T.grid.cond i).expect (fun j =>
      T.tag i + T.swap.tag j - T.tag i * T.swap.tag j) = _
    simp only [ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const,
      ProbDist.expect_const_mul,chance]
  rw [RareEvent.majority,f]
  rcases T.tag_cases i with a|a
  · rw [a,ite_eq_right (by linarith only [s,h])]
  rw [a,ite_eq_left (by linarith)]

variable (s : T.size + T.swap.size ≤ 0.14)
include s

theorem tag_eq (i : I) : T.kept.majority i = T.tag i :=
  T.tag_eq_of_small (by linarith only [s,T.size_nn]) i

theorem col_eq (j : J) : T.kept.swap.majority j = T.swap.tag j := by
  rw [← T.kept_swap]
  exact T.swap.tag_eq (by rw [add_comm]; exact s) j

theorem size_eq : T.kept.size = T.size :=
  congrArg T.x.marginal.p.expect (funext (T.tag_eq s))

theorem col_size_eq : T.kept.swap.size = T.swap.size :=
  congrArg T.y.marginal.p.expect (funext (T.col_eq s))

theorem chance_eq (i : I) : T.kept.chance i = T.chance i :=
  congrArg (T.grid.cond i).expect (funext (T.col_eq s))

omit s in
def reading (h : T.size + T.swap.size ≤ 0.14) : T.kept.Observation where
  d := T.d
  d_mem := T.d_mem
  rows i := by rw [T.tag_eq h]; change _ = if 1/2 ≤
                  (T.grid.cond i).expect (fun j => T.d (i,j)) then 1 else 0
               rw [T.cond_d]; rfl
  cols j := by rw [T.col_eq h]; change _ = if 1/2 ≤
                  (T.swap.grid.cond j).expect (fun i => T.swap.d (j,i)) then 1 else 0
               rw [T.swap.cond_d]; rfl

theorem reading_freq (i : I) : (T.reading s).freq i = T.freq i := T.cond_d _

theorem reading_charge : (T.reading s).rowEntropy = T.charge T.z := by
  simp only [RareEvent.Observation.rowEntropy,reading_freq,freq,sub_sub_cancel]
  rfl

theorem reading_room : (T.reading s).silence + T.room = T.joint := by
  have b : (T.reading s).swap.rowEntropy = T.swap.charge T.z := by
    have e (j : J) : (T.reading s).swap.freq j = T.swap.freq j := T.swap.cond_d _
    simp only [RareEvent.Observation.rowEntropy,e,freq,sub_sub_cancel]
    rfl
  rw [RareEvent.Observation.silence,T.reading_charge s,b]
  change T.P.expect (fun w => (1 - T.d w) * log (T.grid.ratio w)) +
    T.charge T.z + T.swap.charge T.z - negMulLog (1 - T.P.expect T.d) + T.room = _
  simp only [sub_mul,one_mul,ProbDist.expect_sub,T.grid.mean_info,T.mean_d,room]
  ring

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
