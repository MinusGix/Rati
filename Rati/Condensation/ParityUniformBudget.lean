/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformMarks

/-!
# Paying for silence at a marked report

An unmarked report loses a quadratic term. Splitting that term
according to the other report charges the loss to collisions
and to at most half the stray mass.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

theorem removed_le (weak : corr n ≤ 1 / 32) :
    T.removed ≤ (T.size + T.swap.size) * information n +
      (1 / 30) * (T.overlap + T.stray + T.miss + T.swap.miss) := by
  have a : T.P.expect (fun e => T.active e * log (T.ratio e)) =
      T.size * information n := T.log_mean T.mark
  have b : T.P.expect (fun e => T.swap.active e * log (T.ratio e)) =
      T.swap.size * information n := by
    have h := T.swap.log_mean T.swap.mark
    simp only [T.ratio_swap] at h
    exact h
  rw [add_mul,← a,← b]
  unfold removed overlap stray miss
  change _ ≤ _ + _ * (_ + _ + _ + T.P.expect (fun e => T.swap.active e * (1 - T.rare e)))
  simp only [← ProbDist.expect_add,← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro e
  rcases T.rare_binary e with h|h <;> rcases T.active_binary e with a|a <;>
    rcases T.swap.active_binary e with b|b <;>
    norm_num [h,a,b] <;> linarith only [(T.log_bound weak e).1,(T.log_bound weak e).2]

private def outside := T.P.expect (fun e => T.rare e * (1 - T.active e))

private theorem outside_pair :
    T.outside + T.swap.outside = T.mass + T.stray - T.overlap := by
  unfold outside mass stray overlap
  rw [swap_P,← ProbDist.expect_add,← ProbDist.expect_add,← ProbDist.expect_sub]
  apply ProbDist.expect_congr
  intro e
  change _ + T.rare e * (1 - T.swap.active e) = _
  ring

private def second := T.P.expect (fun e => T.rare e * ((1 - T.active e) * T.freq (T.row e)))

private theorem second_le (weak : corr n ≤ 1 / 32) :
    T.second ≤ 33 / 32 * (T.mass * T.swap.size) + 1 / 2 * T.stray := by
  have u : T.P.expect (fun e => T.freq (T.row e) * T.swap.active e) ≤
      33 / 32 * (T.mass * T.swap.size) := by
    have b := T.upper T.freq T.swap.mark (fun i => (T.freq_mem i).1)
      (fun j => (T.swap.mark_mem j).1)
    rw [T.mean_freq] at b
    refine b.trans (mul_le_mul_of_nonneg_right (by linarith only [weak]) ?_)
    exact mul_nonneg (T.mean_freq ▸ T.nonneg (f := fun e => T.freq (T.row e))
      fun _ => (T.freq_mem _).1) T.swap.size_nonneg
  refine le_trans ?_ (add_le_add u le_rfl)
  unfold second stray
  rw [← ProbDist.expect_const_mul,← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro e
  have p := (T.freq_mem (T.row e)).1
  rcases T.rare_binary e with h|h <;> rcases T.active_binary e with a|a <;>
    rcases T.swap.active_binary e with b|b <;> norm_num [h,a,b] <;>
    first | linarith only [p] | linarith only [T.off a]

private theorem loss_le :
    T.penalty + T.outside - 0.7 * T.second ≤ T.loss := by
  unfold penalty outside second loss active
  rw [T.rare_test (fun i => 1 - T.mark i),T.rare_test (fun i => (1 - T.mark i) * T.freq i),
    ← ProbDist.expect_add,← ProbDist.expect_const_mul,← ProbDist.expect_sub]
  apply ProbDist.expect_mono
  intro e
  rcases T.mark_binary (T.row e) with h|h
  · have l := silence_lower ⟨(T.freq_mem _).1,T.off h⟩
    rw [h]
    linarith only [l]
  simp [h]

/-- An eligible announcement is rare, affordable to both readers
and at least as good as silence for the joint reader. -/
structure Eligible : Prop where
  weak : corr n ≤ 1 / 32
  pos : 0 < T.mass
  small : T.mass ≤ 2 * information n
  first : T.ρ.given T.s T.row ≤ information n
  other : T.ρ.given T.s T.swap.row ≤ information n
  joint : 0 ≤ T.P.expect T.gain

namespace Eligible
variable {T} (h : T.Eligible)
include h

theorem swap : T.swap.Eligible := by
  refine ⟨h.weak,h.pos,h.small,h.other,h.first,?_⟩
  have u := h.joint
  rw [T.gain_eq] at u
  rw [T.swap.gain_eq,T.swap_swap,sub_right_comm]
  exact u

theorem size_cap : T.size ≤ 1 / 256 := by
  linarith only [T.size_le,h.small,info_small h.weak]

theorem total_cap : T.size + T.swap.size ≤ 1 / 128 := by
  linarith only [h.size_cap,h.swap.size_cap]

/-- The price of a miss includes the logarithm of its conditional probability. -/
theorem budget :
    T.penalty - T.miss / 30 + (T.swap.penalty - T.swap.miss / 30) + T.stray / 4 ≤
      (T.size + T.swap.size) * information n + (T.size + T.swap.size) ^ 2 := by
  have a := T.entropy_budget h.joint (by linarith only [h.small,info_small h.weak])
  have b := T.swap.second_le h.weak
  rw [T.swap_stray,T.swap_swap,T.swap_mass] at b
  have c := mul_le_mul_of_nonneg_right T.mass_le (add_nonneg T.size_nonneg T.swap.size_nonneg)
  have d := mul_le_mul_of_nonneg_right h.total_cap T.stray_nonneg
  linarith only [a,b,c,d,T.removed_le h.weak,T.overlap_le h.weak,T.second_le h.weak,
    T.loss_le,T.swap.loss_le,T.outside_pair,sq_nonneg (T.size - T.swap.size),
    sq_nonneg (T.size + T.swap.size),T.stray_nonneg]

theorem misses :
    (3 / 5) * (T.miss + T.swap.miss) + T.stray / 4 ≤
      (T.size + T.swap.size) * information n + (T.size + T.swap.size) ^ 2 := by
  linarith only [h.budget,T.penalty_least,T.swap.penalty_least,T.miss_nonneg,T.swap.miss_nonneg]

theorem nonempty : 0 < T.size + T.swap.size := by
  by_contra! small
  have eq := small.antisymm (add_nonneg T.size_nonneg T.swap.size_nonneg)
  have b := h.misses
  rw [eq] at b
  linarith only [h.pos,T.mass_le,eq,b,T.miss_nonneg,T.swap.miss_nonneg]

theorem miss_small : T.miss ≤ (T.size + T.swap.size) / 64 := by
  linarith only [h.misses,T.swap.miss_nonneg,T.stray_nonneg,
    mul_le_mul_of_nonneg_left (info_small h.weak) h.nonempty.le,
    mul_le_mul_of_nonneg_right h.total_cap h.nonempty.le,h.nonempty]

end Eligible

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak
