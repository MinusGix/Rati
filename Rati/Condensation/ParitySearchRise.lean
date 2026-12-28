/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchRange
import Rati.Condensation.ParityTrialMove
import Rati.Condensation.ParityMarkSecant

/-!
# The two budget marks peak with the value

To the left of the crossing the marks are the ones that spend both
gate budgets. They grow strictly even though the gate itself does
not need a mask.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

variable {n m : Noise} {x y : ℝ}

theorem as_half (h : y ∈ domain) : y ∈ Icc (0 : ℝ) (1 / 2) :=
  ⟨h.1,by linarith only [h.2]⟩

/-- Concavity along the ray from zero avoids an unbounded slope
when the later mark tends to zero. -/
theorem common_drop (up : n.p ≤ m.p) (hy : y ∈ domain) :
    binEntropy ((1-n.p)*y) - binEntropy ((1-m.p)*y) ≤ 2 * (m.p-n.p) := by
  have p : 0 < 1-n.p := by linarith only [n.small]
  have k : (1-n.p)*y ∈ Icc (0 : ℝ) 1 := ⟨mul_nonneg p.le hy.1,
    (mul_le_of_le_one_left hy.1 (sub_le_self _ n.pos.le)).trans (unit hy).2⟩
  let a := (1-m.p)/(1-n.p)
  have s : 0 ≤ 1-a := sub_nonneg.mpr ((div_le_one p).mpr (sub_le_sub_left up _))
  have t : 0 ≤ a := div_nonneg (by linarith only [m.small]) p.le
  have l := strictConcave_binEntropy.concaveOn.2 k (left_mem_Icc.mpr zero_le_one) t s (by ring)
  have e : a * (1-n.p) = 1-m.p := div_mul_cancel₀ _ p.ne'
  simp only [smul_eq_mul,mul_zero,binEntropy_zero,add_zero, ← mul_assoc,e] at l
  have b := (binEntropy_le_log_two (p := (1-n.p)*y)).trans
    (Weak.ln_two.2.trans (by norm_num : (0.6932:ℝ) ≤ 1))
  linarith only [l,mul_le_mul_of_nonneg_left b s,
    mul_le_mul_of_nonneg_right n.small.le s,e]

theorem left_growth (up : n.p ≤ m.p) (hx : x ∈ domain) (hy : y ∈ domain) :
    left m.p x y - left n.p x y ≤
      (binEntropy m.p - binEntropy n.p + (m.p-n.p)) / 6 := by
  have v := (carry_trial up (as_half hy) (as_half hy)).2.2.1
  have d := binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up
  unfold left
  unfold side at v
  linarith only [v,mul_le_mul_of_nonneg_left (common_drop up hy) hx.1,
    mul_le_mul_of_nonneg_right hy.2 (sub_nonneg.mpr d),
    mul_le_mul_of_nonneg_right hx.2 (sub_nonneg.mpr up)]

private theorem slower (up : n.p < m.p) (low : m.p ≤ star.p)
    (hx : x ∈ domain) (hy : y ∈ domain) :
    left m.p x y - left n.p x y < gate m - gate n := by
  have a := entropy_step zero_lt_two n.pos.le up.le (by linarith only [low,star.hp.2])
  rw [gate,gate]
  linarith only [left_growth up.le hx hy,a,mul_le_mul_of_nonneg_right Weak.ln_two.1
    (sub_nonneg.mpr up.le),up]

theorem rises (up : n.p < m.p) (low : m.p ≤ star.p) :
    first n < first m ∧ other n < other m := by
  have a := slower up low (first_mem n) (other_mem n)
  have b := slower up low (show (0:ℝ) ∈ domain by norm_num [domain]) (first_mem n)
  have u : optimum n = gate n := (optimum_eq_pinScore _).trans (pinScore_before n
    (up.le.trans low))
  have v : optimum m = gate m := (optimum_eq_pinScore _).trans (pinScore_before m low)
  rw [left_zero,left_zero,(equal n).1,u] at b
  rw [(equal n).2.1,u] at a
  have a' : left m.p (first n) (other n) < optimum m := by linarith only [a,v]
  have b' : side m.p (first n) < optimum m := by linarith only [b,v]
  obtain ⟨l,r⟩ := marks_le m (budget m) (unit (first_mem n)) (unit (other_mem n)) b'.le a'.le
  refine ⟨l.lt_of_ne ?_,r.lt_of_ne ?_⟩
  · exact fun e => b'.ne ((congrArg (side m.p) e).trans (equal m).1)
  intro e
  apply a'.not_ge
  rw [← (equal m).2.1,show other n = other m from e]
  exact left_anti m l (unit (other_mem m))

theorem maxima (n : Noise) : first n ≤ star.q ∧ other n ≤ star.r := by
  rcases lt_or_ge n.p star.p with low|high
  · have a := rises (m := crossingNoise) low le_rfl
    unfold first other at a
    rw [optimum_eq_pinScore crossingNoise,crossing_marks.1,crossing_marks.2] at a
    exact ⟨a.1.le,a.2.le⟩
  rw [first,other,optimum_eq_pinScore]
  exact marks_le_star high

end Rati.Condensation.NoisyParity.Masks.Priority.Search
