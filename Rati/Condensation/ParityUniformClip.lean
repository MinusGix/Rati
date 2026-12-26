/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformBudget
import Rati.Condensation.ParityFlagScale

/-!
# Counting marked reports with the opposite singleton

Clip each conditional announcement rate at a bound on the chance
of seeing a mark across the table. Only a miss at the other reader
can reduce the resulting mass below that reader's mark probability.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set
open Rati.Learning TwoReader

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E] {n : Noise}

namespace UniformModel
variable (T : UniformModel n U E S)

/-- The price of clipping a conditional probability at an upper
bound on the other reader's chance of seeing a mark. -/
theorem clipped {c : Bool × U → ℝ}
    (cap : ∀ f : Bool × U → ℝ, (∀ i, 0 ≤ f i) →
      T.P.expect (fun e => f (T.row e) * T.swap.active e) ≤
      T.P.expect (fun e => f (T.row e) * c (T.row e))) :
    T.swap.size - T.swap.miss ≤
      T.P.expect (fun e => min (T.freq (T.row e)) (c (T.row e))) := by
  let g := fun i => if T.freq i ≤ c i then (1:ℝ) else 0
  have l := cap (fun i => 1 - g i) (fun i => by unfold g; split <;> simp)
  have s : T.P.expect (fun e => T.swap.active e * T.rare e) =
      T.swap.size - T.swap.miss := by
    unfold size miss
    change _ = T.P.expect T.swap.active -
      T.P.expect (fun e => T.swap.active e * (1 - T.rare e))
    rw [← ProbDist.expect_sub]
    apply ProbDist.expect_congr
    intro e
    ring
  have a : T.P.expect (fun e => T.swap.active e * T.rare e) ≤
      T.P.expect (fun e => T.rare e * g (T.row e)) +
      T.P.expect (fun e => (1 - g (T.row e)) * T.swap.active e) := by
    rw [← ProbDist.expect_add]
    apply ProbDist.expect_mono
    intro e
    unfold g
    split
    · simpa using mul_le_of_le_one_left (T.rare_mem e).1 (T.swap.active_mem e).2
    simpa using mul_le_of_le_one_right (T.swap.active_mem e).1 (T.rare_mem e).2
  rw [← s]
  refine a.trans ((add_le_add le_rfl l).trans_eq ?_)
  rw [T.rare_test,← ProbDist.expect_add]
  apply ProbDist.expect_congr
  intro e
  by_cases h : T.freq (T.row e) ≤ c (T.row e)
  · simp [g,h]
  simp [g,h,min_eq_right (le_of_not_ge h)]

theorem clipped_constant (weak : corr n ≤ 1 / 32) :
    T.swap.size - T.swap.miss ≤
      T.P.expect (fun e => min (T.freq (T.row e)) (2 * T.swap.size)) := by
  apply T.clipped (c := fun _ => 2 * T.swap.size)
  intro f hf
  rw [ProbDist.expect_mul_const,← mul_assoc,mul_comm _ 2,mul_assoc]
  exact (T.upper f T.swap.mark hf (fun j => (T.swap.mark_mem j).1)).trans
    (mul_le_mul_of_nonneg_right (by linarith only [weak])
      (mul_nonneg (T.nonneg fun _ => hf _) T.swap.size_nonneg))

omit [Fintype U] [Nonempty U] [Fintype E] in
theorem capped_entropy {d c : ℝ} (hd : d ∈ Icc (0 : ℝ) (1 / 2))
    (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    min d c * -log c ≤ binEntropy d := by
  have lo {x : ℝ} (p : 0 < x) (lt : x ≤ c) :
      x * -log c ≤ binEntropy x := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
    linarith only [mul_le_mul_of_nonneg_left (log_le_log p lt) p.le,
      negMulLog_nonneg (show 0 ≤ 1 - x by linarith only [lt,hc.2])
        (show 1 - x ≤ 1 by linarith only [p])]
  rcases le_total d c with h | h
  · rw [min_eq_left h]
    rcases hd.1.eq_or_lt with z|p
    · simp [← z]
    exact lo p h
  rw [min_eq_right h]
  exact (lo hc.1 le_rfl).trans (binEntropy_strictMonoOn.monotoneOn
    ⟨hc.1.le,by simpa using hc.2⟩ ⟨hd.1,by simpa using hd.2⟩ h)

theorem clipped_price {c : ℝ} (hc : c ∈ Ioc (0 : ℝ) (1 / 2)) :
    (T.P.expect (fun e => min (T.freq (T.row e)) c) - T.size * c) * -log c ≤
      T.ρ.given T.s T.row := by
  refine le_trans ?_ T.entropy_lower
  unfold size
  rw [← ProbDist.expect_mul_const,← ProbDist.expect_sub,← ProbDist.expect_mul_const]
  apply ProbDist.expect_mono
  intro e
  rcases T.active_binary e with off|on
  · rw [off,zero_mul,sub_zero]
    exact capped_entropy ⟨(T.freq_mem _).1,T.off off⟩ hc
  rw [on,one_mul]
  exact (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (min_le_right _ _))
    (neg_nonneg.mpr (log_nonpos hc.1.le (by linarith only [hc.2])))).trans
    (binEntropy_nonneg (T.freq_mem _).1 (T.freq_mem _).2)

namespace Eligible
variable {T} (h : T.Eligible)
include h

private theorem larger (big : T.size ≤ T.swap.size) : T.swap.size < 2 * scale n := by
  have p := (scale_mem n).1
  by_contra! many
  have q : 0 < 2 * T.swap.size := by linarith only [many,p]
  have t : 2 * T.swap.size ≤ 1 / 4 := by linarith only [h.swap.size_cap]
  have k := T.clipped_constant h.weak
  have l := h.swap.miss_small
  rw [T.swap_swap] at l
  have low := T.clipped_price ⟨q,show 2 * T.swap.size ≤ 1 / 2 by linarith only [t]⟩
  have m : 0.95 * T.swap.size * -log (2 * T.swap.size) ≤ information n := by
    refine le_trans ?_ (low.trans h.first)
    apply mul_le_mul_of_nonneg_right _ (by linarith only [log_small q t])
    linarith only [k,l,big,q,mul_le_mul_of_nonneg_right h.size_cap q.le]
  have a := envelope_gap (show 0 < 2 * (2 * scale n) by positivity) q
  rw [envelope_eq,envelope_eq,log_mul two_ne_zero (by positivity : 2 * scale n ≠ 0),
    log_mul two_ne_zero p.ne'] at a
  have u := mul_nonneg (sub_nonneg.mpr many) (show 0 ≤ -log (2 * T.swap.size) - 1 by
    linarith only [log_small q t])
  have d : 8 ≤ -log (scale n) := VeryHigh.deep h.weak
  have eq := scale_eq n
  rw [envelope_eq] at eq
  linarith only [m,a,u,eq,mul_le_mul_of_nonneg_left ln_two.2 p.le,
    mul_le_mul_of_nonneg_left d p.le,p]

/-- Fewer than two atoms can be marked on either side once the
report mass reaches the information scale. -/
theorem few : T.size < 2 * scale n := by
  rcases le_total T.size T.swap.size with a|a
  · exact a.trans_lt (h.larger a)
  exact h.swap.larger a

end Eligible

def Single (j : Bool × U) : Prop := T.mark j = 1 ∧ ∀ i, i ≠ j → T.mark i = 0

theorem single_average {j : Bool × U} (h : T.Single j) (f : Bool × U → ℝ) :
    T.P.expect (fun e => T.active e * f (T.row e)) = reportMass U * f j := by
  rw [show T.P.expect (fun e => T.active e * f (T.row e)) = _
    from T.average (fun i => T.mark i * f i),Finset.sum_eq_single j]
  · rw [h.1,one_mul]
  · intro i _ ne
    rw [h.2 i ne,zero_mul,mul_zero]
  simp

theorem single_size {j : Bool × U} (h : T.Single j) : T.size = reportMass U := by
  simpa only [mul_one,size] using T.single_average h (fun _ => 1)

theorem empty_or_single (h : T.Eligible) (large : scale n ≤ reportMass U) :
    (∀ i, T.mark i = 0) ∨ ∃ j, T.Single j := by
  classical
  by_cases no : ∀ i, T.mark i = 0
  · exact .inl no
  push Not at no
  obtain ⟨j,hj⟩ := no
  have on := (T.mark_binary j).resolve_left hj
  refine .inr ⟨j,on,fun i ne => ?_⟩
  rcases T.mark_binary i with z|e
  · exact z
  have b : (∑ k ∈ ({i,j} : Finset (Bool × U)), reportMass U * T.mark k) ≤ T.size := by
    unfold size active
    rw [T.average]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun k _ _ => mul_nonneg (reportMass_pos U).le (T.mark_mem k).1)
  rw [Finset.sum_pair ne,on,e] at b
  linarith only [b,h.few,large]

end UniformModel
end Rati.Condensation.NoisyParity.Masks.Weak
