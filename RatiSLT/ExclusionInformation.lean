/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExclusionDecision

/-! # Exactly how much can the exclusion experiment reveal?

With d equiprobable states, any nominated state produces a binary
answer whose positive probability is 1/d. Knowing the answer raises
the probability of guessing the state to 2/d. Avoidance can be
perfect even when the probability of identification is very small.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Exclusion
open Rati.Learning MeasureTheory Set Filter BinaryEvidence ProbePlan Channel Rati.Math
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] [DecidableEq Θ] {k : ℕ} {t : Row k → Θ}
    {H : ProbePlan} {π : ProbDist Θ ℝ}

omit [DecidableEq Θ] in
theorem start_posterior (π : ProbDist Θ ℝ) (a : Row k) :
    (recordChannel start (fun _ => 1) k).reversal π a = π := by
  obtain ⟨i, hi⟩ := π.exists_pos
  have he : (recordChannel start (fun _ : Θ => 1) k).marginal π a =
      (fixed (fun _ => 0)).law 1 k a := by
    simp only [recordChannel, start, marginal_apply, ← Finset.sum_mul,
      π.sum_eq_one, one_mul]
  rw [reversal_of_pos (record_marginal_pos start (fun _ => 1) hi a)]
  ext j
  rw [posterior_apply, he]
  exact mul_div_cancel_right₀ _ ((fixed (fun _ => 0)).law_pos 1 a).ne'

theorem bit_entropy (π : ProbDist Θ ℝ) (t : Row k → Θ) (a : Row k) :
    entropy (π.map (questionBit t a)) = Real.binEntropy (π (t a)) := by
  let p := π.map (questionBit t a)
  have ht : p true = π (t a) := by simp [p, questionBit]
  have hf : p false = 1 - π (t a) := by
    have h := p.sum_eq_one
    rw [Fintype.sum_bool, ht] at h
    linarith
  change entropy p = _
  rw [entropy, Fintype.sum_bool, ht, hf, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

variable [Nontrivial Θ]

theorem bit_guess (t : Row k → Θ) (a : Row k) :
    (Channel.ofDet (questionBit t a)).bayesValue ProbDist.uniform guess =
      2 / (Fintype.card Θ : ℝ) := by
  have hn : 0 < (Fintype.card Θ : ℝ) := by positivity
  have hs (b : Bool) : ∃ i, questionBit t a i = b := by
    cases b
    · obtain ⟨i, hi⟩ := exists_ne (t a)
      exact ⟨i, by simp [questionBit, hi]⟩
    exact ⟨t a, by simp [questionBit]⟩
  have hv (b : Bool) : (finMax fun i => if b = questionBit t a i then
      (Fintype.card Θ : ℝ)⁻¹ else 0) = (Fintype.card Θ : ℝ)⁻¹ := by
    obtain ⟨i, hi⟩ := hs b
    refine le_antisymm (finMax_le_iff.mpr (fun j => ?_)) ?_
    · split <;> first | exact le_rfl | positivity
    exact le_trans (by rw [ite_eq_left hi.symm]) (le_finMax _ i)
  rw [bayesValue, optimum_sum]
  simp only [Channel.ofDet_apply, weighted, guess, ProbDist.uniform_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true, ite_mul, one_mul,
    zero_mul, hv, Fintype.sum_bool]
  ring

theorem guess_limit (hb : H.Bounded) (hg : H.FairGrowth) (t : Row k → Θ) :
    Tendsto (fun n => (records H t n).bayesValue ProbDist.uniform guess) atTop
      (𝓝 (2 / (Fintype.card Θ : ℝ))) := by
  have he := followup_value ProbDist.uniform start hb hg (encodes t) guess
  dsimp only at he
  simp only [start_posterior, bit_guess, ProbDist.expect_const] at he
  exact he

theorem information_limit (hb : H.Bounded) (hg : H.FairGrowth) (t : Row k → Θ) :
    Tendsto (fun n => mutualInfo ProbDist.uniform (records H t n)) atTop
      (𝓝 (Real.binEntropy (1 / (Fintype.card Θ : ℝ)))) := by
  have he := followup_information ProbDist.uniform start hb hg (encodes t)
  dsimp only at he
  have hz : mutualInfo ProbDist.uniform (recordChannel (Θ := Θ) start (fun _ => 1) k) = 0 :=
    mutualInfo_const_eq_zero _ ((fixed (fun _ => 0)).law 1 k)
  simp only [hz, start_posterior, bit_entropy, ProbDist.uniform_apply, ProbDist.expect_const,
    zero_add, one_div] at he ⊢
  exact he

end Rati.SLT.DiscountProbe.Exclusion
