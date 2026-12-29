/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFittedLayer

/-!
# One guess for both readers on a fixed disagreement layer

On agreements flip the common bit at rate a. On disagreements
guess either bit with equal probability. In the deterministic table
the exceptional words may report two answers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Adaptive
open Real Set TwoReader Masks Rati.Learning Law ProbDist
open Fitted Universal

variable {n : ℕ} {u a : ℝ}

/-- Two decisions, one random bit. -/
def together (b : Bool) : BitPair := (b,b)

def trial (ha : a ∈ Ioo (0 : ℝ) 1) (z : BitPair) : Law Bool :=
  if z.1 = z.2 then
    if z.1 then toss (1-a) ⟨sub_pos.mpr ha.2,sub_lt_self 1 ha.1⟩ else toss a ha
  else Masks.uniform Bool

theorem trial_loss (ha : a ∈ Ioo (0 : ℝ) 1) (i : Bool) (z : BitPair) :
    (trial ha z).p.expect (fun b => bitLoss i z (together b)) = atPair z a (1/2) := by
  rcases z with ⟨b,d⟩
  cases i <;> cases b <;> cases d <;>
    norm_num [trial,atPair,together,toss,bitLoss,read,miss,expect,Masks.uniform,
      ProbDist.uniform_apply]

theorem trial_price (ha : a ∈ Ioo (0 : ℝ) 1) (z : BitPair) :
    klDiv (trial ha z).p (Masks.uniform Bool).p = atPair z (log 2 - binEntropy a) 0 := by
  rw [kl_as_cost]
  rcases z with ⟨b,d⟩
  cases b <;> cases d <;>
    norm_num [trial,atPair,toss,expect,Masks.uniform,ProbDist.uniform_apply,binEntropy,
      log_inv] <;> simp only [one_div,log_inv] <;> ring

theorem small_alphabet (n : ℕ) : wordOverhead n 2 2 ≤ fee n := by
  simp only [fee,wordOverhead,decisionOverhead,Cover.overhead,Nat.cast_pow,Nat.cast_ofNat]
  gcongr <;> norm_num
  exact log_pos (by simp)

theorem trial_layer (hn : 0 < n) (ha : a ∈ Ioo (0 : ℝ) 1) :
    Layer n u ((1-u)*a + u*(1/2)) ((1-u)*(log 2 - binEntropy a)) := by
  intro A _ μ z count
  have eq (x : A) : (n : ℝ) * u = CountSimulation.count (pattern (z x)) := by
    rw [← count x,by_count _ hn]
  obtain ⟨f,h,c⟩ := μ.decision_word_map (fun x j => trial ha (z x j)) (Masks.uniform Bool)
    together (fun i x j => bitLoss i (z x j))
    (fun i x j b => by unfold bitLoss miss; split <;> simp)
    z (fun i x j => by simp [bitLoss,miss])
  refine ⟨f,h.trans ?_,fun i => (c i).trans_eq ?_⟩
  · simp_rw [trial_price,fun x => pair_sum (z x) (eq x),mul_zero,add_zero]
    rw [expect_const,Fintype.card_bool]
    exact add_le_add le_rfl (small_alphabet _)
  simp_rw [trial_loss,fun x => pair_sum (z x) (eq x)]
  rw [expect_const]

end Rati.Condensation.NoisyParity.Words.Adaptive
