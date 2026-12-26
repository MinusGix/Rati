/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDoubleTable
import Rati.Condensation.ParityDecoderBound

/-!
# Two positions strictly improve the gate at every noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

/-- If the common message predicts even the first bit word as well
as copying the second word does, the joint term cannot bind above
the two individual terms. -/
theorem objective_of_prediction {E B : Type} [Fintype E] {μ : Law E} {k : ℕ}
    {z : E → Fin k → Pair} (push : μ.Push ((square n).iid k) z)
    (s : E → B) (d : B → Fin k → Bool)
    (bound : μ.mistakes (words k read false ∘ z) s d ≤ k * n.p) :
    objective μ (fun i => words k read i ∘ z) s =
      max (μ.given s (words k read false ∘ z)) (μ.given s (words k read true ∘ z)) := by
  let x := words k read false ∘ z
  have h := μ.word_prediction x s d (p := n.p) ⟨n.pos,by linarith only [n.small]⟩
  have m : μ.H x = k * log 2 := by
    unfold x
    rw [push.H,words,Law.iid_H,fair]
  have i := info_pull push (words k read)
  rw [info_words,square_info] at i
  rw [objective]
  apply max_eq_left
  refine le_trans ?_ (le_max_right _ _)
  rw [i]
  have b : μ.mistakes x s d ≤ k * n.p := bound
  change _ + μ.given s x + _ - _ ≤ _
  linarith only [μ.given_swap s x,h,m,
    mul_nonpos_of_nonneg_of_nonpos (log_gap n).le (sub_nonpos.mpr b)]

/-- Twice the one-pair gate cost minus the two-pair cost, expressed
as the information in a biased bit relative to a fair one. -/
theorem saving :
    binEntropy n.p - fee n.p =
      (1-n.p)/2 * (log 2 - binEntropy ((1-n.p)/2)) := by
  have a : 0 < 1-n.p := by linarith only [n.small]
  have b := add_pos zero_lt_one n.pos
  rw [fee,binEntropy,binEntropy,binEntropy]
  simp only [log_inv,show 1-n.p^2 = (1-n.p)*(1+n.p) by ring,
    show 1-(1-n.p)/2 = (1+n.p)/2 by ring,log_pow,log_mul a.ne' b.ne',
    log_div a.ne' two_ne_zero,log_div b.ne' two_ne_zero]
  push_cast
  ring

theorem below_gate : fee n.p < binEntropy n.p := by
  have m := binEntropy_strictMonoOn
    (show (1-n.p)/2 ∈ Icc (0 : ℝ) (2⁻¹) by
      constructor <;> linarith only [n.pos,n.small])
    (show (2:ℝ)⁻¹ ∈ Icc 0 (2⁻¹) by constructor <;> norm_num)
    (by linarith only [n.pos])
  rw [binEntropy_two_inv] at m
  rw [← sub_pos,saving]
  exact mul_pos (by linarith only [n.small]) (sub_pos.mpr m)

/-- No private masks required. This deterministic four-label
forecast has the gate's accuracy at strictly lower cost. -/
theorem gate_comparison :
    objective ((square n).iid 2) (words 2 read) encode = fee n.p ∧
    fee n.p < binEntropy n.p ∧
    ∀ i, ((square n).iid 2).mistakes (words 2 read i) encode forecast = n.p := by
  refine ⟨?_,below_gate n,mistakes n⟩
  have h := objective_of_prediction n ((square n).iid 2).push_id encode forecast
    (by rw [Function.comp_id,mistakes]; norm_num; linarith only [n.pos])
  simpa only [Function.comp_id,given,max_self] using h

theorem block_two : blockValue (square n) read 2 < binEntropy n.p := by
  have d := raw_decodes (words 2 read) encode
  have h := best_le (x := words 2 read) ((square n).iid 2).push_id d
  simp only [Function.comp_id,raw_worst,(gate_comparison n).1] at h
  exact h.trans_lt (below_gate n)

end Rati.Condensation.NoisyParity.Words.Double
