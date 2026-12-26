/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockLink
import Rati.Condensation.WordPrediction
import Rati.Condensation.BlockStability

/-!
# Cost of beating the crossover error from the shared message
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

theorem conditional (i : Bool) :
    (square n).given (read i) (read (!i)) = binEntropy n.p := by
  cases i
  · change (square n).given Prod.fst Prod.snd = _
    rw [column_sum]; norm_num
  change (square n).given Prod.snd Prod.fst = _
  rw [edge_sum]; norm_num

/-- Conversion from excess in nats to potential improvement in mean
bit error. The constant is independent of the word length. -/
def sensitivity :=
  (log 2 - binEntropy n.p) / (binaryRate n.p * (log (1-n.p) - log n.p))

theorem log_gap : 0 < log (1-n.p) - log n.p :=
  sub_pos.mpr (log_lt_log n.pos (by linarith only [n.small]))

theorem sensitivity_pos : 0 < sensitivity n := by
  have h := binEntropy_strictMonoOn
    (show n.p ∈ Icc (0 : ℝ) (2⁻¹) from ⟨n.pos.le,by linarith only [n.small]⟩)
    (show (2:ℝ)⁻¹ ∈ Icc 0 (2⁻¹) from ⟨by norm_num,le_rfl⟩) (by linarith only [n.small])
  rw [binEntropy_two_inv] at h
  exact div_pos (sub_pos.mpr h) (mul_pos (rate_pos n) (log_gap n))

variable {E B X : Type} [Fintype E] {μ : Law E} {k : ℕ}
    {z : E → Fin k → Bool × Bool} {q : E → B}

theorem prediction_floor (push : μ.Push ((square n).iid k) z) (hk : 0 < k)
    {v : ℝ} (cost : tension μ (fun i => words k read i ∘ z) q ≤ v)
    (i : Bool) (d : B → Fin k → Bool) :
    k * n.p - sensitivity n * (v - k * binaryRate n.p) ≤
      μ.mistakes (words k read i ∘ z) q d := by
  let x := fun i => words k read i ∘ z
  have s := (private_stability μ x q cost i).1
  have e : info μ x = info ((square n).iid k) (words k read) := info_pull push _
  have r : singleRate μ x = k * binaryRate n.p := by
    rw [singleRate_refinement _ _ push (fun _ _ _ h => h) e.le,singleRate_words,rate_eq]
  have c : μ.given (x i) (x (!i)) = k * binEntropy n.p :=
    (push.given (words k read i) (words k read (!i))).trans
      (((square n).iid_given k (read i) (read (!i))).trans
        (congrArg ((k : ℝ) * ·) (conditional n i)))
  rw [r,e,c,info_words,square_info] at s
  have pos : 0 < (k : ℝ) := by exact_mod_cast hk
  have t := μ.word_prediction (x i) q d (p := n.p) ⟨n.pos,by linarith only [n.small]⟩
  have a := mul_le_mul_of_nonneg_left t (mul_pos pos (rate_pos n)).le
  rw [sensitivity,div_mul_eq_mul_div,sub_le_comm,le_div_iff₀ (mul_pos (rate_pos n) (log_gap n))]
  apply le_of_mul_le_mul_left _ pos
  linarith only [a,s]

/-- The lower bound charges the worst actual excess, allowing any
decodable slots and extra private observations that preserve information. -/
theorem decoder_bound (push : μ.Push ((square n).iid k) z) (hk : 0 < k)
    {x : Bool → E → X} (refines : ∀ i, Function.FactorsThrough (words k read i ∘ z) (x i))
    (same : info μ x ≤ info ((square n).iid k) (words k read))
    {Y : Finset Bool → Type} {a : (A : Finset Bool) → E → Y A} (dec : Decodes x a)
    (i : Bool) (d : Y Finset.univ → Fin k → Bool) :
    k * n.p - sensitivity n * (worst μ x a - k * binaryRate n.p) ≤
      μ.mistakes (words k read i ∘ z) (a Finset.univ) d :=
  prediction_floor n push hk
    ((tension_refinement μ _ refines (same.trans_eq (info_pull push _).symm)).trans
      ((tension_le _ _ _).trans (lower μ dec))) i d

end Rati.Condensation.NoisyParity.Words
