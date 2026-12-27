/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockDecoder
import Rati.Condensation.EquivalentAuxiliaries
import Rati.Condensation.ParityBlockPeak
import Rati.Learning.ResidualTests

/-!
# The fair bit as the common experiment at optimal tension
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

variable (n : Noise)

/-- Given a pair of hidden bits, announce their common value
on agreement with crossover probability p/(2(1-p)). On a
disagreement announce a fresh fair bit. -/
def bitChannel : Channel (Bool × Bool) Bool ℝ := (triple_push n).observe label

theorem bit_true (x : Bool × Bool) : bitChannel n x true = announce n x := by
  apply mul_left_cancel₀ ((square n).pos x).ne'
  rw [bitChannel,(triple_push n).observe_mass]
  have e := label_mass n x
  rw [triple_push n x] at e
  refine Eq.trans ?_ e
  apply Finset.sum_congr rfl
  intro a _
  simp [and_comm]

theorem bit_false (x : Bool × Bool) : bitChannel n x false = 1 - announce n x := by
  have h := (bitChannel n x).sum_eq_one
  rw [Fintype.sum_bool,bit_true] at h
  linarith only [h]

/-- The two agreement rows alone distinguish all functions of the bit. -/
theorem bit_complete : (bitChannel n).Complete := by
  intro f g h a
  have u := h (false,false)
  have v := h (true,true)
  simp only [ProbDist.expect,Fintype.sum_bool,bit_true,bit_false,announce,
    Bool.false_eq_true,↓reduceIte,sub_sub_cancel] at u v
  have b : 0 < 1 - 2*agreementFlip n.p := by
    linarith only [(flip_mem ⟨n.pos,n.small⟩).2]
  apply mul_left_cancel₀ b.ne'
  have c : f true + f false = g true + g false := by linarith only [u,v]
  cases a <;> linarith only [u,v,congrArg (agreementFlip n.p * ·) c]

/-- All optimal auxiliaries can simulate the same bit, and vice
versa. The bit is recoverable without additional randomization. -/
theorem bit_equivalent : Comparison.Equivalent (square n) read (bitChannel n) (binaryRate n.p) := by
  intro F B i j k μ z h q t
  have a := (optimum_iff n h q)
  obtain ⟨d,p,g⟩ := (extremal_iff h q).mp (a.2.mp (t.antisymm a.1))
  have r : h.observe (d ∘ q) = bitChannel n := by
    ext x y
    rw [h.observe_apply,bitChannel,(triple_push n).observe_apply,
      ← p.mass (fun a => (source a,label a))]
    rfl
  have v : Function.FactorsThrough (d ∘ q) q := fun _ _ e => congrArg d e
  rw [← r]
  exact ⟨h.dominates_of_posterior q _ (fun a => funext fun b =>
      (μ.given_eq_iff_posterior z v).mp g a b),
    ⟨_,h.observe_map q d⟩⟩

theorem bit_uniform {ε : ℝ} (e : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {F B : Type} [Fintype F] [Fintype B] [Nonempty B]
        {ν : Law F} {p : F → Bool × Bool} (h : ν.Push (square n) p) (q : F → B),
      tension ν (fun i => read i ∘ p) q ≤ binaryRate n.p + δ →
        (bitChannel n).Simulates (h.observe q) ε ∧ (h.observe q).Simulates (bitChannel n) ε :=
  Comparison.Equivalent.uniform (bit_equivalent n) e

end Rati.Condensation.NoisyParity.Words
