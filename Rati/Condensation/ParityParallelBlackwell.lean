/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRealize
import Rati.Learning.Disclosure

/-!
# The three-label replacement Blackwell dominates the old transcript
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local TwoReader Rati.Learning

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}

variable [Fintype A] [Fintype B] {f : Bool × U → A} {g : Bool × V → B}

/-- The channel from the bit to the message, with the private
mask averaged out. It makes no choice of prior on the bit. -/
def experiment (μ : Law U) (f : Bool × U → A) : Channel Bool A ℝ where
  kernel b := {
    prob := output (Axis.ofMask μ) f b
    nonneg := fun z => (output_mem _ _ b z).1
    sum_eq_one := sum_output μ f b }

theorem experiment_apply (μ : Law U) (f : Bool × U → A) (b : Bool) (z : A) :
    experiment μ f b z = μ.mass (fun i => f (b,i)) z := output_mask μ f b z

def silenceRate (μ : Law U) (u v : U → Bool) (b : Bool) :=
  1 - μ.mass (if b then v else u) true

theorem silenceRate_mem (μ : Law U) (u v : U → Bool) (b : Bool) :
    0 ≤ silenceRate μ u v b ∧ silenceRate μ u v b ≤ 1 := by
  rw [silenceRate,← reveal_none]
  exact output_mem _ _ b none

theorem experiment_reveal (μ : Law U) (u v : U → Bool) :
    experiment μ (reveal u v) =
      Channel.disclosure (silenceRate μ u v) (silenceRate_mem μ u v) := by
  ext b z
  change output _ _ _ _ = _
  cases z with
  | none => rw [reveal_none,Channel.disclosure_none]; rfl
  | some i =>
    rw [reveal_some,Channel.disclosure_some,silenceRate,sub_sub_cancel]
    by_cases e : b = i
    · simp [e]
    simp [e,Ne.symm e]

private theorem weighted_min {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    IncreasingHomogeneous fun a b => min (x*a) (y*b) := by
  intro a b u v t _ _ ht k l
  rw [mul_min_of_nonneg _ _ ht]
  exact min_le_min (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left k hx)
    (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left l hy)

theorem Reduction.dominates {S : Set Noise} {W : Type} [Fintype W]
    (σ : Law W) (u v : W → Bool)
    (h : Reduction μ f (σ.mass u true) (σ.mass v true) S) :
    (experiment σ (reveal u v)).BlackwellDominates (experiment μ f) := by
  rw [experiment_reveal,Channel.binary_disclosure_iff]
  have k := h.2.2 _ (weighted_min (silenceRate_mem σ u v true).1 (silenceRate_mem σ u v false).1)
  simp only [silenceRate,Bool.false_eq_true,↓reduceIte] at k ⊢
  rw [mul_comm (1 - σ.mass v true),min_self] at k
  exact k

end Rati.Condensation.NoisyParity.Masks.Parallel
