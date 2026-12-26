/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBlockRate
import Rati.Condensation.ParitySolution

/-!
# The same limiting formula for the original parity experiments
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words
open Real Set TwoReader Masks Rati.Learning

open Filter Topology

variable (n : Noise)

def parities (w : NoisyParity.World) := (left w,right w)

theorem parities_push : n.law.Push (square n) parities := by
  rintro ⟨_|_,_|_⟩ <;>
    norm_num [Law.mass,Noise.law,Noise.weight,parities,left,right,bit,
      Fintype.sum_prod_type,square,cell] <;> ring

/-- The original experiment with two fair private mask bits. -/
theorem fair_mask_rate : singleRate n.law NoisyParity.obs = binaryRate n.p := by
  rw [← rate_eq]
  refine singleRate_refinement (square n) read (parities_push n) ?_ ?_
  · intro i a b h
    cases i
    · exact congrArg bit h
    · exact congrArg bit h
  rw [square_info,n.info_eq,n.binary_eq]

theorem rate_pos : 0 < binaryRate n.p := by
  rw [← fair_mask_rate]
  exact singleRate_pos _ _ n.no_perfect

theorem imperfect : ¬ HasPerfect read (square n) := by
  rw [← singleRate_zero_iff,rate_eq]
  exact (rate_pos n).ne'

variable {U V : Type} [Fintype U] [Fintype V]

theorem bits_push (μ : Law U) (ν : Law V) :
    (law n μ ν).Push (square n) bits := by
  rintro ⟨i,j⟩
  exact bits_mass (law n μ ν).push_id i j

theorem private_mask_rate (μ : Law U) (ν : Law V) :
    singleRate (law n μ ν) Masks.obs = binaryRate n.p := by
  rw [← rate_eq]
  exact singleRate_refinement (square n) read (bits_push n μ ν) (fun i => reads i)
    (by rw [Masks.info_eq,square_info])

/-- The best choice of finite independent masks for one pair still
costs strictly more than the many-pair limit with no private masks. -/
theorem below_one_pair : binaryRate n.p < optimum n := by
  obtain ⟨μ,ν,s,d,h⟩ := optimum_binary n
  have no : ¬ HasPerfect Masks.obs (law n μ ν) := by
    rw [← singleRate_zero_iff,private_mask_rate]
    exact (rate_pos n).ne'
  exact (private_mask_rate n μ ν).symm.trans_lt
    ((singleRate_lt_best _ _ no).trans_le ((best_le (x := Masks.obs)
      (law n μ ν).push_id d).trans_eq h))

theorem below_pin : binaryRate n.p < Priority.pinScore n :=
  (below_one_pair n).trans_eq (optimum_eq_pinScore n)

/-- The two distinct conclusions hold together at every noise, with
the same rate even when each repetition carries its own private masks. -/
theorem masks_limit (μ : Law U) (ν : Law V) :
    Tendsto (fun k : ℕ => blockValue (law n μ ν) Masks.obs k / k)
      atTop (𝓝 (binaryRate n.p)) := by
  rw [← private_mask_rate n μ ν]
  exact block_limit _ _

/-- One private mask per word, allowing both laws and both alphabets to
vary with length. -/
theorem changing_masks {A B : ℕ → Type} [∀ k, Fintype (A k)] [∀ k, Fintype (B k)]
    (α : ∀ k, Law (A k)) (β : ∀ k, Law (B k)) :
    Tendsto (fun k : ℕ =>
      (((square n).iid k).prod ((α k).prod (β k))).bestExcess (masked (words k read)) / k)
      atTop (𝓝 (binaryRate n.p)) := by
  rw [← rate_eq]
  exact masked_limit _ _ α β

/-- The symmetric triple uses eight positive atoms and a binary
alphabet, giving a smaller finite overhead than the general bound. -/
theorem finite_bounds {k : ℕ} (hk : 0 < k) :
    k * binaryRate n.p < blockValue (square n) read k ∧
    blockValue (square n) read k ≤ k * binaryRate n.p + Law.overhead 8 2 k := by
  constructor
  · rw [← rate_eq]
    exact block_strict _ _ (imperfect n) hk
  simpa only [triple_cost,show Fintype.card Triple = 8 from by decide,Fintype.card_bool] using
    block_upper read (triple_push n) label k

end Rati.Condensation.NoisyParity.Words
