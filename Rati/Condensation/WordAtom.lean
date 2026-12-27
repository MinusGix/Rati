/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WordKernel
import Rati.Condensation.SeparateTuples
import Rati.Condensation.IsolatedLabel

/-!
# A pointwise restriction on every word with exact small marginals

Use the square of the kernel as a test. In particular the bound
applies to the probability of any single input of a deterministic
sampler, and still applies after low-order input tests.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset WordKernel
variable {D E : Type} [Fintype D] [Fintype E] {κ : Law D} {ν : Law E}
    {n r m t s : ℕ}

namespace WordKernel

theorem volume_pos (κ : Law D) (x : Fin n → D) (t : ℕ) : 0 < volume κ x t := by
  have e : ∅ ∈ SignedFilter.small n t := by simp [SignedFilter.small]
  refine lt_of_lt_of_le ?_ (single_le_sum
    (f := fun u => ∏ i ∈ u, weight κ (x i))
    (fun _ _ => prod_nonneg fun _ _ => weight_nonneg _ _) e)
  simp

theorem volume_layer {b : ℝ} (l : 0 ≤ b) (x : Fin n → D) (t : ℕ)
    (p : ∀ i, b ≤ weight κ (x i)) :
    n.choose t * b ^ t ≤ volume κ x t := by
  let T := powersetCard t (univ : Finset (Fin n))
  have e : T ⊆ SignedFilter.small n t := fun _ h =>
    mem_filter.mpr ⟨Finset.mem_univ _,(mem_powersetCard.mp h).2.le⟩
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg e (f := fun u => ∏ i ∈ u, weight κ (x i))
    (fun _ _ _ => prod_nonneg fun _ _ => weight_nonneg _ _))
  have h : (n.choose t : ℝ) * b ^ t = ∑ _ ∈ T, b ^ t := by simp [T,card_powersetCard]
  rw [h]
  refine sum_le_sum fun u a => ?_
  rw [← (mem_powersetCard.mp a).2,← prod_const]
  exact prod_le_prod₀ (fun _ _ => l) (fun i _ => p i)

theorem square_degree (κ : Law D) (x : Fin n → D) (h : 2 * t ≤ r) :
    Degree r (fun y => WordKernel.kernel κ x t y ^ 2) := by
  simp only [sq]
  have y := kernel_degree κ x t
  exact (y.mul y).mono (by rwa [two_mul] at h)

end WordKernel

/-- This includes output words of probability zero. -/
theorem Tuples.word_bound {f : E → Fin n → D} (h : Tuples ν f κ id r) (a : 2 * t ≤ r)
    (x : Fin n → D) : ν.mass f x * volume κ x t ≤ 1 := by
  let v := fun y => WordKernel.kernel κ x t y ^ 2
  have b : (∑ y, ν.mass f y * v y) = volume κ x t :=
    (ν.group_on f univ (fun _ => Finset.mem_univ _) v).trans
      ((h.degree (square_degree κ x a)).trans (kernel_square κ x t))
  have e := single_le_sum (f := fun y => ν.mass f y * v y)
    (fun i _ => mul_nonneg (ν.mass_nonneg f i) (sq_nonneg _)) (Finset.mem_univ x)
  apply le_of_mul_le_mul_right _ (volume_pos κ x t)
  rw [mul_assoc,← sq,one_mul]
  simpa only [v,WordKernel.diagonal] using e.trans_eq b

theorem Tuples.input_bound {f : E → Fin n → D} (h : Tuples ν f κ id r) (a : 2 * t ≤ r)
    (w : E) : ν.p w * volume κ (f w) t ≤ 1 :=
  (mul_le_mul_of_nonneg_right (ν.atom_le_mass f w) (volume_pos κ (f w) t).le).trans
    (h.word_bound a _)

theorem SeparateTuples.degree {f : (Fin m → E) → Fin n → D} (h : SeparateTuples ν κ s r f)
    {g} (b : Degree r g) :
    OrthogonalBelow ν (s+1) (fun w => g (f w) - (κ.iid n).p.expect g) := by
  induction b with
  | term l v => exact h l _ v
  | add _ _ e k =>
    intro A a v q
    simp only [ProbDist.expect_add,add_sub_add_comm,add_mul,
      e a v q,k a v q,add_zero]

/-- For separate input and output tests the kernel applies even
under a nonnegative weight determined by the inspected inputs. -/
theorem SeparateTuples.input_bound {f : (Fin m → E) → Fin n → D}
    (h : SeparateTuples ν κ s r f) (l : 2 * t ≤ r)
    {A : Finset (Fin m)} (b : A.card ≤ s) {v : (Fin m → E) → ℝ}
    (q : Uses A v) (a : ∀ w, 0 ≤ v w) (w : Fin m → E) :
    (ν.iid m).p w * v w * volume κ (f w) t ≤ (ν.iid m).p.expect v := by
  have z := h.degree (square_degree κ (f w) l) (Nat.lt_succ_of_le b) v q
  rw [kernel_square] at z
  simp only [sub_mul,ProbDist.expect_sub,ProbDist.expect_const_mul,sub_eq_zero] at z
  have e := single_le_sum
    (f := fun y => (ν.iid m).p y * (WordKernel.kernel κ (f w) t (f y) ^ 2 * v y))
    (fun i _ => mul_nonneg ((ν.iid m).p.nonneg _) (mul_nonneg (sq_nonneg _) (a _)))
    (Finset.mem_univ w)
  have d := e.trans_eq z
  rw [WordKernel.diagonal] at d
  apply le_of_mul_le_mul_right _ (volume_pos κ (f w) t)
  linarith only [d]

end Rati.Condensation.Law.Marginal
