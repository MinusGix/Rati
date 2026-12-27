/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelOutput

/-!
# Reducing an arbitrary local message to revealing a bit or staying silent
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}

/-- Reveal zero on the first event and one on the second event.
Events on different bit slices need not be disjoint. -/
def CanReveal (μ : Law U) (q r : ℝ) :=
  Weak.HasEvent μ q ∧ Weak.HasEvent μ r ∧ q + r ≤ 1

/-- Conditional price of a message with possible values zero, one and silence. -/
def revealPrice (p q r : ℝ) := entry p (1-q) (1-r) + entry p q 0 + entry p r 0

theorem reveal_bit (p : ℝ) : revealPrice p 1 0 = binEntropy p := by
  rw [revealPrice,sub_self,sub_zero,entry_comm p 0 1,entry_zero,pure_entry]
  simp

variable [Fintype A] (μ : Law U) (f : Bool × U → A)

/-- A local message compressed simultaneously on a set of noises.
The second inequality compares the new silence with all old labels. -/
def Reduction (q r : ℝ) (S : Set Noise := univ) :=
  let x := Axis.ofMask μ
  CanReveal μ q r ∧
  (∀ n ∈ S, revealPrice n.p q r ≤ charge n x x f) ∧
  ∀ F, IncreasingHomogeneous F →
    F (1-q) (1-r) ≤ ∑ z, F (output x f false z) (output x f true z)

theorem sum_output (b : Bool) : ∑ z, output (Axis.ofMask μ) f b z = 1 := by
  simp_rw [output_mask]
  exact μ.mass_sum _

theorem reduce_popular {z : A} (pop : 1 / 2 ≤ (Axis.ofMask μ).marginal.mass f z) :
    ∃ q r, Reduction μ f q r := by
  classical
  let x := Axis.ofMask μ
  let a := output x f false
  let b := output x f true
  let s := Finset.univ.erase z
  have enough : 1 ≤ a z + b z := by
    unfold a b
    rw [output_total]
    linarith only [pop]
  have nn (i) := (output_mem x f false i).1
  have pos (i) := (output_mem x f true i).1
  have sa : a z + ∑ i ∈ s, a i = 1 :=
    (Finset.add_sum_erase Finset.univ a (Finset.mem_univ z)).trans (sum_output μ f false)
  have sb : b z + ∑ i ∈ s, b i = 1 :=
    (Finset.add_sum_erase Finset.univ b (Finset.mem_univ z)).trans (sum_output μ f true)
  have up {i} (hi : i ∈ s) : a i ≤ b z := by
    have v : a i ≤ ∑ j ∈ s, a j := Finset.single_le_sum (fun j _ => nn j) hi
    linarith only [v,enough,sa]
  have down {i} (hi : i ∈ s) : b i ≤ a z := by
    have v : b i ≤ ∑ j ∈ s, b j := Finset.single_le_sum (fun j _ => pos j) hi
    linarith only [v,enough,sb]
  obtain ⟨q,r,l,k,price,rest⟩ := select (s := s) (a := a) (b := b) (nn z) (pos z)
    (fun i hi => ⟨nn i,up hi⟩) (fun i hi => ⟨pos i,down hi⟩)
  rw [sa,sb] at price rest
  refine ⟨q,r,⟨portion_event μ f false l,portion_event μ f true k,?_⟩,?_,?_⟩
  · have u := (l.bounds (fun j _ => nn j)).2
    have v := (k.bounds (fun j _ => pos j)).2
    linarith only [u,v,sa,sb,enough]
  · intro n _
    rw [charge_sum,← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
    exact price n
  intro F h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ z)]
  exact rest F h

theorem reduce_to_bit {S : Set Noise}
    (h : ∀ n ∈ S, binEntropy n.p ≤ charge n (Axis.ofMask μ) (Axis.ofMask μ) f) :
    Reduction μ f 1 0 S := by
  let x := Axis.ofMask μ
  refine ⟨⟨Weak.HasEvent.full μ,Weak.HasEvent.empty μ,by simp⟩,?_,?_⟩
  · intro n k
    rw [reveal_bit]
    exact h n k
  intro F m
  rw [sub_self,sub_zero]
  calc
    _ = (∑ z, output x f true z) * F 0 1 := by rw [sum_output,one_mul]
    _ ≤ _ := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun z _ => m le_rfl zero_le_one (output_mem x f true z).1
        (by simpa using (output_mem x f false z).1) (by simp [x])

/-- The two selected mask events depend on the original message,
but neither on the other sender nor on the noise. -/
theorem reduce_local : ∃ q r, Reduction μ f q r := by
  let x := Axis.ofMask μ
  by_cases h : ∃ n : Noise, charge n x x f ≤ binEntropy n.p
  · obtain ⟨n,k⟩ := h
    obtain ⟨z,e⟩ := popular n x x k
    exact reduce_popular μ f e
  exact ⟨1,0,reduce_to_bit μ f (fun n _ => le_of_not_ge fun bad => h ⟨n,bad⟩)⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
