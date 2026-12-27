/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelReveal
import Rati.Condensation.ParityEventSize

/-!
# Two local messages compressed simultaneously
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}

/-- Reveal the bit on the event chosen for its slice. -/
def reveal (u v : U → Bool) (w : Bool × U) : Option Bool :=
  if (if w.1 then v else u) w.2 then some w.1 else none

def revealCosts (n : Noise) (q r s t : ℝ) : ℝ × ℝ × ℝ :=
  (revealPrice n.p s t,revealPrice n.p q r,rect n.p (1-q) (1-r) (1-s) (1-t))

theorem rect_homogeneous (n : Noise) {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) :
    IncreasingHomogeneous fun x y => rect n.p x y c d := by
  intro a b x y t ha hb ht u v
  have e := rect_chord n ha hb (sub_nonneg.mpr u) (sub_nonneg.mpr v) hc hd ht zero_le_one
  simp only [one_mul,add_sub_cancel] at e
  exact (le_add_of_nonneg_right (rect_nonneg n (sub_nonneg.mpr u)
    (sub_nonneg.mpr v) hc hd)).trans e

variable {S : Set Noise} {f : Bool × U → A} {g : Bool × V → B} [Fintype A] [Fintype B]

theorem Reduction.charge_le (k : Reduction μ f q r S) (hn : n ∈ S) (ν : Law V) :
    revealPrice n.p q r ≤ charge n (Axis.ofMask μ) (Axis.ofMask ν) f := by
  have e := k.2.1 n hn
  rwa [charge_sum,← charge_sum (y := Axis.ofMask ν)] at e

theorem Reduction.costs_le (hn : n ∈ S) (h : Reduction μ f q r S) (k : Reduction ν g s t S) :
    revealCosts n q r s t ≤
      tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g) := by
  refine ⟨?_,?_,?_⟩
  · rw [first_cost]
    exact k.charge_le hn μ
  · rw [second_cost]
    exact h.charge_le hn ν
  rw [joint_sum,Fintype.sum_prod_type]
  have a := sub_nonneg.mpr (event_bounds k.1.1).2
  have b := sub_nonneg.mpr (event_bounds k.1.2.1).2
  refine (h.2.2 _ (rect_homogeneous n a b)).trans ?_
  apply Finset.sum_le_sum
  intro i _
  let x := Axis.ofMask μ
  rw [rect_swap]
  refine (k.2.2 _ (rect_homogeneous n (output_mem x f false i).1
    (output_mem x f true i).1)).trans ?_
  apply Finset.sum_le_sum
  intro j _
  exact (rect_swap _ _ _ _ _).le

omit [Fintype A] [Fintype B] in
theorem reduce_pair [Finite A] [Finite B] (μ : Law U) (ν : Law V)
    (f : Bool × U → A) (g : Bool × V → B) :
    ∃ q r s t, CanReveal μ q r ∧ CanReveal ν s t ∧
      ∀ n : Noise, revealCosts n q r s t ≤
        tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g) := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  obtain ⟨q,r,h⟩ := reduce_local μ f
  obtain ⟨s,t,k⟩ := reduce_local ν g
  exact ⟨q,r,s,t,h.1,k.1,fun n => Reduction.costs_le (mem_univ n) h k⟩

end Rati.Condensation.NoisyParity.Masks.Parallel
