/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelHeavyEquality
import Rati.Condensation.ParityParallelRealize

/-!
# Equality leaves only pure labels off the hidden atom
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}
  {i : U} {j : V} {f : Bool × U → A} {g : Bool × V → B} {a : A} {b : B}

open Classical in
/-- Erase both bit values on i, reveal the bit everywhere else. -/
def eraseAt (i : U) (w : Bool × U) : Option Bool :=
  if w.2 = i then none else some w.1

/-- The heavy label hides both bits, and every other label reveals
the bit and signals that the atom did not occur. Refinements of the
revealing labels are allowed. -/
def FullAway (f : Bool × U → A) (i : U) :=
  Hides f i (f (false,i)) ∧ Function.FactorsThrough (eraseAt i) f

omit [Fintype U] in
theorem FullAway.three [Fintype A] [Nontrivial U] (h : FullAway f i) :
    3 ≤ Fintype.card A := by
  classical
  obtain ⟨k,ne⟩ := exists_ne i
  have x : f (false, i) ≠ f (false, k) := fun e => by
    simpa [eraseAt,ne] using h.2 e
  have y : f (false, i) ≠ f (true, k) := fun e => by
    simpa [eraseAt,ne] using h.2 e
  have z : f (false, k) ≠ f (true, k) := fun e => by
    simpa [eraseAt,ne] using h.2 e
  simpa [x,y,z] using Finset.card_le_univ ({f (false,i),f (false,k),f (true,k)} : Finset A)

theorem FullAway.main (h : FullAway f i) (μ : Law U) (d : Bool) :
    output (Axis.ofMask μ) f d (f (false,i)) = μ.p i := by
  classical
  rw [output_mask,Law.mass,Finset.sum_eq_single i]
  · simp [h.1 d]
  · intro j _ ne
    have diff : f (d, j) ≠ f (false, i) := fun e => by simpa [eraseAt,ne] using h.2 e
    simp [diff]
  simp

theorem FullAway.pure (h : FullAway f i) (μ : Law U) (ne : a ≠ f (false, i)) :
    output (Axis.ofMask μ) f false a = 0 ∨ output (Axis.ofMask μ) f true a = 0 := by
  by_contra! no
  obtain ⟨u,hu⟩ := (μ.mass_pos_iff (fun j => f (false,j)) a).mp
    ((output_mask μ f false a) ▸ ((output_mem _ _ _ _).1.lt_of_ne no.1.symm))
  obtain ⟨v,hv⟩ := (μ.mass_pos_iff (fun j => f (true,j)) a).mp
    ((output_mask μ f true a) ▸ ((output_mem _ _ _ _).1.lt_of_ne no.2.symm))
  have k : u ≠ i := by rintro rfl; exact ne hu.symm
  have l : v ≠ i := by rintro rfl; exact ne (hv.symm.trans (h.1 true))
  simpa [eraseAt,k,l] using h.2 (hu.trans hv.symm)

variable [Finite A] [Finite B]

theorem full_away (h : Hides f i a) (k : Hides g j b)
    (eq : (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 ≤ hiddenCost n μ ν i j) :
    FullAway f i := by
  have main := heavy_mass h k eq
  have only (d : Bool) (z : U) : f (d, z) = a ↔ z = i := by
    refine ⟨fun e => ?_,fun e => e.symm ▸ h d⟩
    exact Classical.byContradiction fun ne => (output_only ne (h d) e μ).ne (main d).symm
  have diff (u v : U) (ne : u ≠ i) : f (false, u) ≠ f (true, v) := by
    intro same
    have z := other_zero (z := (f (false,u),b))
      (fun e => ne ((only _ _).mp (congrArg Prod.fst e))) h k eq
    have x := (μ.pos u).trans_le (atom_le_output (show f (false,u) = _ from rfl) μ)
    have y := (μ.pos v).trans_le (atom_le_output same.symm μ)
    exact (rect_pos n x y ((ν.pos j).trans_le (k.mass ν false))
      ((ν.pos j).trans_le (k.mass ν true))).ne z.symm
  refine ⟨fun d => (h d).trans (h false).symm,?_⟩
  rintro ⟨d,u⟩ ⟨e,v⟩ same
  have key : u = i ↔ v = i := by rw [← only d u,← only e v,same]
  by_cases left : u = i
  · simp [eraseAt,left,key.mp left]
  have right := mt key.mpr left
  have de : d = e := by
    cases d <;> cases e
    · rfl
    · exact (diff u v left same).elim
    · exact (diff v u right same.symm).elim
    rfl
  simp [eraseAt,left,right,de]

theorem FullAway.joint (n : Noise) (μ : Law U) (ν : Law V)
    (h : FullAway f i) (k : FullAway g j) :
    (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 = hiddenCost n μ ν i j := by
  classical
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [joint_sum,Finset.sum_eq_single (f (false,i),g (false,j))]
  · simp only [term,← output.eq_def,h.main,k.main,rect_equal,hiddenCost]
  · rintro ⟨u,v⟩ _ ne
    simp only [term,← output.eq_def]
    by_cases e : u = f (false,i)
    · have z : v ≠ g (false, j) := fun t => ne (Prod.ext e t)
      rw [rect_swap]
      rcases k.pure ν z with a|a
      · rw [a]
        exact (rect_pure _ _ _ _).2
      rw [a]
      exact (rect_pure _ _ _ _).1
    rcases h.pure μ e with a|a
    · rw [a]
      exact (rect_pure _ _ _ _).2
    rw [a]
    exact (rect_pure _ _ _ _).1
  simp

theorem hidden_iff (h : Hides f i a) (k : Hides g j b) :
    (tableCosts n (Axis.ofMask μ) (Axis.ofMask ν) (send f g)).2.2 ≤ hiddenCost n μ ν i j ↔
      FullAway f i ∧ FullAway g j := by
  refine ⟨fun eq => ⟨full_away h k eq,full_away (n := n) (μ := ν) (ν := μ) k h ?_⟩,
    fun t => (t.1.joint n μ ν t.2).le⟩
  rw [joint_swap_labels,hiddenCost,mul_comm (ν.p j)]
  exact eq

end Rati.Condensation.NoisyParity.Masks.Parallel
