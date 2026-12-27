/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedFilter
import Rati.Condensation.MomentAlgebra
import Rati.Condensation.BinaryGrid

/-!
# The integer inverse of the Boolean moment table

Use the all-true event on each small set of positions. The matching
rows are the words whose true sets are small. Their incidence matrix
has an inverse with entries in {0,1,-1}.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset
namespace BitMoments

variable {n r b : ℕ}

abbrev Small (n r : ℕ) := ↥(SignedFilter.small n r)

theorem size (s : Small n r) : s.val.card ≤ r := (mem_filter.mp s.property).2

def allOn (a : Finset (Fin n)) (w : Fin n → Bool) : ℝ :=
  ∏ i ∈ a, if w i then 1 else 0

def bits (s : Finset (Fin n)) (i : Fin n) := decide (i ∈ s)

theorem allOn_uses (a : Finset (Fin n)) : Uses a (allOn a) :=
  fun _ _ h => prod_congr rfl fun i m => by rw [h i m]

theorem allOn_mean (σ : Law Bool) (a : Finset (Fin n)) :
    (σ.iid n).p.expect (allOn a) = σ.p true ^ a.card := by
  let f (i : Fin n) (x : Bool) : ℝ := if i ∈ a then (if x then 1 else 0) else 1
  have e : allOn a = (fun w => ∏ i, f i (w i)) :=
    funext fun w => (Fintype.prod_ite_mem a (fun i => if w i then (1 : ℝ) else 0)).symm
  have g (i) : σ.p.expect (f i) = if i ∈ a then σ.p true else 1 := by
    by_cases h : i ∈ a
    · simp [f,h,ProbDist.expect]
    simp [f,h]
  rw [e,iid_factor]
  simp_rw [g]
  rw [Fintype.prod_ite_mem a (fun _ => σ.p true),prod_const]

theorem allOn_cases (a : Finset (Fin n)) (w : Fin n → Bool) :
    allOn a w = 0 ∨ allOn a w = 1 := by
  rw [allOn,prod_boole]
  split <;> simp

theorem allOn_bits (a s : Finset (Fin n)) :
    allOn a (bits s) = if a ⊆ s then 1 else 0 := by
  simp only [allOn,bits,prod_boole,decide_eq_true_eq,Finset.subset_iff]
  split <;> simp_all

def coeff (a s : Finset (Fin n)) : ℝ :=
  if s ⊆ a then (-1) ^ (a \ s).card else 0

theorem coeff_bound (a s : Finset (Fin n)) : |coeff a s| ≤ 1 := by
  unfold coeff
  split <;> simp [abs_pow]

theorem coeff_grid (a s : Finset (Fin n)) : OnGrid 0 (coeff a s) := by
  unfold coeff
  split
  · exact ⟨(-1) ^ (a \ s).card, by simp⟩
  exact .zero

private theorem cancellation (a j : Finset (Fin n)) :
    ∑ s ∈ a.powerset, coeff a s * allOn j (bits s) = if a = j then 1 else 0 := by
  by_cases k : j ⊆ a
  · let f (i : Fin n) : ℝ := if i ∈ j then 0 else -1
    have e : ∏ i ∈ a, (1 + f i) = if a = j then 1 else 0 := by
      split
      · next h => subst a; exact prod_eq_one fun i l => by simp [f,l]
      next h =>
        obtain ⟨i,m,b⟩ := Finset.not_subset.mp (show ¬a ⊆ j from
          fun t => h (Subset.antisymm t k))
        exact prod_eq_zero m (by simp [f,b])
    rw [← e,prod_add (fun _ => (1:ℝ)) f a]
    refine sum_congr rfl fun s l => ?_
    rw [coeff,ite_eq_left (mem_powerset.mp l),allOn_bits,prod_const_one,one_mul]
    by_cases h : j ⊆ s
    · rw [ite_eq_left h,mul_one,← prod_const]
      exact prod_congr rfl fun i m => by
        simp [f, show i ∉ j from fun t => (mem_sdiff.mp m).2 (h t)]
    obtain ⟨i,m,u⟩ := Finset.not_subset.mp h
    rw [ite_eq_right h,mul_zero]
    exact (prod_eq_zero (mem_sdiff.mpr ⟨k m,u⟩) (by simp [f,m])).symm
  rw [ite_eq_right (show a ≠ j from fun e => k (by rw [e]))]
  refine sum_eq_zero fun s l => ?_
  have b : ¬j ⊆ s := fun h => k (Finset.Subset.trans h (mem_powerset.mp l))
  rw [allOn_bits,ite_eq_right b,mul_zero]

theorem inverse (a j : Small n r) :
    ∑ s : Small n r, coeff a.val s.val * allOn j.val (bits s.val) =
      if a = j then 1 else 0 := by
  have k : a.val.powerset ⊆ SignedFilter.small n r := fun s l =>
    mem_filter.mpr ⟨mem_univ _,(Finset.card_le_card (mem_powerset.mp l)).trans (size a)⟩
  rw [← sum_subtype (SignedFilter.small n r) (fun _ => Iff.rfl)
    (fun s => coeff a.val s * allOn j.val (bits s))]
  refine (sum_subset k (f := fun s => coeff a.val s * allOn j.val (bits s))
    (fun s _ e => ?_)).symm.trans ?_
  · have t : ¬s ⊆ a.val := mt mem_powerset.mpr e
    rw [coeff,ite_eq_right t,zero_mul]
  simpa only [Subtype.val_inj] using cancellation a.val j.val

end BitMoments

end Rati.Condensation.Law.Marginal
