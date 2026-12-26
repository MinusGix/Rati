/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelOptimal

/-!
# Exactly when private randomness helps separate encoders
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {A B : Type} (n : Noise) (μ ν : Law Unit)

/-- With no randomization each local message is either silent
or it transmits its own bit. -/
theorem bit_or_silent (f : Bool × Unit → A) :
    Bit (Axis.ofMask μ) f ∨ ∀ i j, f i = f j := by
  by_cases e : f (false,()) = f (true,())
  · right
    rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
    cases i <;> cases j <;> simp [e]
  left
  rintro ⟨i,⟨⟩⟩ ⟨j,⟨⟩⟩
  change _ ↔ i = j
  cases i <;> cases j <;> simp [e,Ne.symm e]

variable {I J : Type} [Fintype I] [Fintype J] {f : I → A} {g : J → B}

theorem silent_tests (x : Axis I) (y : Axis J) (l : ∀ i j, f i = f j)
    (r : ∀ i j, g i = g j) : Tests x y f g 0 0 := by
  refine ⟨fun _ => false,fun _ => false,Or.inl ?_,
    fun i j => iff_of_true (l i j) rfl,fun i j => iff_of_true (r i j) rfl⟩
  simp only [rate_zero]
  simp

/-- Least excess with no masks under separate encoding. -/
def plain := min (binEntropy n.p) (log 2 - binEntropy n.p)

theorem plain_minimum : IsLeast (maxExcess '' available n μ ν) (plain n) := by
  have a : 0 < log 2 - binEntropy n.p := sub_pos.mpr
    (binEntropy_lt_log_two.mpr (by linarith only [n.small]))
  constructor
  · rcases le_total (binEntropy n.p) (log 2 - binEntropy n.p) with h|h
    · refine ⟨_,marks n (Weak.HasEvent.full μ) (Weak.HasEvent.empty ν),?_⟩
      simp [plain,min_eq_left h,maxExcess,markCosts,side_one,joint_one,
        show side n.p 0 = 0 by simp [side],(entropy_pos n).le]
    refine ⟨_,marks n (Weak.HasEvent.empty μ) (Weak.HasEvent.empty ν),?_⟩
    simp [plain,min_eq_right h,maxExcess,markCosts,joint,Priority.left,entropy,second,side,a.le]
  rintro _ ⟨_,⟨_,_,ρ,_,_,_,push,dec,sep,rfl⟩,rfl⟩
  obtain ⟨A,B,_,_,f,g,h⟩ := sep
  refine le_trans ?_ (maxExcess_mono (sharedCosts_le ρ dec))
  rw [sharedCosts_eq push h]
  rcases bit_or_silent μ f with l|l
  · refine (min_le_left _ _).trans (le_trans ?_ (le_max_left _ _))
    rw [second_cost,l.price n _ _]
    exact le_max_right _ _
  rcases bit_or_silent ν g with r|r
  · refine (min_le_left _ _).trans (le_trans ?_ (le_max_left _ _))
    rw [first_cost,r.price n _ _]
    exact le_max_left _ _
  rw [(silent_tests (Axis.ofMask μ) (Axis.ofMask ν) l r).costs n _ _]
  refine (min_le_right _ _).trans (le_trans ?_ (le_max_right _ _))
  simp [markCosts,joint,side,Priority.left,entropy,second]

/-- Beating every unmasked code has the very same threshold as
beating full disclosure. Silence is strictly dearer than the pin. -/
theorem helps_iff : value n < plain n ↔ threshold.p < n.p := by
  rw [plain,lt_min_iff,saving_iff,and_iff_left ((test_cap n).trans_lt (symmetric_info n))]

end Rati.Condensation.NoisyParity.Masks.Parallel
