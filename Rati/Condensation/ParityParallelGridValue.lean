/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelGrid
import Rati.Condensation.ParityParallelMinimum

/-!
# Three candidates suffice when the two grids agree
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V : Type} [Fintype U] [Fintype V] {n m : Noise}
  {μ : Law U} {ν : Law V} {d e : ℕ} {q r l j : ℝ}

/-- Try the whole bit and the grid points immediately on either
side of the continuous balance. -/
def gridValue (n : Noise) (d : ℕ) :=
  let a := down d (balanced n)
  let b := up d (balanced n)
  min (binEntropy n.p) (min (joint n.p a a) (side n.p b))

private theorem hi_bound (n : Noise) (g : EventGrid μ d) (h : Weak.HasEvent μ q)
    (le : balanced n ≤ q) : gridValue n d ≤ side n.p q := by
  have b := up_spec g (balanced_unit n)
  have a := b.2 (show q ∈ _ from ⟨h,le⟩)
  have cap : gridValue n d ≤ binEntropy n.p := min_le_left _ _
  have right : gridValue n d ≤ side n.p (up d (balanced n)) :=
    (min_le_right _ _).trans (min_le_right _ _)
  rcases (event_bounds h).2.eq_or_lt with e|lt
  · rwa [e,side_one]
  rcases a.eq_or_lt with e|k
  · exact e ▸ right
  have p := left_between n zero_le_one (event_bounds b.1.1).1 k lt
  rw [left_zero,left_zero,left_zero,side_one] at p
  exact (le_min right cap).trans p.le

theorem grid_lower (n : Noise) (g : EventGrid μ d) (h : EventGrid ν d)
    {z} (ok : z ∈ available n μ ν) : gridValue n d ≤ maxExcess z := by
  obtain ⟨x,a,y,b,k⟩ := grid_reduce g h ok
  apply le_trans _ (maxExcess_mono k)
  rcases le_total (balanced n) x with high|lo
  · exact (hi_bound n g a high).trans ((le_max_right _ _).trans (le_max_left _ _))
  rcases le_total (balanced n) y with high|ly
  · exact (hi_bound n h b high).trans ((le_max_left _ _).trans (le_max_left _ _))
  have p := down_spec g (balanced_unit n)
  have u := p.2 (show x ∈ _ from ⟨a,lo⟩)
  have v := (down_spec h (balanced_unit n)).2 (show y ∈ _ from ⟨b,ly⟩)
  have c := (event_bounds p.1.1).2
  have t : gridValue n d ≤ joint n.p (down d (balanced n)) (down d (balanced n)) :=
    (min_le_right _ _).trans (min_le_left _ _)
  exact (t.trans (joint_anti n u c v c)).trans (le_max_right _ _)

theorem grid_minimum (n : Noise) (g : EventGrid μ d) (h : EventGrid ν d) :
    IsLeast (maxExcess '' available n μ ν) (gridValue n d) := by
  refine ⟨?_,by rintro _ ⟨_,ok,rfl⟩; exact grid_lower n g h ok⟩
  have low := (down_spec g (balanced_unit n)).1
  have high := (up_spec g (balanced_unit n)).1
  have choose {a b : ℝ} (u : a ∈ maxExcess '' available n μ ν)
      (v : b ∈ maxExcess '' available n μ ν) :
      min a b ∈ maxExcess '' available n μ ν := by
    rcases min_choice a b with e|e
    · rwa [e]
    rwa [e]
  apply choose
  · refine ⟨_,marks n (Weak.HasEvent.full μ) (Weak.HasEvent.full ν),?_⟩
    simp [markCosts,maxExcess,joint_one,side_one,(Diagonal.entropy_pos n).le]
  apply choose
  · refine ⟨_,marks n low.1 (h.2 _ |>.mpr ((g.2 _).mp low.1)),?_⟩
    have k := not_lt.mpr low.2
    rw [← (balance_sign n (event_bounds low.1)).2.2,not_lt,imbalance,sub_nonpos] at k
    simp [maxExcess,markCosts,max_eq_right k]
  refine ⟨_,marks n high.1 (h.2 _ |>.mpr ((g.2 _).mp high.1)),?_⟩
  have k := not_lt.mpr high.2
  rw [← (balance_sign n (event_bounds high.1)).1,not_lt,imbalance,sub_nonneg] at k
  simp [maxExcess,markCosts,max_eq_left k]

end Rati.Condensation.NoisyParity.Masks.Parallel
