/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BinaryRecord

/-!
# When a record isolates one atom
-/

noncomputable section
namespace Rati.Condensation.Law
open Function

variable {E X : Type} [Fintype E] (μ : Law E) (f : E → X) (i : E)

/-- A label contains at least its incident atom, with equality
precisely when that atom can be identified from the label. -/
theorem atom_le_mass : μ.p i ≤ μ.mass f (f i) := by
  unfold mass
  apply le_trans _ (Finset.single_le_sum (a := i)
    (fun w _ => by split <;> simp [μ.p.nonneg]) (Finset.mem_univ _))
  simp

theorem isolated_iff :
    μ.mass f (f i) ≤ μ.p i ↔ ∀ j, f j = f i → j = i := by
  classical
  rw [mass,← Finset.add_sum_erase _ _ (Finset.mem_univ i),ite_eq_left rfl,
    add_le_iff_nonpos_right]
  constructor
  · intro h j e
    by_contra ne
    exact h.not_gt (Finset.sum_pos' (fun w _ => by split <;> simp [μ.p.nonneg])
      ⟨j,Finset.mem_erase.mpr ⟨ne,Finset.mem_univ _⟩,by rw [ite_eq_left e]; exact μ.pos j⟩)
  intro h
  apply le_of_eq
  exact Finset.sum_eq_zero fun j k => ite_eq_right (fun e => (Finset.mem_erase.mp k).1 (h j e))

/-- With an entropy budget of one atom's binary question,
distinguishing that atom from a heavier one forces the entire
partition. It must test for exactly the lighter atom. -/
theorem distinguish {j : E} (lt : μ.p i < μ.p j) (sep : f i ≠ f j)
    (cost : μ.H f ≤ Real.binEntropy (μ.p i)) :
    ∀ w z, f w = f z ↔ (w = i ↔ z = i) := by
  classical
  let a (k) := decide (f k = f i)
  have h : FactorsThrough a f := fun {_ _} e => by simp [a,e]
  have l : μ.p i ≤ μ.mass a true := by simpa [a] using μ.atom_le_mass a i
  have r : μ.p j ≤ μ.mass a false := by simpa [a,sep.symm] using μ.atom_le_mass a j
  have c : μ.mass a false = 1 - μ.mass a true := by
    rw [eq_sub_iff_add_eq,← μ.p.sum_eq_one,mass,mass,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun k _ => by cases a k <;> simp)
  have p : μ.p i ∈ Set.Icc (0:ℝ) 2⁻¹ := ⟨(μ.pos i).le,by linarith only [l,r,lt,c]⟩
  have k := (μ.H_mono h).trans cost
  rw [μ.H_binary] at k
  have b : μ.mass a true = μ.p i := by
    rcases le_total (μ.mass a true) (1/2) with u|u
    · exact (((Real.binEntropy_strictMonoOn).le_iff_le
        ⟨p.1.trans l,by linarith only [u]⟩ p).mp k).antisymm l
    have v := lt.trans_le r
    have t := Real.binEntropy_strictMonoOn p
      ⟨p.1.trans v.le,by linarith only [c,u]⟩ v
    rw [c,Real.binEntropy_one_sub] at t
    exact (t.not_ge k).elim
  have eq := (μ.H_eq_iff h).mp ((μ.H_mono h).antisymm
    (cost.trans_eq (by rw [μ.H_binary,b])))
  have iso := (μ.isolated_iff a i).mp (by rw [show a i = true by simp [a],b])
  have d (w) : a w = true ↔ w = i :=
    ⟨fun t => iso w (t.trans (by simp [a])),by rintro rfl; simp [a]⟩
  intro w z
  rw [← d,← d]
  exact ⟨fun e => by rw [h e],fun e => eq (by revert e; cases a w <;> cases a z <;> decide)⟩

end Rati.Condensation.Law
