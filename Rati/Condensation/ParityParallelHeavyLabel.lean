/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelHeavyRect
import Rati.Condensation.ParityParallelMinimum

/-!
# When a mask atom must be hidden under a common label
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal Local TwoReader

variable {U V A B : Type} [Fintype U] [Fintype V] {p q r s t : ℝ}
  {μ : Law U} {ν : Law V} {n : Noise}
  {i : U} {j : V} {f : Bool × U → A} {g : Bool × V → B} {a : A} {b : B}

/-- Both reports with this mask value have the same label. -/
def Hides (f : Bool × U → A) (i : U) (a : A) := ∀ d, f (d, i) = a

theorem atom_le_output {d : Bool} (h : f (d, i) = a) (μ : Law U) :
    μ.p i ≤ output (Axis.ofMask μ) f d a := by
  rw [output_mask,Law.mass]
  classical
  have nn (j) (_ : j ∈ Finset.univ) :
      0 ≤ (if f (d,j) = a then μ.p j else 0) := by split <;> simp [μ.p.nonneg]
  have e := Finset.single_le_sum nn (Finset.mem_univ i)
  rw [ite_eq_left h] at e
  refine e.trans_eq ?_
  apply Finset.sum_congr rfl
  intro j _
  by_cases k : f (d,j) = a <;> simp [k]

theorem Hides.mass (h : Hides f i a) (μ : Law U) (d : Bool) :
    μ.p i ≤ output (Axis.ofMask μ) f d a :=
  atom_le_output (h d) μ

/-- Threshold below which the two reports containing i cannot
be separated, even when other labels can be split arbitrarily. -/
def separation (n : Noise) (μ : Law U) (i : U) :=
  min (binEntropy n.p) (side n.p (μ.p i))

theorem must_hide (cheap : charge n (Axis.ofMask μ) (Axis.ofMask ν) f < separation n μ i) :
    ∃ a, Hides f i a := by
  let x := Axis.ofMask μ
  let y := Axis.ofMask ν
  obtain ⟨low,small⟩ := lt_min_iff.mp cheap
  obtain ⟨a,pop⟩ := popular n x y low.le
  have unit : width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [pop]
  have sideLe := miss_charge n x y f a unit
  have strict := unit.lt_of_ne fun e => low.not_ge (by
    rw [e,side_one] at sideLe
    exact sideLe)
  have bound := before_end n (μ.p.nonneg i) strict
    (le_min (sideLe.trans small.le) (sideLe.trans low.le))
  have lt := bound.lt_of_ne fun e => (sideLe.trans_lt small).ne (congrArg _ e)
  refine ⟨a,fun d => ?_⟩
  by_contra ne
  have h : miss f a (d, i) = true := by simp [miss,hit,ne]
  have k : μ.p i ≤ rate x (miss f a) d := by
    have t := atom_le_output h μ
    have eq : hit (miss f a) true = miss f a := by
      funext w
      cases u : miss f a w <;> simp [hit,u]
    rwa [output,eq] at t
  apply lt.not_ge
  unfold width
  cases d
  · exact k.trans (le_add_of_nonneg_right (rate_mem _ _ _).1)
  exact k.trans (le_add_of_nonneg_left (rate_mem _ _ _).1)

theorem output_only {d : Bool} {k : U} (different : k ≠ i)
    (one : f (d, i) = a) (two : f (d, k) = a) (μ : Law U) :
    μ.p i < output (Axis.ofMask μ) f d a := by
  classical
  rw [output_mask,Law.mass,← Finset.add_sum_erase _ _ (Finset.mem_univ i),ite_eq_left one]
  refine lt_add_of_pos_right _ (Finset.sum_pos' ?_ ⟨k,Finset.mem_erase.mpr
    ⟨different,Finset.mem_univ _⟩,?_⟩)
  · intro l _
    split <;> simp [μ.p.nonneg]
  rw [ite_eq_left two]
  exact μ.pos k

end Rati.Condensation.NoisyParity.Masks.Parallel
