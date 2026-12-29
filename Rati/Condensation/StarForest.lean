/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.WordDensity
import Rati.Condensation.PerfectCommon

/-!
# When every component has one constant report

Regard each possible pair as an edge between the two alphabets.
If every edge has an endpoint of degree one, a shared record
can name a centre of its star. The mass on the edges is arbitrary.
-/

noncomputable section
namespace Rati.Condensation.TwoReader
open Real Set Rati.Learning Law Function

variable {E X Y S : Type} {f : E → X} {g : E → Y} {s : E → S}

def SingleAt (f : E → X) (g : E → Y) (e : E) : Prop :=
  ∀ a, f a = f e → g a = g e

theorem SingleAt.transport {u v : E} (a : SingleAt f g u) (b : f u = f v) :
    SingleAt f g v :=
  fun w h => (a w (h.trans b.symm)).trans (a v b.symm).symm

/-- At least one endpoint of each edge has degree one. Parallel copies of a
pair of reports count as a single edge. -/
def StarForest (f : E → X) (g : E → Y) : Prop :=
  ∀ e, SingleAt f g e ∨ SingleAt g f e

theorem StarForest.common (a : StarForest f g) :
    ∃ s : E → X ⊕ Y, FactorsThrough s f ∧ FactorsThrough s g ∧
      ∀ e, SingleAt s f e ∨ SingleAt s g e := by
  classical
  let s := fun e => if SingleAt f g e then Sum.inr (g e) else Sum.inl (f e)
  refine ⟨s,?_,?_,?_⟩
  · intro u v b
    by_cases h : SingleAt f g u
    · simp only [s,ite_eq_left h,ite_eq_left (h.transport b),h v b.symm]
    · have k : ¬ SingleAt f g v := fun k => h (k.transport b.symm)
      simp only [s,ite_eq_right h,ite_eq_right k,b]
  · intro u v b
    by_cases h : f u = f v
    · have iff : SingleAt f g u ↔ SingleAt f g v :=
        ⟨fun k => k.transport h,fun k => k.transport h.symm⟩
      simp only [s,iff,b,h]
    have l := (a u).resolve_right (fun k => h (k v b.symm).symm)
    have r := (a v).resolve_right (fun k => h (k u b))
    simp only [s,ite_eq_left l,ite_eq_left r,b]
  intro e
  by_cases h : SingleAt f g e
  · right
    intro w b
    by_cases k : SingleAt f g w
    · simp only [s,ite_eq_left h,ite_eq_left k,Sum.inr.injEq] at b
      exact b
    simp [s,h,k] at b
  left
  intro w b
  by_cases k : SingleAt f g w
  · simp [s,h,k] at b
  simp only [s,ite_eq_right h,ite_eq_right k,Sum.inl.injEq] at b
  exact b

variable [Fintype E] {μ : Law E} {x : Bool → E → X}

theorem independent_of_fixed_side (μ : Law E) (l : FactorsThrough s f)
    (r : FactorsThrough s g) (a : ∀ e, SingleAt s f e ∨ SingleAt s g e) :
    μ.Independent f g s := by
  intro u v b
  rcases a u with h | h
  · have j : μ.mass (fun w => (f w,g w)) (f u,g v) = μ.mass g (g v) :=
      mass_congr fun w => ⟨fun e => congrArg Prod.snd e,
        fun e => Prod.ext (h w ((r e).trans b.symm)) e⟩
    have k : μ.mass s (s u) = μ.mass f (f u) := mass_congr fun w => ⟨h w,fun e => l e⟩
    rw [j,k,mul_comm]
  have j : μ.mass (fun w => (f w,g w)) (f u,g v) = μ.mass f (f u) :=
    mass_congr fun w => ⟨fun e => congrArg Prod.fst e,
      fun e => Prod.ext e ((h w (l e)).trans (h v b.symm).symm)⟩
  have k : μ.mass s (s u) = μ.mass g (g v) :=
    mass_congr fun w => ⟨fun e => (h w e).trans (h v b.symm).symm,
      fun e => (r e).trans b.symm⟩
  rw [j,k]

theorem perfect_of_independent (l : FactorsThrough s (x false)) (r : FactorsThrough s (x true))
    (h : μ.Independent (x false) (x true) s) : HasPerfect x μ := by
  have b : info μ x = μ.H s := by
    rw [info,joint_reports,sub_eq_iff_eq_add']
    exact ((μ.submodular_iff l r).2.mpr h).symm
  rw [← singleRate_zero_iff]
  refine le_antisymm ((singleRate_le x μ.push_id s).trans ((tension_le μ x s).trans ?_))
    (singleRate_nonneg _ _)
  simp [objective,b,(μ.given_zero_iff _ _).mpr l,(μ.given_zero_iff _ _).mpr r]

theorem perfect_iff_independent :
    HasPerfect x μ ↔ μ.Independent (x false) (x true) (part x Finset.univ) := by
  have l (i : Bool) : FactorsThrough (part x Finset.univ) (x i) :=
    visible _ _ (Finset.mem_univ _)
  refine ⟨fun p => ?_,perfect_of_independent (l false) (l true)⟩
  apply (μ.submodular_iff (l false) (l true)).2.mp
  have b := Experiment.perfect_information p
  rw [info,joint_reports,sub_eq_iff_eq_add'] at b
  exact b.symm

theorem StarForest.perfect (a : StarForest (x false) (x true)) (μ : Law E) :
    HasPerfect x μ := by
  obtain ⟨s,l,r,b⟩ := a.common
  exact perfect_of_independent l r (independent_of_fixed_side μ l r b)

end Rati.Condensation.TwoReader
