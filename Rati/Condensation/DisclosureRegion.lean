/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DisclosureCosts
import Rati.Condensation.ObservationProjection

/-!
# Removing a decision constraint from the entire budget region

Use the positive support of (state, output) as the new source.
The output is then a common observation. Its disclosure vector
translates the unconstrained budgets exactly.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

variable [Fintype D] {K : Channel E D ℝ} {t : ℝ}

theorem budgets_zero :
    r ∈ Budgets μ x K 0 ↔ Allocated μ x K r := by
  constructor
  · rintro ⟨L,a,b⟩
    have e : K = L := by
      ext i j
      exact congrArg (fun P : ProbDist D ℝ => P j)
        ((tvDist_eq_zero_iff _ _).mp ((b i).antisymm (tvDist_nonneg _ _)))
    exact e.symm ▸ a
  exact fun a => ⟨K,a,fun i => ((tvDist_eq_zero_iff _ _).mpr rfl).le⟩

def unconstrained (μ : Law E) (x : Bool → E → X) := Budgets μ x (blank E) 0

theorem unconstrained_iff :
    r ∈ unconstrained μ x ↔
      ∃ (F B : Type) (_ : Fintype F) (_ : Fintype B) (ν : Law F)
        (p : F → E) (q : F → B) (h : ν.Push μ p), costs x h q ≤ r := by
  rw [unconstrained,budgets_zero]
  constructor
  · rintro ⟨F,B,i,j,ν,p,q,h,l,_⟩
    exact ⟨F,B,i,j,ν,p,q,h,l⟩
  rintro ⟨F,B,i,j,ν,p,q,h,l⟩
  exact ⟨F,B,i,j,ν,p,q,h,l,dominates_blank _⟩

theorem unconstrained_pull (x : Bool → E → X) (h : ρ.Push μ p) :
    unconstrained ρ (fun i => x i ∘ p) = unconstrained μ x := by
  unfold unconstrained
  rw [← Histogram.budgets_repeated x (blank E) h 0,unit_channel (onStates (blank E) p) (blank G)]

theorem unconstrained_uniform {v : ℝ} :
    (fun _ => v) ∈ unconstrained μ x ↔ singleRate μ x ≤ v := by
  rw [unconstrained,budgets_zero,allocated_iff,← exact_iff_dominated,exact_blank]

theorem disclosure_support (x : Bool → E → X) (h : ρ.Push μ p)
    (j : Injective fun w => (p w, d w)) :
    Allocated μ x (h.observe d) r ↔
      r - disclosure x h d ∈ unconstrained ρ (augmented x p d) := by
  rw [unconstrained_iff]
  constructor
  · intro a
    obtain ⟨F,B,i,b,ν,z,q,l,k,c,f,e⟩ := a.with_label
    let v : G ↪ E × D := ⟨fun w => (p w,d w),j⟩
    have eq : ν.mass (fun w => (z w,l w)) = ρ.mass v := by
      funext ⟨s,m⟩
      exact (k.observe_mass l s m).symm.trans (by rw [e]; exact h.observe_mass d s m)
    obtain ⟨u,g,w⟩ := Histogram.support_map ρ v eq
    have ez : p ∘ u = z := congrArg (Prod.fst ∘ ·) w
    have el : d ∘ u = l := congrArg (Prod.snd ∘ ·) w
    subst z l
    refine ⟨F,B,i,b,ν,u,q,g,fun m => ?_⟩
    have m' := c m
    rw [disclosure_costs x h g j f,Pi.add_apply] at m'
    exact le_sub_iff_add_le'.mpr m'
  rintro ⟨F,B,i,b,ν,u,q,g,c⟩
  let s := fun w => (q w,d (u w))
  have f : FactorsThrough (d ∘ u) s := fun _ _ e => congrArg Prod.snd e
  have e : (g.comp h).observe (d ∘ u) = h.observe d :=
    SameLaw.observe (fun m => g.mass (fun w => (p w,d w)) m) _ _
  rw [← e]
  apply allocated_read (g.comp h) _ f
  rw [disclosure_costs x h g j f]
  have k : costs (augmented x p d) g s ≤ r - disclosure x h d :=
    (costs_append (augmented x p d) g q (d := d)
      (fun _ _ _ eq => congrArg Prod.snd eq)).trans c
  exact fun m => le_sub_iff_add_le'.mp (k m)

end Rati.Condensation.TwoReader.Experiment
