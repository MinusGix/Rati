/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ResampleCharge
import Rati.Condensation.ExperimentRegion
import Rati.Condensation.AuxiliaryMinimum

/-!
# The bottom of the experiment price region

An optimal auxiliary for the original two reports might look at
state information missing from the reports. Redraw its input given
the pair of reports. This preserves the law relevant to tension
and removes any charge for revealing that extra state information.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {x : Bool → E → X}
    {K : Channel E D ℝ} {v a : ℝ}

variable {F B : Type} [Fintype F] {ν : Law F} {p : F → E}

/-- Even when the two reports together do not identify the state,
every tension value occurs as the price of a finite experiment. -/
theorem redraw_price (x : Bool → E → X) (h : ν.Push μ p) (q : F → B) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → B) (d : ρ.Push μ r),
      price x d s = tension ν (fun i => x i ∘ p) q := by
  let y := fun i => x i ∘ p
  obtain ⟨U,i,κ,f,m⟩ := ν.resample (fun _ : Unit => reports y)
  have b := m ()
  let u := fun w : F × U => f () w.1 w.2
  let r := p ∘ Prod.fst (β := U)
  let ρ := ν.prod κ
  have d : ρ.Push μ r := (ν.prod_fst κ).comp h
  have e : (fun j => y j ∘ u) = (fun j => x j ∘ r) := by
    funext j w
    have a : reports y (u w) = reports y w.1 := b.same _ _
    cases j
    · exact congrArg Prod.fst a
    exact congrArg Prod.snd a
  have c : ρ.Push ν u := b.push
  have g := objective_pull c y q
  rw [e,objective_eq_tension ν] at g
  have t : ρ.given (q ∘ u) r = hiddenEntropy ν y q := by
    have l : ρ.given (q ∘ u) r ≤ ρ.given (q ∘ u) (reports (fun j => y j ∘ u)) := by
      rw [e]
      exact ρ.given_le _ (fun _ _ k => congrArg (reports x) k)
    exact le_antisymm (l.trans_eq (c.given q (reports y)))
      (le_trans (b.given q).symm.le (ρ.given_le _ fun _ _ k => congrArg p k))
  refine ⟨_,_,ρ,r,q ∘ u,d,?_⟩
  rw [price,g,t,add_sub_cancel_right]

theorem floor_le (h : Region μ x K v a) : singleRate μ x ≤ v := by
  obtain ⟨_,_,_,_,_,_,q,p,b,_⟩ := h
  exact (singleRate_le x p q).trans ((tension_le_price x p q).trans b)

theorem floor_attained (μ : Law E) (x : Bool → E → X) :
    ∃ (F : Type) (_ : Fintype F) (ν : Law F) (p : F → E)
      (q : F → Labels E) (h : ν.Push μ p), price x h q = singleRate μ x := by
  obtain ⟨F,i,ν,p,q,_,h,b⟩ := singleRate_attained x μ
  rw [← b]
  exact redraw_price x h q

theorem region_one :
    Region μ x K v 1 ↔ singleRate μ x ≤ v := by
  refine ⟨floor_le,fun b => ?_⟩
  obtain ⟨F,i,ν,p,q,h,o⟩ := floor_attained μ x
  exact ⟨F,Labels E,i,inferInstance,ν,p,q,h,o.trans_le b,
    ⟨fun _ => K (Classical.choice μ.nonempty)⟩,
    fun _ => tvDist_le_one _ _⟩

end Rati.Condensation.TwoReader.Experiment
