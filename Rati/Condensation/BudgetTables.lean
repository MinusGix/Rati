/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FiniteSimulation

/-!
# Feasibility with three budgets and a prescribed experiment

A compact set of tables suffices at every price and tolerance.
It is independent of the objective used to compare the bills.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Comparison
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E}
    {x : Bool → E → X} {K : Channel E D ℝ} {r : Option Bool → ℝ} {a v : ℝ}

abbrev Tables (μ : Law E) (D : Type) [Fintype D] := JointTable μ (Alphabet E D)

def tableCosts (x : Bool → E → X) (t : Tables μ D) (i : Option Bool) :=
  let cond := fun {T : Type} (f : E → T) =>
    Weighted.entropy t.val (fun z => (f z.1,z.2)) - Weighted.entropy t.val Prod.snd
  let common := μ.H id - cond id
  match i with
  | some j => cond (x j) + common - μ.H (x j)
  | none => cond (x false) + cond (x true) + common - μ.H (reports x)

theorem tableCosts_le (t : Tables μ D) :
    tableCosts x t ≤ (fun _ => v) ↔ tableRates μ x id t.val ≤ v := by
  unfold tableRates
  simp only [max_le_iff]
  constructor
  · exact fun h => ⟨⟨h (some false),h (some true)⟩,h none⟩
  rintro ⟨⟨l,k⟩,j⟩ (_|(_|_))
  · exact j
  · exact l
  exact k

theorem continuous_tableCosts (μ : Law E) (x : Bool → E → X) (D : Type) [Fintype D]
    (i : Option Bool) : Continuous (fun t : Tables μ D => tableCosts x t i) := by
  have c {T : Type} (f : E → T) := ((Weighted.continuous_entropy
    (fun z : E × Alphabet E D => (f z.1,z.2))).sub (Weighted.continuous_entropy Prod.snd)).comp
    (continuous_subtype_val (p := fun z => z ∈ Weighted.allowed μ Prod.fst))
  have j := continuous_const (y := μ.H id) |>.sub (c id)
  cases i with
  | some l => exact ((c (x l)).add j).sub continuous_const
  | none => exact (((c (x false)).add (c (x true))).add j).sub continuous_const

theorem table_costs (x : Bool → E → X) {F : Type} [Fintype F] {ν : Law F}
    {t : Tables μ D} {e : F → E × Alphabet E D} (h : ν.Push μ (Prod.fst ∘ e))
    (m : ∀ i, ν.mass e i = t.val i) :
    tableCosts x t = costs x h (Prod.snd ∘ e) := by
  funext i
  cases i <;> simp only [tableCosts,costs,Weighted.entropy_eq m,given] <;> rfl

variable [Nonempty D]

theorem budgets_tables :
    r ∈ Budgets μ x K a ↔
      ∃ t : Tables μ D, tableCosts x t ≤ r ∧ (signal t).deficiency K ≤ a := by
  have : Nonempty E := μ.nonempty
  rw [budgets_design]
  constructor
  · rintro ⟨F,B,i,j,ν,p,q,h,l,G,g⟩
    obtain ⟨A,f,ρ,u,s,w,o,c,d⟩ := reduce_accounts x h q G
    let e := fun z => (u z,s z)
    let t : Tables μ D := ⟨ρ.mass e,Weighted.pad (e := e) («π» := Prod.fst) w⟩
    let H : Channel (Alphabet E D) D ℝ := ⟨fun z => G (o z)⟩
    have m : w.observe s = signal t := by
      ext y b
      exact w.observe_apply s y b
    refine ⟨t,(table_costs x (e := e) (t := t) w (fun _ => rfl)).trans_le (c.trans l),
      Channel.simulates_iff_deficiency.mp ⟨H,?_⟩⟩
    unfold H
    rw [← m,d]
    exact g
  rintro ⟨t,l,g⟩
  obtain ⟨A,i,ρ,e,_,w,k⟩ := Weighted.restrict t.property
  have m : w.observe (Prod.snd ∘ e) = signal t := by
    ext y b
    rw [w.observe_apply]
    exact congrArg (· / μ.p y) (k (y,b))
  refine ⟨A,_,i,inferInstance,ρ,_,_,w,(table_costs x (t := t) w k).symm.trans_le l,?_⟩
  rw [m]
  exact Channel.simulates_iff_deficiency.mpr g

theorem continuous_table_error (μ : Law E) (K : Channel E D ℝ) :
    Continuous (fun t : Tables μ D => (signal t).deficiency K) := by
  have : Nonempty E := μ.nonempty
  apply Channel.continuous_deficiency _ (fun _ _ => continuous_const)
  intro i j
  change Continuous (fun t : Tables μ D => t.val (i,j) / μ.p i)
  exact ((continuous_apply (i,j)).comp continuous_subtype_val).div_const _

end Rati.Condensation.TwoReader.Experiment
