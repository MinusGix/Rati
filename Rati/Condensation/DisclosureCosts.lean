/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.BudgetProfiles

/-!
# Charging the output of an experiment separately

Write the realized output on both reports. If the shared
signal already determines that output, the three costs change
by fixed conditional mutual informations. An output already
on both reports may always be added to the shared signal.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function

variable {E G F X Y D B : Type} [Fintype E] [Fintype G] [Fintype F]
    {μ : Law E} {ρ : Law G} {ν : Law F} {p : G → E} {u : F → G}
    {q : F → B} {d : G → D} {x : Bool → E → X} {r : Option Bool → ℝ}

/-- Reports after both readers have seen the label. -/
def augmented (x : Bool → E → X) (p : G → E) (d : G → D) (i : Bool) (z : G) :=
  (x i (p z),d z)

/-- Conditional information about the state revealed by a label,
relative to a single report or both reports. -/
def disclosure (x : Bool → E → X) (_ : ρ.Push μ p) (d : G → D) : Option Bool → ℝ
  | some i => ρ.given d (x i ∘ p) - ρ.given d p
  | none => ρ.given d (reports x ∘ p) - ρ.given d p

theorem disclosure_nonneg (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) :
    0 ≤ disclosure x h d := by
  rintro (_|i)
  · exact sub_nonneg.mpr (ρ.given_le _ fun _ _ e => congrArg (reports x) e)
  exact sub_nonneg.mpr (ρ.given_le _ fun _ _ e => congrArg (x i) e)

theorem disclosure_pull (x : Bool → E → X) (h : ρ.Push μ p) (d : G → D) (k : ν.Push ρ u) :
    disclosure x (k.comp h) (d ∘ u) = disclosure x h d := by
  funext i
  cases i <;> simp only [disclosure,← comp_assoc,k.given]

omit [Fintype E] [Fintype G] in
theorem given_attach {t : F → D} (a : FactorsThrough t q) (y : F → X) :
    ν.given (fun w => (y w,t w)) q = ν.given y q := by
  unfold given
  congr 1
  apply ν.H_congr
  simp only [Prod.mk.injEq]
  exact fun _ _ => ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,a h.2⟩,h.2⟩⟩

theorem disclosure_costs (x : Bool → E → X) (h : ρ.Push μ p) (k : ν.Push ρ u)
    (j : Injective fun w => (p w, d w)) (a : FactorsThrough (d ∘ u) q) :
    costs x (k.comp h) q = disclosure x h d + costs (augmented x p d) k q := by
  have state : ρ.H id = μ.H id + ρ.given d p := by
    have e : ρ.H id = ρ.H (fun z => (d z,p z)) := by
      refine ρ.H_congr fun a b => ⟨fun f => congrArg (fun z => (d z,p z)) f,fun f => j ?_⟩
      exact congrArg Prod.swap f
    have b : ρ.H p = μ.H id := h.H id
    rw [e,given,b,add_sub_cancel]
  have private_eq (i) : ν.given (augmented x p d i ∘ u) q = ν.given (x i ∘ p ∘ u) q :=
    given_attach a (x i ∘ p ∘ u)
  have c : ν.given u q = ν.given (p ∘ u) q := by
    rw [← given_attach a (p ∘ u)]
    unfold given
    congr 1
    exact ν.H_congr fun _ _ => by simp [j.eq_iff]
  have base (i) : ρ.H (augmented x p d i) = μ.H (x i) + ρ.given d (x i ∘ p) := by
    rw [given,h.H,add_sub_cancel]
    exact ρ.H_congr fun _ _ => by simp [augmented,and_comm]
  have joint : ρ.H (reports (augmented x p d)) =
      μ.H (reports x) + ρ.given d (reports x ∘ p) := by
    rw [given,h.H,add_sub_cancel]
    exact ρ.H_congr fun _ _ => by simp [reports,augmented]; tauto
  funext i
  cases i <;> simp only [Pi.add_apply,costs,disclosure,private_eq,c,state,base,joint] <;> ring

theorem costs_append (y : Bool → G → Y) (k : ν.Push ρ u) (q : F → B)
    (a : ∀ i, FactorsThrough d (y i)) :
    costs y k (fun w => (q w,d (u w))) ≤ costs y k q := by
  intro i
  have l : ν.H q ≤ ν.H (fun w => (q w,d (u w))) :=
    ν.H_mono fun _ _ h => congrArg Prod.fst h
  have c : ν.given (fun w => (q w,d (u w))) u = ν.given q u :=
    given_attach (t := d ∘ u) (fun _ _ e => congrArg d e) _
  have b (j) : ν.given (fun w => (q w,d (u w))) (y j ∘ u) = ν.given q (y j ∘ u) :=
    given_attach (t := d ∘ u) (fun _ _ e => a j e) _
  rw [← add_le_add_iff_right (ν.given q u),← account_costs,← c,← account_costs]
  rcases i with _|(_|_) <;> simp only [account,sharedCosts,b] <;> linarith only [l]

end Rati.Condensation.TwoReader.Experiment
