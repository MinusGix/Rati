/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ComparisonTables

/-!
# Uniform stability of a comparison with every finite auxiliary
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Comparison
open Real Set Rati.Learning Law

variable {E X A : Type} [Fintype E] [Fintype A] [Nonempty A]
  (μ : Law E) (x : Bool → E → X) (K : Channel E A ℝ) (dir : Direction)

/-- The gap is bounded uniformly over finite auxiliary experiments
of tension at most v. Negative gaps are never needed. -/
def Bound (v ε : ℝ) : Prop :=
  ∀ {F B : Type} [Fintype F] [Fintype B] [Nonempty B] {ν : Law F} {p : F → E}
    (h : ν.Push μ p) (q : F → B), tension ν (fun i => x i ∘ p) q ≤ v →
      gap K dir (h.observe q) ≤ ε

theorem bound_iff (v ε : ℝ) :
    Bound μ x K dir v ε ↔
      ∀ t : Table μ, cost x t ≤ v → gap K dir (signal t) ≤ ε := by
  constructor
  · intro h t a
    obtain ⟨G,g,ρ,r,s,w,_,c,d⟩ := realize x t
    rw [← d]
    exact h w s (c.trans_le a)
  intro h F B i j b ν p a q v
  obtain ⟨t,d,f⟩ := table_of x K dir a q
  exact f.trans (h t (d.trans v))

/-- At any feasible budget the worst directed comparison is
attained using at most three more labels than source atoms. -/
theorem worst {v : ℝ} (a : singleRate μ x ≤ v) :
    ∃ t : Table μ, cost x t ≤ v ∧ Bound μ x K dir v (gap K dir (signal t)) := by
  let := compact μ
  obtain ⟨G,g,ρ,r,s,_,h,e⟩ := singleRate_attained x μ
  obtain ⟨z,k,_⟩ := table_of x K dir h s
  have c : IsCompact {t : Table μ | cost x t ≤ v} :=
    (isClosed_le (continuous_cost x) continuous_const).isCompact
  obtain ⟨t,b,m⟩ := c.exists_isMaxOn ⟨z,k.trans (e.trans_le a)⟩
    (continuous_signal K dir).continuousOn
  exact ⟨t,b,(bound_iff μ x K dir _ _).mpr fun _ y => m y⟩

/-- A non-strict comparison at v survives a positive increase in
the budget at any strictly larger tolerance. The increase does
not depend on the extension, the labels, the prior or the task. -/
theorem stable {v ε η : ℝ} (a : Bound μ x K dir v ε) (b : ε < η) :
    ∃ δ : ℝ, 0 < δ ∧ Bound μ x K dir (v+δ) η := by
  let := compact μ
  let bad := {t : Table μ | η ≤ gap K dir (signal t)}
  have c : IsCompact bad := (isClosed_le continuous_const (continuous_signal K dir)).isCompact
  rw [bound_iff] at a
  by_cases h : bad.Nonempty
  · obtain ⟨t,f,g⟩ := c.exists_isMinOn h (continuous_cost x).continuousOn
    have k : v < cost x t := lt_of_not_ge fun y => b.not_ge (le_trans f (a t y))
    refine ⟨(cost x t-v)/2,half_pos (sub_pos.mpr k),
      (bound_iff μ x K dir _ _).mpr fun y d => ?_⟩
    apply le_of_not_gt
    intro m
    have r : cost x t ≤ cost x y := g (show y ∈ bad from m.le)
    linarith only [k,d,r]
  exact ⟨1,one_pos,(bound_iff μ x K dir _ _).mpr fun y _ =>
    le_of_not_gt fun m => h ⟨y,m.le⟩⟩

end Rati.Condensation.TwoReader.Comparison
