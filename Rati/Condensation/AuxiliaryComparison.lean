/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AuxiliaryValue
import Rati.Learning.ComparisonContinuity

/-!
# Bounded alphabets suffice to maximize either loss of information
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Comparison
open Real Set Rati.Learning Law

/-- Which experiment must be simulated? The reference stays
fixed while the auxiliary observation varies. -/
inductive Direction where
  | toRecord
  | fromRecord

variable {E F X B A : Type} [Fintype E] [Fintype F] [Fintype B] [Nonempty B]
    [Fintype A] [Nonempty A] {μ : Law E} {ν : Law F} {p : F → E}
    (x : Bool → E → X) (K : Channel E A ℝ) (dir : Direction)

def gap (L : Channel E B ℝ) :=
  match dir with
  | .toRecord => K.deficiency L
  | .fromRecord => L.deficiency K

theorem reduce_gap (h : ν.Push μ p) (q : F → B) :
    ∃ (G : Type) (_ : Fintype G) (ρ : Law G) (r : G → E) (s : G → ValueLabels E) (a : ρ.Push μ r),
      tension ρ (fun i => x i ∘ r) s ≤ tension ν (fun i => x i ∘ p) q ∧
      gap K dir (h.observe q) ≤ gap K dir (a.observe s) := by
  have : Nonempty E := μ.nonempty
  cases dir
  · obtain ⟨w,u,f,e⟩ := (Channel.worst_problem K (h.observe q)).1
    obtain ⟨G,g,ρ,r,s,a,b,t⟩ := reduce_value x h q (Channel.weighted w u)
    refine ⟨G,g,ρ,r,s,a,b,?_⟩
    have v : (a.observe s).bayesValue w u = (h.observe q).bayesValue w u := t
    rw [gap,gap,e,← v,sub_le_iff_le_add']
    exact (Channel.best_simulation _ _).1.bayes Channel.deficiency_nonneg w f
  obtain ⟨w,u,f,e⟩ := (Channel.worst_problem (h.observe q) K).1
  obtain ⟨G,g,ρ,r,s,a,b,t⟩ := reduce_value x h q (Channel.weighted w u)
  refine ⟨G,g,ρ,r,s,a,b,?_⟩
  have v : (a.observe s).bayesValue w u = (h.observe q).bayesValue w u := t
  rw [gap,gap,e,← v,sub_le_iff_le_add']
  exact (Channel.best_simulation _ _).1.bayes Channel.deficiency_nonneg w f

theorem continuous_gap [Nonempty E] {T : Type} [TopologicalSpace T]
    {L : T → Channel E B ℝ} (c : ∀ e b, Continuous fun t => L t e b) :
    Continuous fun t => gap K dir (L t) := by
  cases dir
  · exact Channel.continuous_deficiency (K := fun _ => K) (fun _ _ => continuous_const) c
  exact Channel.continuous_deficiency c (L := fun _ => K) (fun _ _ => continuous_const)

end Rati.Condensation.TwoReader.Comparison
