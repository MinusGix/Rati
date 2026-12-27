/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChannelRows
import Rati.Condensation.ExactCommon

/-!
# A row and support test for decision equivalence with a fact
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function
variable {E J D X : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

/-- Equal facts give identical rows. Distinct facts have disjoint supports. -/
def FactRows (j : E → J) (K : Channel E D ℝ) : Prop :=
  ∀ a b d, (j a = j b → K a d = K b d) ∧ (0 < K a d → 0 < K b d → j a = j b)

theorem fact_rows_iff (μ : Law E) (j : E → J) :
    (μ.push_id.observe j).decisions = K.decisions ↔ FactRows j K := by
  classical
  constructor
  · intro a i l d
    constructor
    · obtain ⟨U,_,τ,f,rfl⟩ := shared_rule μ j a
      intro u
      rw [shared_rule_row,shared_rule_row,u]
    obtain ⟨F,_,ν,p,t,g,rfl⟩ := μ.realize_channel K
    have f := (ν.given_zero_iff _ _).mp ((fact_decisions j g).mp a).1
    rw [observe_possible,observe_possible]
    rintro ⟨s,rfl,rfl⟩ ⟨w,rfl,k⟩
    exact f k.symm
  intro a
  obtain ⟨F,_,ν,p,t,g,rfl⟩ := μ.realize_channel K
  apply (fact_decisions j g).mpr
  constructor
  · apply (ν.given_zero_iff _ _).mpr
    intro s w e
    exact (a _ _ (t w)).2 ((observe_possible ..).mpr ⟨s,rfl,e⟩)
      ((observe_possible ..).mpr ⟨w,rfl,rfl⟩)
  have : Nonempty (ProbDist D ℝ) := μ.nonempty.map (g.observe t)
  have v : FactorsThrough (g.observe t).kernel j := by
    intro s w e
    ext d
    exact (a s w d).1 e
  obtain ⟨f,b⟩ := (factorsThrough_iff _).mp v
  have u : (μ.push_id.observe j).BlackwellDominates (g.observe t) := by
    refine ⟨⟨f⟩,?_⟩
    have z : μ.push_id.observe (j ∘ id) = Channel.ofDet j := by
      rw [← μ.push_id.observe_map id j,observe_state,Channel.comp_id]
    change Channel.comp _ (μ.push_id.observe (j ∘ id)) = _
    rw [z]
    ext i d
    simp [Channel.comp_apply,b]
  exact Push.entropy_le u id

theorem direct_rows_iff :
    directPrice μ x K = 0 ↔ HasPerfect x μ ∧ FactRows (part x Finset.univ) K := by
  rw [direct_zero_iff,fact_rows_iff]

end Rati.Condensation.TwoReader.Experiment
