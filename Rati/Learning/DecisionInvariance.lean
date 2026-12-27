/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Decisions
import Rati.Learning.Gains
import Rati.Learning.Deficiency
import Rati.Learning.ChannelPower

/-!
# Moving between presentations of the same decision sets
-/

noncomputable section
namespace Rati.Learning.Channel
open Set

variable {X Y Z A : Type} [Fintype X] [Fintype Y] [Fintype Z] [Fintype A]
    {K : Channel X Y ℝ} {L : Channel X Z ℝ}

omit [Fintype X] in
theorem power_of_decisions (h : K.decisions = L.decisions) (n : ℕ) :
    (K.power n).decisions = (L.power n).decisions := by
  obtain ⟨p,q⟩ := decisions_eq.mp h
  exact decisions_eq.mpr ⟨p.power n,q.power n⟩

theorem optimum_of_decisions [Nonempty A] (h : K.decisions = L.decisions) (u : X → A → ℝ) :
    K.optimum u = L.optimum u := by
  obtain ⟨p,q⟩ := decisions_eq.mp h
  exact le_antisymm (q.optimum_le u) (p.optimum_le u)

theorem bayes_of_decisions [Nonempty A] (h : K.decisions = L.decisions)
    (w : ProbDist X ℝ) (u : X → A → ℝ) : K.bayesValue w u = L.bayesValue w u :=
  optimum_of_decisions h (weighted w u)

theorem gains_of_decisions {B : Type} [Fintype B]
    {M : Channel X A ℝ} {N : Channel X B ℝ} (h : K.decisions = L.decisions)
    (g : M.decisions = N.decisions) (w : X → ℝ) : K.gains M w = L.gains N w := by
  ext z
  constructor
  · rintro ⟨D,i,j,u,p,rfl⟩
    exact ⟨D,i,j,u,p,congrArg₂ (· - ·) (optimum_of_decisions g u) (optimum_of_decisions h u)⟩
  rintro ⟨D,i,j,u,p,rfl⟩
  exact ⟨D,i,j,u,p,congrArg₂ (· - ·) (optimum_of_decisions g.symm u)
    (optimum_of_decisions h.symm u)⟩

end Rati.Learning.Channel
