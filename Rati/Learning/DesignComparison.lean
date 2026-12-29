/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.EventTask

/-!
# One decision problem against a whole class of designs

Allow an arbitrary collection of observation laws and prices.
Mixing two designs must be feasible at the weighted price.
A lower bound on worst-row error plus price then has a single
witness. This part needs neither compactness nor closedness.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y : Type*} [Fintype X] [Fintype Y]
    {C : Channel X Y ℝ → ℝ → Prop} {t : ℝ}

/-- Price bounds can include a hard budget, a linear penalty, or both. -/
def ConvexDesign {V : Type*} [Add V] [SMul ℝ V] (C : Channel X Y ℝ → V → Prop) : Prop :=
  ∀ ⦃K L p q⦄, C K p → C L q → ∀ ⦃a b : ℝ⦄, 0 ≤ a → 0 ≤ b → a + b = 1 →
    ∃ M, C M (a • p + b • q) ∧ ∀ x y, M x y = a * K x y + b * L x y

/-- Lower bounds on the value of the game with the tester moving
last give the same lower bounds when the tester moves first. -/
theorem ConvexDesign.witness [Nonempty X] (h : ConvexDesign C) (K : Channel X Y ℝ)
    (lower : ∀ L p, C L p → ∃ x, t ≤ tvDist (K x) (L x) + p) :
    ∃ (π : ProbDist X ℝ) (u : X → Y → ℝ), UnitPayoff u ∧
      ∀ L p, C L p → t ≤ K.score (weighted π u) - L.score (weighted π u) + p := by
  classical
  let gap (L : Channel X Y ℝ) (p : ℝ) (j : X × Finset Y) :=
    K.eventValue j - L.eventValue j + p - t
  let T : Set (X × Finset Y → ℝ) := {v | ∃ L p, C L p ∧ gap L p = v}
  have conv : Convex ℝ T := by
    rintro _ ⟨L,p,l,rfl⟩ _ ⟨M,q,m,rfl⟩ a b ha hb e
    obtain ⟨N,r,k⟩ := h l m ha hb e
    change C N (a*p + b*q) at r
    refine ⟨_,_,r,?_⟩
    funext j
    have s : N.eventValue j = a * L.eventValue j + b * M.eventValue j := by
      simp only [eventValue,k,Finset.sum_add_distrib,Finset.mul_sum]
    simp only [gap,s,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination (t - K.eventValue j) * e
  have pos : ∀ v ∈ T, ∃ j, 0 ≤ v j := by
    rintro _ ⟨L,p,l,rfl⟩
    obtain ⟨x,b⟩ := lower L p l
    obtain ⟨s,k⟩ := event_gap K L x
    exact ⟨(x,s),sub_nonneg.mpr (by rwa [k])⟩
  obtain ⟨w,n,z,b⟩ := mixture_of_nonneg conv pos
  let W : ProbDist (X × Finset Y) ℝ := ⟨w,n,z⟩
  obtain ⟨π,u,c,g⟩ := event_task W
  refine ⟨π,u,c,fun L p l => ?_⟩
  have d : 0 ≤ W.expect (gap L p) := b _ ⟨L,p,l,rfl⟩
  rw [g,g]
  simpa only [gap,ProbDist.expect_sub,ProbDist.expect_add,ProbDist.expect_const,
    sub_nonneg] using d

variable [Nonempty X] [Nonempty Y]

/-- Suppose the designer can also decide how to read the output.
One bounded task witnesses the bound against every allowed channel,
even with its own optimal decision rule. -/
theorem ConvexDesign.decision (h : ConvexDesign C)
    (read : ∀ ⦃L p⦄, C L p → ∀ G : Channel Y Y ℝ, C (G.comp L) p)
    (K : Channel X Y ℝ) (lower : ∀ L p, C L p → t ≤ L.deficiency K + p) :
    ∃ (π : ProbDist X ℝ) (u : X → Y → ℝ), UnitPayoff u ∧
      ∀ L p, C L p → t ≤ K.bayesValue π u - L.bayesValue π u + p := by
  classical
  have err (L : Channel X Y ℝ) (p : ℝ) (l : C L p) :
      ∃ x, t ≤ tvDist (K x) (L x) + p := by
    obtain ⟨x,e⟩ := finMax_exists (fun y => tvDist (K y) (L y))
    refine ⟨x,(lower L p l).trans (add_le_add_left (simulates_iff_deficiency.mp ?_) _)⟩
    exact ⟨Channel.id,fun y => by
      rw [id_comp]
      exact (le_finMax (fun z => tvDist (K z) (L z)) y).trans_eq e⟩
  obtain ⟨π,u,b,r⟩ := h.witness K err
  refine ⟨π,u,b,fun L p l => ?_⟩
  let f := weighted π u
  obtain ⟨d,k⟩ := finMax_exists (L.payoff f)
  have z := r _ _ (read l (ofDet d))
  rw [Simulation.score_ofDet] at z
  exact z.trans (add_le_add_left (sub_le_sub (le_finMax (K.payoff f) _root_.id) k.le) _)

end Rati.Learning.Channel
