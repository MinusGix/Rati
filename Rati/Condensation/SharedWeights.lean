/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.DecisionPrices

/-!
# One coalition distribution for every competing design

At a fixed decision tolerance, replace the maximum of the
three storage costs by a weighted average. The weighting is
chosen once and gives the same optimum, including at zero tolerance.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Set Rati.Learning Law

open Channel Rati.Math
variable {E X D : Type} [Fintype E] [Fintype D] [Nonempty D]
    {μ : Law E} {x : Bool → E → X} {K : Channel E D ℝ} {t : ℝ}

/-- Component budgets for delivering the target to tolerance t. -/
def Budgets (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) :
    Set (Option Bool → ℝ) :=
  {p | ∃ L, Allocated μ x L p ∧ ∀ z, tvDist (K z) (L z) ≤ t}

omit [Nonempty D] in
theorem budgets_iff {p : Option Bool → ℝ} :
    p ∈ Budgets μ x K t ↔
      ∃ (A : Type) (_ : Fintype A) (L : Channel E A ℝ),
        Allocated μ x L p ∧ L.Simulates K t := by
  classical
  constructor
  · rintro ⟨L,l,r⟩
    exact ⟨D,_,L,l,Channel.id,by rwa [id_comp]⟩
  rintro ⟨A,_,L,l,G,r⟩
  exact ⟨G.comp L,l.post G,r⟩

theorem budgets_uniform {v : ℝ} :
    (fun _ => v) ∈ Budgets μ x K t ↔ Region μ x K v t := by
  simp only [Budgets,mem_ofPred_eq,allocated_iff,← exact_iff_dominated,region_iff_exact]

omit [Nonempty D] in
theorem budgets_convex (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (t : ℝ) :
    Convex ℝ (Budgets μ x K t) := by
  classical
  rintro _ ⟨L,l,r⟩ _ ⟨M,m,s⟩ a b ha hb e
  obtain ⟨N,c,d⟩ := allocated_convex μ x l m ha hb e
  refine ⟨N,c,fun z => ?_⟩
  obtain ⟨S,u⟩ := event_gap K N z
  have h : N.eventValue (z,S) = a * L.eventValue (z,S) + b * M.eventValue (z,S) := by
    simp only [eventValue,d,Finset.sum_add_distrib,Finset.mul_sum]
  have f : K.eventValue (z,S) - L.eventValue (z,S) ≤ t :=
    (event_sub_le_tvDist _ _ _).trans (r z)
  have g : K.eventValue (z,S) - M.eventValue (z,S) ≤ t :=
    (event_sub_le_tvDist _ _ _).trans (s z)
  rw [← u,h]
  linear_combination a * f + b * g + (t - K.eventValue (z,S)) * e

theorem weights (μ : Law E) (x : Bool → E → X) (K : Channel E D ℝ) (a : 0 ≤ t) :
    ∃ w : ProbDist (Option Bool) ℝ,
      IsLeast (w.expect '' Budgets μ x K t) (minimumPrice μ x K t) := by
  classical
  let v := minimumPrice μ x K t
  let f (p : Option Bool → ℝ) (i : Option Bool) := p i - v
  have c : Convex ℝ (f '' Budgets μ x K t) := by
    rintro _ ⟨p,g,rfl⟩ _ ⟨q,h,rfl⟩ a b ha hb e
    refine ⟨_,budgets_convex μ x K t g h ha hb e,?_⟩
    funext i
    simp only [f,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    linear_combination v * e
  have l := least_price μ x K a
  have pos : ∀ u ∈ f '' Budgets μ x K t, ∃ i, 0 ≤ u i := by
    rintro _ ⟨p,⟨L,⟨F,B,i,j,ν,z,q,s,h,r⟩,d⟩,rfl⟩
    obtain ⟨k,b⟩ := finMax_exists p
    have y := (costs_le s q).mp (h.trans (show p ≤ fun _ => finMax p from le_finMax p))
    exact ⟨k,sub_nonneg.mpr ((l.2 (budgets_uniform.mp
      ⟨L,allocated_iff.mpr ⟨F,B,i,j,ν,z,q,s,y,r⟩,d⟩)).trans_eq b)⟩
  obtain ⟨p,g,h,k⟩ := mixture_of_nonneg c pos
  let w : ProbDist (Option Bool) ℝ := ⟨p,g,h⟩
  refine ⟨w,⟨_,budgets_uniform.mpr l.1,w.expect_const _⟩,?_⟩
  rintro _ ⟨u,b,rfl⟩
  have z : 0 ≤ w.expect (f u) := k _ (mem_image_of_mem f b)
  simpa only [f,ProbDist.expect_sub,ProbDist.expect_const,sub_nonneg] using z

end Rati.Condensation.TwoReader.Experiment
