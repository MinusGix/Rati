/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.DesignComparison
import Rati.Math.FinitePrices

/-!
# A bounded decision test and prices for all resource constraints

For a strict budget the lower bound remains valid off budget
when the designer pays a fixed linear price for each overrun
and receives the same rate for any saving.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I] [Nonempty X]
    {C : Channel X Y ℝ → (I → ℝ) → Prop} {t : ℝ} {v : I → ℝ}

theorem ConvexDesign.multipliers (h : ConvexDesign C) (K : Channel X Y ℝ)
    (slack : ∃ L p, C L p ∧ ∀ i, p i < v i)
    (lower : ∀ L p, C L p → p ≤ v → ∃ x, t ≤ tvDist (K x) (L x)) :
    ∃ (c : I → ℝ) (π : ProbDist X ℝ) (u : X → Y → ℝ),
      (∀ i, 0 ≤ c i) ∧ UnitPayoff u ∧
      ∀ L p, C L p → t ≤ K.score (weighted π u) - L.score (weighted π u) +
        ∑ i, c i * (p i - v i) := by
  classical
  let gap (L : Channel X Y ℝ) (p : I → ℝ) : I ⊕ (X × Finset Y) → ℝ :=
    Sum.elim (fun i => p i - v i) (fun j => K.eventValue j - L.eventValue j - t)
  let T := {w | ∃ L p, C L p ∧ gap L p = w}
  have conv : Convex ℝ T := by
    rintro _ ⟨L,p,l,rfl⟩ _ ⟨M,q,m,rfl⟩ a b ha hb e
    obtain ⟨N,r,k⟩ := h l m ha hb e
    refine ⟨_,_,r,?_⟩
    funext j
    cases j with
    | inl i =>
      simp only [gap,Sum.elim_inl,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination v i * e
    | inr j =>
      have s : N.eventValue j = a * L.eventValue j + b * M.eventValue j := by
        simp only [eventValue,k,Finset.sum_add_distrib,Finset.mul_sum]
      simp only [gap,s,Sum.elim_inr,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
      linear_combination (t - K.eventValue j) * e
  obtain ⟨L,p,l,e⟩ := slack
  have strict : ∃ w ∈ T, ∀ i, w (.inl i) < 0 :=
    ⟨gap L p,⟨L,p,l,rfl⟩,fun i => sub_neg.mpr (e i)⟩
  have pos (w) (m : w ∈ T) (d : ∀ i, w (.inl i) ≤ 0) : ∃ j, 0 ≤ w (.inr j) := by
    obtain ⟨M,q,a,rfl⟩ := m
    obtain ⟨x,b⟩ := lower M q a fun i => sub_nonpos.mp (d i)
    obtain ⟨s,k⟩ := event_gap K M x
    exact ⟨(x,s),sub_nonneg.mpr (b.trans_eq k.symm)⟩
  obtain ⟨c,w,g,n,r,b⟩ := finite_prices conv strict pos
  let W : ProbDist (X × Finset Y) ℝ := ⟨w,n,r⟩
  obtain ⟨π,u,a,k⟩ := event_task W
  refine ⟨c,π,u,g,a,fun M q m => ?_⟩
  have d : 0 ≤ (∑ i, c i * (q i - v i)) +
      W.expect (fun j => K.eventValue j - M.eventValue j - t) := b _ ⟨M,q,m,rfl⟩
  rw [k,k,add_comm]
  rwa [ProbDist.expect_sub,ProbDist.expect_const,ProbDist.expect_sub,
    ← add_sub_assoc,sub_nonneg] at d

theorem ConvexDesign.priced_task [Nonempty Y] (h : ConvexDesign C)
    (read : ∀ ⦃L p⦄, C L p → ∀ G : Channel Y Y ℝ, C (G.comp L) p)
    (K : Channel X Y ℝ) (slack : ∃ L p, C L p ∧ ∀ i, p i < v i)
    (lower : ∀ L p, C L p → p ≤ v → t ≤ L.deficiency K) :
    ∃ (c : I → ℝ) (π : ProbDist X ℝ) (u : X → Y → ℝ),
      (∀ i, 0 ≤ c i) ∧ UnitPayoff u ∧
      ∀ L p, C L p → t ≤ K.bayesValue π u - L.bayesValue π u +
        ∑ i, c i * (p i - v i) := by
  classical
  have err (L : Channel X Y ℝ) (p : I → ℝ) (l : C L p) (a : p ≤ v) :
      ∃ x, t ≤ tvDist (K x) (L x) := by
    obtain ⟨x,e⟩ := finMax_exists (fun y => tvDist (K y) (L y))
    refine ⟨x,(lower L p l a).trans (simulates_iff_deficiency.mp ?_)⟩
    exact ⟨Channel.id,fun y => by
      rw [id_comp]
      exact (le_finMax (fun z => tvDist (K z) (L z)) y).trans_eq e⟩
  obtain ⟨c,π,u,g,b,r⟩ := h.multipliers K slack err
  refine ⟨c,π,u,g,b,fun L p l => ?_⟩
  let f := weighted π u
  obtain ⟨d,k⟩ := finMax_exists (L.payoff f)
  have z := r _ _ (read l (ofDet d))
  rw [Simulation.score_ofDet] at z
  exact z.trans (add_le_add_left (sub_le_sub (le_finMax (K.payoff f) _root_.id) k.le) _)

end Rati.Learning.Channel
