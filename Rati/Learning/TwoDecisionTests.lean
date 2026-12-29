/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.CombinedBets
import Rati.Learning.DecisionStability
import Rati.Learning.Decisions

/-!
# Two tasks for a complete reference, with arbitrary rivals

The first bounds information unavailable from the reference.
The second tests whether its decision value was retained. Both
are fixed in advance at the same prior, without any assumption
about how a competing experiment was produced.
-/

noncomputable section
namespace Rati.Learning.Channel.DecisionTest
open Set Rati.Math Filter
open scoped Topology

variable {Θ Y Z A D : Type} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
    [Fintype Z] [Nonempty Z] [Fintype A] [Nonempty A] [Fintype D] [Nonempty D]
    {B : Channel Θ Y ℝ} {π : ProbDist Θ ℝ} {u : Θ → A → ℝ} {v : Θ → D → ℝ} {C d : ℝ}

structure Pair (B : Channel Θ Y ℝ) (π : ProbDist Θ ℝ)
    (u : Θ → A → ℝ) (v : Θ → D → ℝ) (C d : ℝ) : Prop where
  pos : 0 < C
  margin : 0 < d
  bounded : UnitPayoff u
  bounded' : UnitPayoff v
  extra : ∀ {I : Type} [Fintype I] [Nonempty I] (K : Channel Θ I ℝ),
    B.deficiency K ≤ C * (K.bayesValue π u - B.bayesValue π u)
  lost : ∀ {I : Type} [Fintype I] [Nonempty I] (K : Channel Θ I ℝ),
    d * K.deficiency B ≤ B.bayesValue π v - K.bayesValue π v +
      (1 + d) * B.deficiency K

theorem two_tests (h : B.Complete) (p : ∀ θ, 0 < π θ) :
    ∃ w : Θ → Option Θ → ℝ, ∃ C d, Pair B π w (forecast B π) C d := by
  obtain ⟨w,b,C,a,e⟩ := extra_test h p
  obtain ⟨d,m,f⟩ := Certifies.stable (forecast_certifies B p) (forecast_unit B π) p
  exact ⟨w,C,d,a,m,b,forecast_unit B π,e,f⟩

variable (h : Pair B π u v C d)
include h

omit [Nonempty Θ] in
/-- One-sided tolerances suffice. -/
theorem Pair.bound (K : Channel Θ Z ℝ) {x y : ℝ}
    (a : K.bayesValue π u - B.bayesValue π u ≤ x)
    (b : B.bayesValue π v - K.bayesValue π v ≤ y) :
    B.deficiency K ≤ C * x ∧ K.deficiency B ≤ (y + (1 + d) * (C * x)) / d := by
  have e := (h.extra K).trans (mul_le_mul_of_nonneg_left a h.pos.le)
  exact ⟨e,(le_div_iff₀' h.margin).mpr ((h.lost K).trans
    (add_le_add b (mul_le_mul_of_nonneg_left e (add_pos zero_lt_one h.margin).le)))⟩

theorem Pair.exact (K : Channel Θ Z ℝ) :
    B.decisions = K.decisions ↔ K.bayesValue π u ≤ B.bayesValue π u ∧
      B.bayesValue π v ≤ K.bayesValue π v := by
  rw [decisions_eq]
  constructor
  · rintro ⟨l,r⟩
    exact ⟨l.optimum_le (weighted π u),r.optimum_le (weighted π v)⟩
  rintro ⟨a,b⟩
  have e := h.bound K (sub_nonpos.mpr a) (sub_nonpos.mpr b)
  simp only [mul_zero,zero_add,zero_div] at e
  exact ⟨deficiency_zero.mp (e.1.antisymm deficiency_nonneg),
    deficiency_zero.mp (e.2.antisymm deficiency_nonneg)⟩

variable {I : ℕ → Type} [∀ i, Fintype (I i)] [∀ i, Nonempty (I i)]
    (F : ∀ i, Channel Θ (I i) ℝ)

theorem Pair.limit :
    LimitExperiment F B ↔
      Tendsto (fun i => (F i).bayesValue π u) atTop (𝓝 (B.bayesValue π u)) ∧
      Tendsto (fun i => (F i).bayesValue π v) atTop (𝓝 (B.bayesValue π v)) := by
  refine ⟨fun k => ⟨k.bayes π h.bounded,k.bayes π h.bounded'⟩,?_⟩
  rintro ⟨a,b⟩
  have r := (a.sub_const (B.bayesValue π u)).const_mul C
  have l := ((b.const_sub (B.bayesValue π v)).add (r.const_mul (1 + d))).div_const d
  simp only [sub_self,mul_zero,add_zero,zero_div] at l r
  have e (i) := h.bound (F i) le_rfl le_rfl
  exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds l
    (fun _ => deficiency_nonneg) (fun i => (e i).2),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds r
    (fun _ => deficiency_nonneg) (fun i => (e i).1)⟩

end Rati.Learning.Channel.DecisionTest
