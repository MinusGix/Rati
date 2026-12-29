/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RefiningExperiments

/-! # Finite limit experiments

Two-way simulation with vanishing error gives convergence against
every competing finite experiment. In a refining sequence the limit
dominates every finite observation exactly. It is a least such upper
bound in the Blackwell order.
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Filter
open scoped Topology

variable {Θ Y Z : Type*} [Fintype Θ] [Nonempty Θ] [Fintype Y] [Nonempty Y]
  [Fintype Z] [Nonempty Z] {I J : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Fintype (J n)]
  [∀ n, Nonempty (I n)] [∀ n, Nonempty (J n)]

/-- Convergence in Le Cam distance to a finite experiment. -/
structure LimitExperiment (K : ∀ n, Channel Θ (I n) ℝ) (A : Channel Θ Y ℝ) : Prop where
  to_limit : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0)
  from_limit : Tendsto (fun n => A.deficiency (K n)) atTop (𝓝 0)

variable {K : ∀ n, Channel Θ (I n) ℝ} {L : ∀ n, Channel Θ (J n) ℝ}
  {A : Channel Θ Y ℝ} {B : Channel Θ Z ℝ}

theorem LimitExperiment.constant (A : Channel Θ Y ℝ) :
    LimitExperiment (I := fun _ => Y) (fun _ => A) A := by
  have he := deficiency_zero.mpr (BlackwellDominates.refl A)
  constructor <;> simpa only [he] using
    (tendsto_const_nhds (x := A.deficiency A) (f := atTop (α := ℕ)))

theorem LimitExperiment.compare (ha : LimitExperiment K A) (hb : LimitExperiment L B) :
    Tendsto (fun n => (K n).deficiency (L n)) atTop (𝓝 (A.deficiency B)) := by
  have hl := ((ha.from_limit.add hb.to_limit).const_sub (A.deficiency B))
  have hu := ((ha.to_limit.add hb.from_limit).const_add (A.deficiency B))
  rw [zero_add, sub_zero] at hl
  rw [zero_add, add_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun n => ?_) (fun n => ?_)
  · dsimp
    linarith only [deficiency_triangle A (K n) B, deficiency_triangle (K n) (L n) B]
  dsimp
  linarith only [deficiency_triangle (K n) A (L n), deficiency_triangle A B (L n)]

theorem LimitExperiment.dominates (ha : LimitExperiment K A) (h : Refining K) (m : ℕ) :
    A.BlackwellDominates (K m) := by
  apply deficiency_zero.mp
  apply le_antisymm _ deficiency_nonneg
  refine ge_of_tendsto ha.from_limit ?_
  filter_upwards [eventually_ge_atTop m] with n hn
  exact deficiency_mono (BlackwellDominates.refl A) (h hn)

omit [Nonempty Z] in
theorem LimitExperiment.dominates_iff (ha : LimitExperiment K A) (h : Refining K)
    (B : Channel Θ Z ℝ) :
    B.BlackwellDominates A ↔ ∀ n, B.BlackwellDominates (K n) := by
  refine ⟨fun hb n => hb.trans (ha.dominates h n), fun hb => deficiency_zero.mp ?_⟩
  apply le_antisymm _ deficiency_nonneg
  exact ge_of_tendsto ha.to_limit (Eventually.of_forall fun n =>
    deficiency_mono (hb n) (BlackwellDominates.refl A))

theorem LimitExperiment.unique (ha : LimitExperiment K A) (hb : LimitExperiment K B) :
    A.BlackwellDominates B ∧ B.BlackwellDominates A := by
  have he : Tendsto (fun n => (K n).deficiency (K n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun _ => (deficiency_zero.mpr (BlackwellDominates.refl _)).symm
  exact ⟨deficiency_zero.mp (tendsto_nhds_unique (ha.compare hb) he),
    deficiency_zero.mp (tendsto_nhds_unique (hb.compare ha) he)⟩

namespace TwoState

theorem RiskLimit.limit_iff {F : ∀ n, Channel Bool (I n) ℝ} {f : ℝ → ℝ}
    (hf : RiskLimit F atTop f) (C : Channel Bool Y ℝ) :
    LimitExperiment F C ↔ EqOn f (risk C 1) (Icc 0 1) := by
  rw [← hf.equivalent_iff (constant_risk_limit C atTop)]
  exact ⟨fun h => ⟨h.to_limit, h.from_limit⟩, fun h => ⟨h.1, h.2⟩⟩

end TwoState
end Rati.Learning.Channel
