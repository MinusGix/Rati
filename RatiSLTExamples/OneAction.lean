/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TestableOrders
import RatiSLTExamples.TwoActions

/-! # One observation per person

The panel is as large as in the two-action example. Every odd
moment can still be learned exactly on each countable list. Across
all populations, only decisions determined by the mean survive.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {D : Type*} [MetricSpace D] {F : Population → D} {P Q : ℕ → Prop}
open Experiments
variable {S : Schedule}

def oneAction : Schedule := { twoActions with m := fun _ => 1 }

theorem oneAction_vanish : Vanishing oneAction :=
  ⟨twoActions_vanish.positive, twoActions_vanish.limit⟩

theorem oneAction_enough (k : ℕ) : Enough oneAction k := by
  obtain ⟨hN, hb⟩ := (enough_iff _ _).mp (twoActions_enough k)
  refine (enough_iff _ _).mpr ⟨hN, ?_⟩
  apply (hb.atTop_div_const (by positivity : (0 : ℝ) < 2^k)).congr
  intro i
  change (twoActions.N i : ℝ) * info 2 (twoActions.d i) ^ k / 2 ^ k =
    (twoActions.N i : ℝ) * info 1 (twoActions.d i) ^ k
  simp only [info, Nat.cast_ofNat, Nat.cast_one, one_mul, mul_pow]
  field_simp

theorem oneAction_testable (j : ℕ) : Testable oneAction j ↔ Odd j := by
  rw [Testable, and_iff_right (oneAction_enough j)]
  refine or_iff_left ?_
  intro h
  obtain ⟨_, hi⟩ := h.exists
  exact (by decide : ¬ 2 ≤ 1) hi

/-- Exactly the continuous functions of all odd moments can be
learned on every countable list. -/
theorem oneAction_lists (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R, Exact (fun i n => oneAction.experiments i (e n)) (F ∘ e) R) ↔
      FromMoments Odd F := by
  rw [exact_iff_testable oneAction_vanish hf, funext fun j => propext (oneAction_testable j)]

theorem oneAction_moment (hk : 0 < k) :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i n => oneAction.experiments i (e n)) (moment k ∘ e) R) ↔ Odd k := by
  rw [moment_testable_iff oneAction_vanish hk, oneAction_testable]

theorem oneAction_decisions (hf : Continuous F) :
    (∃ R, Consistent oneAction.experiments F R) ↔
      ∀ μ ν, moment 1 μ = moment 1 ν → F μ = F ν := by
  rw [consistent_iff_available oneAction_vanish hf]
  refine ⟨fun h μ ν he => h μ ν fun j hj ht => ?_, fun h μ ν he => ?_⟩
  · obtain ⟨i, hi⟩ := ht.1.exists
    change j ≤ 1 at hi
    rwa [show j = 1 by omega]
  exact h μ ν (he 1 one_pos ⟨Eventually.of_forall fun _ => le_rfl, oneAction_enough 1⟩)

theorem oneAction_third :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i n => oneAction.experiments i (e n)) (moment 3 ∘ e) R) ∧
      ¬ ∃ R, Consistent oneAction.experiments (moment 3) R := by
  refine ⟨(oneAction_moment (by decide)).mpr (by decide), ?_⟩
  obtain ⟨μ, ν, ha, hn⟩ := moment_pair (by decide : 0 < 3)
  exact fun h => hn ((oneAction_decisions (continuous_moment 3)).mp h μ ν (ha 1 (by decide)))

end Rati.SLT.DiscountProbe.FreshPanel
