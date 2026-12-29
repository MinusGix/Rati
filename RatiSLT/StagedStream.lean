/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.StageDeadline
import RatiSLT.MovingSignal
import RatiSLT.Dyadic
import Rati.Learning.OverlappingBlocks

/-! # A deterministic signal schedule for recurrent prefix events

Stage j uses a prescribed signal U j. The stage lengths can be
chosen before sampling so that almost surely all but finitely many
stages reach their targets. The observer keeps the entire record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
open Occupation
variable {E : ℕ → Events} {U : ℕ → ℝ} {B : ℕ → ℕ}

theorem stage_index (hB : StrictMono B) (h₀ : B 0 = 0) :
    ∃ φ : ℕ → ℕ, Monotone φ ∧ Tendsto φ atTop atTop ∧
      ∀ j, ∀ i ∈ Ico (B j) (B (j + 1)), φ i = j := by
  let A : Blocks := ⟨B, B, fun _ => le_rfl, hB⟩
  have hh (i : ℕ) : B (A.stage i) ≤ i ∧ i < B (A.stage i + 1) :=
    Blocks.stage_bounds (A := A) (show B 0 ≤ i by simp [h₀])
  refine ⟨A.stage, fun i j hij => ?_, A.stage_top, fun j i hi => ?_⟩
  · exact Nat.le_of_lt_succ (hB.lt_iff_lt.mp (((hh i).1.trans hij).trans_lt (hh j).2))
  exact le_antisymm (Nat.le_of_lt_succ (hB.lt_iff_lt.mp ((hh i).1.trans_lt hi.2)))
    (Nat.le_of_lt_succ (hB.lt_iff_lt.mp (hi.1.trans_lt (hh i).2)))

def StageRecurrence (H : ProbePlan) (U : ℕ → ℝ) (E : ℕ → Events) :=
  ∀ j, ∀ᵐ s ∂H.actionLaw (U j), ∃ᶠ n in atTop, E j n (history coord n s)

theorem StageRecurrence.deadlines (he : H.StageRecurrence U E) (delay : ℕ → ℕ) :
    ∃ B : ℕ → ℕ, StrictMono B ∧ B 0 = 0 ∧ (∀ j, delay j ≤ B (j + 1)) ∧
      ∀ j J v, H.Matches (U j) J v (B j) (B (j + 1)) →
        (J.law v (B (j + 1))).chance
          (fun a => ¬ occurred (E j) (B j) (B (j + 1)) a) ≤ (1 / 2 : ℝ) ^ j := by
  have hh (j k : ℕ) := ((eventually_gt_atTop k).and ((eventually_ge_atTop (delay j)).and
    (stage_deadline (he j) k (δ := (1 / 2 : ℝ) ^ j) (by positivity)))).exists
  choose b hb ht hp using hh
  let B : ℕ → ℕ := Nat.rec 0 b
  exact ⟨B, strictMono_nat_of_lt_succ fun j => hb j (B j), rfl,
    fun j => ht j (B j), fun j => hp j (B j)⟩

/-- One schedule works for every realization of the prescribed sampling law. -/
theorem StageRecurrence.stages (he : H.StageRecurrence U E) (delay : ℕ → ℕ) :
    ∃ B φ : ℕ → ℕ, StrictMono B ∧ B 0 = 0 ∧ (∀ j, delay j ≤ B (j + 1)) ∧
      Monotone φ ∧ Tendsto φ atTop atTop ∧
      (∀ j, ∀ i ∈ Ico (B j) (B (j + 1)), φ i = j) ∧
      ∀ J : ProbePlan, ∀ v, (∀ i a, J.pick i a * v = H.pick i a * U (φ i)) →
      ∀ᵐ s ∂J.actionLaw v, ∀ᶠ j in atTop,
        ∃ n ∈ Icc (B j) (B (j + 1)), E j n (history coord n s) := by
  obtain ⟨B, hB, h₀, hD, hb⟩ := he.deadlines delay
  obtain ⟨φ, hm, ht, hφ⟩ := stage_index hB h₀
  refine ⟨B, φ, hB, h₀, hD, hm, ht, hφ, fun J v hv => ?_⟩
  let S := fun j => {s | ¬ occurred (E j) (B j) (B (j + 1)) (history coord (B (j + 1)) s)}
  have hs : Summable (fun j => (J.actionLaw v).real (S j)) := by
    refine Summable.of_nonneg_of_le (fun _ => measureReal_nonneg) ?_
      (summable_geometric_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num) (by norm_num))
    intro j
    unfold S
    rw [(follows_actionLaw J v).chance (fun a => ¬ occurred (E j) (B j) (B (j + 1)) a)]
    exact hb j J v fun i hi a => by rw [hv, hφ j i hi]
  filter_upwards [Dyadic.eventually_not hs] with s hh
  filter_upwards [hh] with j hj
  exact (occurred_history _ _ _ _ _).mp (not_not.mp hj)

theorem StageRecurrence.schedule (he : H.StageRecurrence U E) :
    ∃ φ : ℕ → ℕ, Monotone φ ∧ Tendsto φ atTop atTop ∧
      ∀ᵐ s ∂(H.varying (fixed (U ∘ φ))).actionLaw 1,
        ∀ᶠ j in atTop, ∃ n ≥ j, E j n (history coord n s) := by
  obtain ⟨B, φ, hB, _, _, hm, ht, _, hs⟩ := he.stages (fun _ => 0)
  refine ⟨φ, hm, ht, ?_⟩
  filter_upwards [hs (H.varying (fixed (U ∘ φ))) 1 (fun _ _ => mul_one _)] with s hh
  filter_upwards [hh] with j hj
  obtain ⟨n, hn, he⟩ := hj
  exact ⟨n, (hB.id_le j).trans hn.1, he⟩

end Rati.SLT.DiscountProbe.ProbePlan
