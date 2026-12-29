/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.StableSurvival

/-!
# Memory for every almost surely solvable task

The minimum alphabet is unchanged if the record must eventually be
constant and each task has to use a fixed decoding table. The encoding
rule can inspect the whole history each time it is invoked.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open Channel JointOverlap
open scoped Topology

variable {Θ M A : Type} [Fintype Θ] [Fintype M] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {ok : Θ → A → Prop} {d : ∀ n, Row n → A}

theorem achieves.error (p : ∀ i, 0 < π i) (h : achieves π F x ok d) (i : Θ) :
    Tendsto (fun n => (recordChannel F x n i).chance
      (fun y => ¬ ok i (d n y))) atTop (𝓝 0) := by
  classical
  let g n (a : Row n) := if ¬ ok i (d n a) then (1 : ℝ) else 0
  have v : Tendsto (fun n => ∫ s, g n (history coord n s) ∂(F i).actionLaw (x i))
      atTop (𝓝 (∫ _ : Stream, (0 : ℝ) ∂(F i).actionLaw (x i))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1) ?_ (integrable_const _)
      (fun n => ae_of_all _ fun s => ?_) ?_
    · intro n
      exact ((measurable_of_finite (g n)).comp
        (continuous_history n).measurable).aestronglyMeasurable
    · unfold g; split <;> simp
    filter_upwards [h i (p i)] with s hs
    exact tendsto_const_nhds.congr' (hs.mono fun n hn => by simp [g, hn])
  simp only [integral_zero, ← law_expect_integral] at v
  apply v.congr
  intro n
  apply congrArg ((F i).law (x i) n).expect
  funext y
  by_cases k : ok i (d n y) <;> simp [g, k]

/-- Encoders and decoders may change with time. -/
def savesActions (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (c : ∀ n, Row n → M) :=
  ∀ {A : Type} (ok : Θ → A → Prop), feasible π F x ok →
    ∃ r : ℕ → M → A, achieves π F x ok (fun n y => r n (c n y))

/-- One report settles permanently. Future decoders need no clock. -/
def savesStably (π : ProbDist Θ ℝ) (F : Θ → ProbePlan) (x : Θ → ℝ)
    (c : ∀ n, Row n → M) :=
  (∀ i, ∀ᵐ s ∂(F i).actionLaw (x i), ∃ m, ∀ᶠ n in atTop, c n (history coord n s) = m) ∧
    ∀ {A : Type} (ok : Θ → A → Prop), feasible π F x ok →
      ∃ r : M → A, achieves π F x ok (fun n y => r (c n y))

variable {c : ∀ n, Row n → M}

omit [Fintype M] in
theorem savesStably.saves (h : savesStably π F x c) : savesActions π F x c := by
  intro A ok k
  obtain ⟨r, a⟩ := h.2 ok k
  exact ⟨fun _ => r, a⟩

theorem savesActions.retains [DecidableEq M] (p : ∀ i, 0 < π i) (h : savesActions π F x c) :
    Retains (recordChannel F x) (fun n => Channel.ofDet (c n)) := by
  intro A ok e
  obtain ⟨r, a⟩ := h ok ((works_iff_feasible p).mp e)
  refine ⟨r, fun i => ?_⟩
  simpa only [ProbDist.chance, comp, ofDet, ProbDist.expect_bind, ProbDist.expect_dirac] using
    a.error p i

/-- The record is chosen once for all tasks, including those with
infinitely many answers. -/
theorem stable_size (F : Θ → ProbePlan) (x : Θ → ℝ) (p : ∀ i, 0 < π i) :
    ((∃ c : ∀ n, Row n → M, savesStably π F x c) ↔
      Nat.card (JointOverlap.Group (recordChannel F x)) ≤ Fintype.card M) ∧
    ((∃ c : ∀ n, Row n → M, savesActions π F x c) ↔
      Nat.card (JointOverlap.Group (recordChannel F x)) ≤ Fintype.card M) := by
  classical
  have _ : Nonempty Θ := ⟨π.exists_pos.choose⟩
  let G := JointOverlap.Group (recordChannel F x)
  have lower {c : ∀ n, Row n → M} (h : savesActions π F x c) :
      Nat.card G ≤ Fintype.card M :=
    card_lower (record_refining F x) (h.retains p)
  have upper (k : Nat.card G ≤ Fintype.card M) : ∃ c : ∀ n, Row n → M, savesStably π F x c := by
    let _ := Fintype.ofFinite G
    rw [Nat.card_eq_fintype_card] at k
    obtain ⟨b⟩ := Function.Embedding.nonempty_of_card_le k
    obtain ⟨d, h⟩ := stable_group F x p
    have _ : Nonempty G := ⟨d 0 (fun _ => false)⟩
    let u : M → G := Function.invFun b
    have inv (T : G) : u (b T) = T := Function.leftInverse_invFun b.injective _
    refine ⟨fun n y => b (d n y), fun i => ?_, ?_⟩
    · filter_upwards [h i] with s hs
      obtain ⟨T, _, v⟩ := hs
      exact ⟨b T, v.mono fun _ e => congrArg b e⟩
    intro A ok a
    have a' := maximal_iff.mp ((works_iff_feasible p).mpr a)
    unfold Agrees at a'
    choose r e using a'
    refine ⟨fun m => r (u m), fun i hi => ?_⟩
    filter_upwards [h i] with s hs
    obtain ⟨T, l, v⟩ := hs
    filter_upwards [v] with n hn
    rw [hn, inv]
    exact e T i (l i ⟨hi, self_overlap _ _ _⟩)
  refine ⟨⟨fun ⟨_, h⟩ => lower h.saves, upper⟩, fun ⟨_, h⟩ => lower h, fun k => ?_⟩
  obtain ⟨c, h⟩ := upper k
  exact ⟨c, h.saves⟩

end Rati.SLT.DiscountProbe.ProbePlan
