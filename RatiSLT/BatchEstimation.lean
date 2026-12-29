/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchRate
import Rati.Learning.Experiments

/-! # Estimation across a sequence of fresh panels

Each stage has its own data. A rule sees that stage's panel without
the data from earlier experiments.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Experiments

structure Schedule where
  m : ℕ → ℕ
  N : ℕ → ℕ
  d : ℕ → ℝ

abbrev Schedule.Data (S : Schedule) (i : ℕ) := Fin (S.N i) → Row (S.m i)

def Schedule.experiments (S : Schedule) : Sequence Population S.Data :=
  fun i μ => ((records (S.m i) (S.d i)).population μ).iid (S.N i)

structure Vanishing (S : Schedule) : Prop where
  positive : ∀ᶠ i in atTop, 0 < S.d i
  limit : Tendsto S.d atTop (𝓝 0)

def Enough (S : Schedule) (k : ℕ) : Prop :=
  Tendsto (fun i => effective k (S.m i) (S.N i) (S.d i)) atTop atTop

variable {S : Schedule} {k : ℕ}

theorem Enough.people (he : Enough S k) : Tendsto S.N atTop atTop := by
  refine tendsto_atTop.mpr fun n => ?_
  filter_upwards [he.eventually (eventually_ge_atTop (n : ℝ))] with i hi
  exact_mod_cast hi.trans (effective_le k (S.m i) (S.N i) (S.d i))

theorem Enough.lower (he : Enough S k) {l : ℕ} (hl : l ≤ k) : Enough S l := by
  refine tendsto_atTop_mono (fun i => ?_) he
  have hn : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (le_min zero_le_one hn) (min_le_left _ _) hl) (by positivity)

/-- A single choice of tables works simultaneously for all populations. -/
theorem moment_estimator (hs : Vanishing S) (hk : 0 < k)
    (hm : ∀ᶠ i in atTop, k ≤ S.m i) (he : Enough S k) :
    ∃ t : (i : ℕ) → Row (S.m i) → ℝ, Uniform S.experiments (moment k)
      (fun i => ProbDist.sampleAverage (t i)) := by
  let b (i : ℕ) := (1 + 2 * k : ℝ) ^ k / effective k (S.m i) (S.N i) (S.d i) +
    (k * S.d i ^ 2) ^ 2
  have ht : Tendsto b atTop (𝓝 0) := by
    have h₁ := (tendsto_const_nhds (x := (1 + 2 * k : ℝ) ^ k)).div_atTop he
    have h₂ := ((hs.limit.pow 2).const_mul (k : ℝ)).pow 2
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero] using h₁.add h₂
  have hh (i : ℕ) : ∃ t : Row (S.m i) → ℝ, k ≤ S.m i → 0 < S.d i → 0 < S.N i →
      ∀ μ, risk (S.m i) (S.N i) (S.d i) μ t (moment k μ) ≤ b i := by
    by_cases h : k ≤ S.m i ∧ 0 < S.d i ∧ 0 < S.N i
    · obtain ⟨t, h⟩ := moment_score hk h.1 h.2.1 h.2.2
      exact ⟨t, fun _ _ _ => h⟩
    exact ⟨0, fun h₁ h₂ h₃ => (h ⟨h₁, h₂, h₃⟩).elim⟩
  choose t ht' using hh
  refine ⟨t, fun ε hε δ hδ => ?_⟩
  filter_upwards [hm, hs.positive, he.people.eventually (eventually_gt_atTop 0),
    ht.eventually (gt_mem_nhds (mul_pos hδ (sq_pos_of_pos hε)))] with i h₁ h₂ h₃ h₄ μ
  have hh := (S.experiments i μ).chance_sq
    (fun w => ProbDist.sampleAverage (t i) w - moment k μ) hε
  unfold error
  simp only [Real.dist_eq]
  exact le_of_mul_le_mul_right ((hh.trans (ht' i h₁ h₂ h₃ μ)).trans h₄.le) (sq_pos_of_pos hε)

theorem estimable_moment (hs : Vanishing S) (hk : 0 < k)
    (hm : ∀ᶠ i in atTop, k ≤ S.m i) (he : Enough S k) :
    Estimable S.experiments (moment k) := by
  obtain ⟨_, ht⟩ := moment_estimator hs hk hm he
  exact ⟨_, ht⟩

end Rati.SLT.DiscountProbe.FreshPanel
