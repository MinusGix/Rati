/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableChallenges
import RatiSLT.PricedChoice

/-! # A fixed prior attaining the endpoint bound infinitely often

An atom at the endpoint is paired with progressively harder
alternatives. Their probabilities are summable. Each need only
matter at a single horizon, where prices can offset tiny prior mass.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [TopologicalSpace W]
namespace PricedChoice

variable (D : PricedChoice W) [MeasurableSpace W]
    {A : ℕ → Type*} [∀ n, Fintype (A n)] {P : ∀ n, LawFamily W (A n)}
    {C : ℕ → ℝ} {s : ℝ}

def UnboundedNearby (P : ∀ n, LawFamily W (A n)) (C : ℕ → ℝ) : Prop :=
  ∀ M > (0 : ℝ), ∀ δ > (0 : ℝ), ∀ j, ∃ n ≥ j, ∃ w,
    M ≤ C n * D.costly w ∧ tvDist ((P n).law D.endpoint) ((P n).law w) ≤ δ

variable [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]

theorem counterprior (hc : Tendsto C atTop atTop) (h : D.UnboundedNearby P C)
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun j => (P (u j)).optimalRisk (ρ : Measure W) (D.regret (C (u j))))
          atTop (𝓝 (s * D.safe D.endpoint)) := by
  obtain ⟨B, hB, hb⟩ := (BoundedReport.of_continuous D.safe_continuous).bound
  let r := s * D.safe D.endpoint
  have hr := mul_pos hs.1 D.safe_pos
  have hq := challengeWeight_pos hs.2
  let δ := fun j : ℕ => 1 / ((j : ℝ) + 1)
  have hd : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have h₁ (j : ℕ) : 0 < r / challengeWeight s j + B :=
    add_pos_of_pos_of_nonneg (div_pos hr (hq j)) hB
  choose u hu y hy ht using fun j => h _ (h₁ j) (δ j) (by unfold δ; positivity) j
  have ha : Tendsto u atTop atTop := tendsto_atTop_mono hu tendsto_id
  have hn (j) : y j ≠ D.endpoint := by
    intro e
    have he := (h₁ j).trans_le (hy j)
    simp [e] at he
  obtain ⟨ρ, he, hp⟩ := countable_challenges hs hn
  refine ⟨ρ, he, u, ha, ?_⟩
  have hv := (D.safe_integral (ρ : Measure W) hc).comp ha
  rw [he] at hv
  have hl : Tendsto (fun j => r * (1 - δ j)) atTop (𝓝 r) := by
    simpa only [sub_zero, mul_one] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hd).const_mul r
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hv (fun j => ?_)
    (fun j => D.risk_le_safe _ (P (u j)) _)
  apply (mul_le_mul_of_nonneg_left (sub_le_sub_left (ht j) _) hr.le).trans
  apply risk_of_two_atoms _ (D.bounded _) hs.1.le (hq j).le (hp j)
  intro b
  cases b
  · rw [D.endpoint_safe]
    exact le_add_of_nonneg_right
      (mul_nonneg (hq j).le ((D.bounded _).nonneg _ _))
  rw [D.endpoint_costly, mul_zero, zero_add, D.costly_regret, mul_comm (challengeWeight _ _),
    ← div_le_iff₀ (hq j)]
  exact le_max_of_le_right (by linarith only [hy j, (le_abs_self _).trans (hb (y j))])

end PricedChoice

end Rati.SLT.LawFamily
