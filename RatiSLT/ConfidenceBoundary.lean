/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidentUniversal

/-! # At prescribed confidence the two price thresholds coincide

Above the power boundary, one fixed prior makes regret diverge
along the same subsequence for every rule satisfying the endpoint
constraint. At or below it, one deterministic rule suffices.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)

variable (h : ConfidenceScale P D.endpoint K U R)
    (hf : D.PowerFloor K r) (hc : Tendsto C atTop atTop)
include h hf hc

theorem confidence_counterprior
    (hu : ¬ IsBoundedUnder (· ≤ ·) atTop (fun n => C n / R n ^ r))
    (hs : s ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure W, (ρ : Measure W).real {D.endpoint} = s ∧
      ∃ u : ℕ → ℕ, StrictMono u ∧ ∀ d : ∀ n, Y n → ProbDist Bool ℝ,
        Confident P D.endpoint U d →
          Tendsto (fun j => D.ruleRisk (P (u j)) (ρ : Measure W) (d (u j)) (C (u j)))
            atTop atTop := by
  obtain ⟨b, hb, hh⟩ := D.floor_at_scale h.precision hc hf
  obtain ⟨c, h₀, h₁⟩ := h.necessary
  let a := c⁻¹
  have ha := inv_pos.mpr h₀
  have hz : 0 < b * a ^ r := mul_pos hb (rpow_pos_of_pos ha _)
  refine D.expense_obstruction_for hc
    (fun n q => 1 - (P n).uptake q D.endpoint ≤ exp (-U n)) ?_ hs
  intro M hM j
  by_contra! hn
  refine hu ⟨2 * M / (b * a ^ r), ?_⟩
  change ∀ᶠ n in atTop, C n / R n ^ r ≤ 2 * M / (b * a ^ r)
  filter_upwards [hh _ ha, h₁, eventually_ge_atTop j] with n h₂ h₃ h₄
  obtain ⟨w, hw, hw'⟩ := h₂
  rw [le_div_iff₀ hz]
  refine hw'.trans (le_of_not_gt fun ht => ?_)
  have hx : 0 < C n * D.costly w := lt_trans (by positivity) ht
  have hw₀ : w ≠ D.endpoint := fun e => by simp [e] at hx
  obtain ⟨q, hq, he⟩ := hn n h₄ w hw₀
  have hk : K w ≤ (c * R n)⁻¹ := by rw [mul_inv, ← div_eq_mul_inv]; exact hw
  have hh' := mul_le_mul_of_nonneg_left (h₃ q hq w hk) hx.le
  rw [expense, ← mul_assoc] at he
  linarith only [hh', ht, he]

theorem confident_individual_iff (hr : 0 < r) (hL : 0 < L)
    (hD : ∀ w, D.costly w ≤ L * K w ^ r) :
    (∀ ρ : ProbabilityMeasure W, ∃ d : ∀ n, Y n → ProbDist Bool ℝ,
      Confident P D.endpoint U d ∧
        Tendsto (fun n => D.ruleRisk (P n) (ρ : Measure W) (d n) (C n)) atTop (𝓝 0)) ↔
      IsBoundedUnder (· ≤ ·) atTop (fun n => C n / R n ^ r) := by
  constructor
  · intro hh
    by_contra hu
    obtain ⟨ρ, _, u, hm, ht⟩ := D.confidence_counterprior h hf hc hu
      (show (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
    obtain ⟨d, hd, hd'⟩ := hh ρ
    exact not_tendsto_nhds_of_tendsto_atTop (ht d hd) 0 (hd'.comp hm.tendsto_atTop)
  intro hb ρ
  obtain ⟨f, he, hh⟩ := D.universal_confident_rule h
  exact ⟨_, he, hh C r L hr hL hD hc hb ρ⟩

theorem confident_common_iff (hr : 0 < r) (hL : 0 < L)
    (hD : ∀ w, D.costly w ≤ L * K w ^ r) :
    (∃ f : ∀ n, Y n → Bool, Confident P D.endpoint U (fun n y => ProbDist.dirac (f n y)) ∧
      D.UniversalRule P (fun n y => ProbDist.dirac (f n y)) C) ↔
      IsBoundedUnder (· ≤ ·) atTop (fun n => C n / R n ^ r) := by
  constructor
  · rintro ⟨_, he, hh⟩
    exact (D.confident_individual_iff h hf hc hr hL hD).mp fun ρ => ⟨_, he, hh ρ⟩
  intro hb
  obtain ⟨f, he, hh⟩ := D.universal_confident_rule h
  exact ⟨f, he, hh C r L hr hL hD hc hb⟩

end PricedChoice

end Rati.SLT.LawFamily
