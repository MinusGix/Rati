/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MatchedPrice

/-! # One pair versus two singles at the same action budget

Match both the number of actions and their mismatches in every
period. Only the allocation of these actions across people differs.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
open Asymptotics Rati.Math
variable {β : ℝ}

/-- Two independent people provide one sign each. -/
def twoSingles (α : ℝ) : Schedule :=
  oneSign (fun _ => 2) (fun i => decay α (i + 1))

/-- A single person provides the same number of signs as a pair. -/
abbrev onePair (α : ℝ) := successivePowers 2 α

theorem equal_actions (α : ℝ) (i : ℕ) :
    (twoSingles α).N i * (twoSingles α).m i = (onePair α).N i * (onePair α).m i ∧
      (twoSingles α).d i = (onePair α).d i := ⟨rfl, rfl⟩

theorem equal_action_budget (α : ℝ) :
    (twoSingles α).actionBudget = (onePair α).actionBudget := by
  unfold Schedule.actionBudget
  rw [show (fun i => (twoSingles α).N i * (twoSingles α).m i) =
    (fun i => (onePair α).N i * (onePair α).m i) from funext fun i => (equal_actions α i).1]
  rfl

theorem twoSingles_panels (ha : 0 < α) : PowerPanels (twoSingles α) α 0 := by
  refine ⟨ha, le_rfl, fun i => ?_, ⟨1, fun _ => le_rfl⟩, monotone_const, 2, by norm_num, ?_⟩
  · change |decay α (i + 1)| = _
    exact abs_of_pos (decay_mem ha _).1
  intro i
  norm_num [twoSingles, oneSign]

theorem equal_actions_gain (ha : 0 < α) (hc : ∀ᶠ n in atTop, C n ∈ Icc (1 / 2 : ℝ) 2) :
    Tendsto (fun n => risk (onePair α) n (C n) / risk (twoSingles α) n (C n))
      atTop (𝓝 0) ↔ α ≤ 1 / 4 ∧
        Tendsto (fun n => |C n - 1| * (n : ℝ) ^ (1 / 2 - α)) atTop atTop := by
  rw [second_sign_iff (twoSingles_panels ha) (successive_power_panels 2 ha)
    (fun _ => rfl) (fun _ => le_rfl) hc, add_zero]
  by_cases h : α ≤ 1 / 4
  · have he : 0 < 1 - 2 * α := by linarith
    simp only [and_iff_right h, and_iff_right (by linarith : 4 * α ≤ 1),
      precisionRate_growing he, show (1 - 2 * α) / 2 = 1 / 2 - α by ring,
      Real.rpow_neg (Nat.cast_nonneg _), div_inv_eq_mul]
  simp only [h, false_and, not_le.mpr (by linarith : 1 < 4 * α)]

theorem unequal_price_gain (ha : 0 < α) (hc : c ∈ Icc (1 / 2 : ℝ) 2) (hne : c ≠ 1) :
    Tendsto (fun n => risk (onePair α) n c / risk (twoSingles α) n c) atTop (𝓝 0) ↔
      α ≤ 1 / 4 := by
  rw [fixed_second_sign_iff (twoSingles_panels ha) (successive_power_panels 2 ha)
    (fun _ => rfl) (fun _ => le_rfl) hc hne]
  constructor <;> intro h <;> linarith

theorem equal_price_comparison (ha : 0 < α) :
    (fun n => risk (onePair α) n 1) =Θ[atTop] fun n => risk (twoSingles α) n 1 := by
  have hc : ∀ᶠ _ : ℕ in atTop, (1 : ℝ) ∈ Icc (1 / 2 : ℝ) 2 :=
    .of_forall fun _ => by constructor <;> norm_num
  have ht := power_prediction (C := fun _ => 1) (successive_power_panels 2 ha)
    (fun _ => le_rfl) hc
  have hs := power_one (C := fun _ => 1) (twoSingles_panels ha) (fun _ => rfl) hc
  simp only [sub_self, abs_zero, zero_mul, add_zero, zero_add] at ht hs
  exact ht.trans hs.symm

/-- Pairing can absorb a vanishing price imbalance without loss
of rate while splitting the same number of signs incurs regret
larger by a diverging factor, precisely up to the boundary. -/
theorem equal_actions_separation (ha : 0 < α) :
    (∃ C : ℕ → ℝ, Tendsto C atTop (𝓝 1) ∧
      ((fun n => risk (onePair α) n (C n)) =Θ[atTop] fun n => risk (onePair α) n 1) ∧
      Tendsto (fun n => risk (onePair α) n (C n) / risk (twoSingles α) n (C n))
        atTop (𝓝 0)) ↔ α ≤ 1 / 4 := by
  constructor
  · rintro ⟨C, hc, _, ht⟩
    exact ((equal_actions_gain ha (cost_near hc)).mp ht).1
  intro h
  have hh : 4 * α ≤ 1 + 0 := by linarith
  have hp := successive_power_panels 2 ha
  refine ⟨matchedPrice α 0, matchedPrice_limit hp (fun _ => le_rfl) hh,
    matchedPrice_rate hp (fun _ => le_rfl) hh, ?_⟩
  exact (matchedPrice_gain (twoSingles_panels ha) hp (fun _ => rfl)
    (fun _ => le_rfl) hh).tendsto_zero_iff.mpr ((precisionRate_vanishes _).mpr
      (sub_nonneg.mpr hh))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
