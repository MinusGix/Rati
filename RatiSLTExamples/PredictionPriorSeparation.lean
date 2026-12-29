/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FixedPriorPower

/-! # Every fixed prior can learn while worst risk loses all value

At the same horizons the uniform benchmark approaches its no-data
value, and under each fixed prior the regret of the optimal posterior
action goes to zero. Both risks use the same normalization.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
open Asymptotics SignPrediction
variable {α β : ℝ} {C : ℕ → ℝ}
variable {δ γ p : ℝ} {F : ℕ → ℝ}
open ModelEffect Rati.Math
variable {a b : ℝ}

theorem fixed_worst_separation (hi : BoundedInfo S) (hm : ∀ i, 2 ≤ S.m i)
    (h₁ : OrderPrecision S 1) (h₂ : OrderPrecision S 2)
    (hs : ∃ i, 0 < S.m i ∧ 0 < S.N i ∧ S.d i ≠ 0) (hc : ∀ᶠ n in atTop, 0 < C n) :
    (EveryPrior S C ∧ Tendsto (fun n => relative S n (C n)) atTop (𝓝 1)) ↔
      IsBoundedUnder (· ≤ ·) atTop (fun n => priceRatio (C n) * S.orderScale 1 n) ∧
      Tendsto (fun n => priceRatio (C n) * S.orderScale 2 n) atTop atTop := by
  have he := full_value_loss hi hm h₁ h₂ hs hc
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨(every_prior_extreme hi hc (full_requires_extreme hs hc hb)).mp ha, he.mp hb⟩
  rintro ⟨ha, hb⟩
  have hh := he.mpr hb
  exact ⟨(every_prior_extreme hi hc (full_requires_extreme hs hc hh)).mpr ha, hh⟩

theorem PowerPanels.full_polynomial_iff (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hd : 0 < δ) :
    Tendsto (fun n => relative S n ((n : ℝ) ^ δ)) atTop (𝓝 1) ↔
      1 + β < 4 * α + 2 * δ := by
  refine ⟨fun hh => ?_, h.polynomial_above hm hd⟩
  rcases lt_trichotomy (1 + β) (4 * α + 2 * δ) with he | he | he
  · exact he
  · obtain ⟨ε, he', hu⟩ := h.polynomial_boundary hm hd he.symm
    obtain ⟨n, hn, ht⟩ := (hu.and
      (hh.eventually (lt_mem_nhds (sub_lt_self (1 : ℝ) he')))).exists
    exact (ht.not_ge hn.2).elim
  exact (zero_ne_one (tendsto_nhds_unique ((h.polynomial_price hm hd).mpr he) hh)).elim

theorem PowerPanels.prior_separation (h : PowerPanels S α β) (hm : ∀ i, 2 ≤ S.m i)
    (hd : 0 < δ) :
    (EveryPrior S (fun n => (n : ℝ) ^ δ) ∧
      Tendsto (fun n => relative S n ((n : ℝ) ^ δ)) atTop (𝓝 1)) ↔
      2 * α + 2 * δ ≤ 1 + β ∧ 1 + β < 4 * α + 2 * δ := by
  rw [h.full_polynomial_iff hm hd, h.every_prior_polynomial (fun i => le_trans (by decide)
    (hm i)) hd]

/-- One person with two signs at every step. Mismatch decays as
the inverse eighth root and the upper prediction costs the cube root. -/
theorem cube_root_separation :
    let S := successivePowers 2 (1 / 8)
    EveryPrior S (fun n => (n : ℝ) ^ (1 / 3 : ℝ)) ∧
      Tendsto (fun n => relative S n ((n : ℝ) ^ (1 / 3 : ℝ))) atTop (𝓝 1) := by
  exact ((successive_power_panels 2 (by norm_num : (0 : ℝ) < 1 / 8)).prior_separation
    (fun _ => le_rfl) (by norm_num : (0 : ℝ) < 1 / 3)).mpr (by constructor <;> norm_num)

end Rati.SLT.DiscountProbe.FreshPanel
