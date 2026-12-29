/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchMatching

/-! # Adding the same small share of zero-signal demonstrators

This perturbation preserves moment matching and converges weakly
to the original population. At every fixed positive share the
conditional record densities dominate the fair law uniformly.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

def zeroSignal : Signal := ⟨0, by constructor <;> norm_num⟩

def neutral : Population := ⟨Measure.dirac zeroSignal, inferInstance⟩

def share (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem share_pos (n : ℕ) : 0 < share n := by unfold share; positivity

theorem share_le (n : ℕ) : share n ≤ 1 :=
  (div_le_self (by norm_num) (le_add_of_nonneg_left (by positivity)))

def dilute (n : ℕ) (μ : Population) : Population :=
  populationMix μ neutral (sub_nonneg.mpr (share_le n)) (share_pos n).le (sub_add_cancel _ _)

theorem small_share_limit (μ ρ : Population) :
    Tendsto (fun n => populationMix μ ρ (sub_nonneg.mpr (share_le n))
      (share_pos n).le (sub_add_cancel _ _)) atTop (𝓝 μ) := by
  rw [ProbabilityMeasure.tendsto_iff_forall_integral_tendsto]
  intro f
  have ht : Tendsto share atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hh := (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul_const
    (populationMean f μ)).add (ht.mul_const (populationMean f ρ))
  rw [sub_zero, one_mul, zero_mul, add_zero] at hh
  apply hh.congr
  exact fun n => (populationMean_mix μ ρ (sub_nonneg.mpr (share_le n))
    (share_pos n).le (sub_add_cancel _ _) (f.integrable _) (f.integrable _)).symm

theorem dilute_tendsto (μ : Population) : Tendsto (fun n => dilute n μ) atTop (𝓝 μ) :=
  small_share_limit μ neutral

theorem MatchBelow.dilute_both (h : MatchBelow k μ ν) (n : ℕ) :
    MatchBelow k (dilute n μ) (dilute n ν) := by
  intro j hj
  unfold moment dilute
  rw [populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _),
    populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
  exact congrArg (fun a => (1 - share n) * a + share n * moment j neutral) (h j hj)

theorem neutral_record (m : ℕ) (d : ℝ) : (records m d).population neutral = fair m := by
  ext a
  change (∫ x, (choice (d * x.val)).iid m a ∂Measure.dirac zeroSignal) = _
  rw [integral_dirac, show zeroSignal.val = 0 from rfl, mul_zero]
  rfl

theorem dilute_record (μ : Population) (n m : ℕ) (d : ℝ) (a : Row m) :
    share n * fair m a ≤ (records m d).population (dilute n μ) a := by
  let P := records m d
  have hh : P.population (dilute n μ) a =
      (1 - share n) * P.population μ a + share n * P.population neutral a :=
    populationMean_mix μ neutral (sub_nonneg.mpr (share_le n)) (share_pos n).le
      (sub_add_cancel _ _) (P.integrable _ a) (P.integrable _ a)
  rw [← neutral_record m d]
  exact (le_add_of_nonneg_left (mul_nonneg (sub_nonneg.mpr (share_le n))
    ((P.population μ).nonneg a))).trans_eq hh.symm

end Rati.SLT.DiscountProbe.FreshPanel
