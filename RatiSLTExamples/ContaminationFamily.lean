/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ContaminationRates

/-! # A countable family with no common rate-optimal rule

A single predictor can achieve every prior's Bayes rate exactly
when the exponents of the contamination priors are bounded above.
The bound need not be uniform in the constants on regret.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}
open SingularLearningTheory Real
variable {p z t : unitInterval} {δ : ℝ}
variable {l q κ : ℝ}
open ConfidenceRadius
variable {ι : Type*} {L : ι → ℝ}
variable (hi : BoundedInfo S) (hs : Pooled S 1) (hp : p.val ∈ Ioo (0 : ℝ) 1)
include hi hs hp

theorem contamination_family_iff [Nonempty ι] (hL : ∀ i, 0 < L i) :
    (∃ d : Predictor S, ∀ i, predictionRisk S (contaminationPrior p (L i)) (rootExposure S) d
      =O[atTop] bestRisk S (contaminationPrior p (L i)) (rootExposure S)) ↔
      BddAbove (Set.range L) := by
  let A := fun i => contaminationProfile hs hp (hL i)
  obtain ⟨j⟩ := (inferInstance : Nonempty ι)
  have h := (prediction_tests hi hs).family_rate_iff A j
  refine h.trans ?_
  have ht := (root_grows hs).eventually (eventually_gt_atTop 1)
  constructor
  · rintro ⟨c, _, hc⟩
    refine ⟨c * L j, ?_⟩
    rintro _ ⟨i, rfl⟩
    obtain ⟨n, h₀, h₁, h₂, h₃⟩ := (ht.and ((contamination_level hs hp (hL i)).and
      ((contamination_level hs hp (hL j)).and (hc i).2))).exists
    change (contaminationProfile hs hp (hL i)).level n ≤
      c * (contaminationProfile hs hp (hL j)).level n at h₃
    rw [h₁, h₂, ← mul_assoc] at h₃
    exact (mul_le_mul_iff_left₀ (log_pos h₀)).mp h₃
  rintro ⟨M, hM⟩
  let c := max (M / L j) 1
  refine ⟨c, le_max_right _ _, fun i => ⟨?_, ?_⟩⟩
  · exact ((contamination_order hs hp (hL j)).trans
      (contamination_order hs hp (hL i)).symm).1
  have hm : L i ≤ M := hM (mem_range_self i)
  have hc : M ≤ c * L j := (div_le_iff₀ (hL j)).mp (le_max_left _ _)
  filter_upwards [ht, contamination_level hs hp (hL i), contamination_level hs hp (hL j)]
    with n h₀ h₁ h₂
  unfold A
  rw [h₁, h₂, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hm.trans hc) (log_pos h₀).le


/-- Every finite prefix permits a common rate-optimal rule. The full list does not. -/
theorem contamination_countable :
    let priors := fun j : ℕ => contaminationPrior p (j + 1 : ℝ)
    let C := rootExposure S
    (∀ k : ℕ, ∃ d : Predictor S, ∀ j : Fin (k + 1),
      predictionRisk S (priors j.val) C d =O[atTop] bestRisk S (priors j.val) C) ∧
    ¬ ∃ d : Predictor S, ∀ j : ℕ,
      predictionRisk S (priors j) C d =O[atTop] bestRisk S (priors j) C := by
  constructor
  · intro k
    exact (contamination_family_iff hi hs hp
      (L := fun j : Fin (k + 1) => (j.val : ℝ) + 1) (fun _ => by positivity)).mpr
        (Set.finite_range _).bddAbove
  intro he
  obtain ⟨M, hM⟩ := (contamination_family_iff hi hs hp
    (L := fun j : ℕ => (j : ℝ) + 1) (fun _ => by positivity)).mp he
  obtain ⟨n, hn⟩ := exists_nat_gt M
  have hh : (n : ℝ) + 1 ≤ M := hM (mem_range_self n)
  linarith only [hn, hh]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
