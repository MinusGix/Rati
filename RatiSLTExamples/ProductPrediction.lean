/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.EqualMeanPrices
import RatiSLTExamples.LogVolumePrices
import RatiSLT.ProductRadius

/-! # A decision reversal caused by logarithmic multiplicity

Change only the number of independent factors in the prior
radius. Both priors retain the same atom, mean-displacement
power and cost as a function of displacement along the path.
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
variable {l q : ℝ}
variable {σ : ProbabilityMeasure unitInterval} {p : unitInterval} {ℓ θ : ℝ}
variable {z : unitInterval} {δ : ℝ}
variable {j : ℕ} {β : ℝ}

theorem multiplicity_separation (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) (hℓ : 0 < ℓ) (z : unitInterval)
    (hβ : β ∈ Ioo (j : ℝ) k) :
    let ρ := equalMeanPrior p (productRadius j ℓ) z
    let σ := equalMeanPrior p (productRadius k ℓ) z
    let c := logPrice S (ℓ + (1 + z.val)) β
    Tendsto c atTop atTop ∧
      Tendsto (fun n => ownRelative S ρ n (c n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ownRelative S σ n (c n)) atTop (𝓝 1) := by
  have hz := z.property.1
  have hx : 0 < ℓ + (1 + z.val) := by positivity
  have he (i) : (equalMeanPrior p (productRadius i ℓ) z : Measure Population).real
      {point high} ∈ Ioo (0 : ℝ) 1 := by
    rw [equalMeanPrior_mass (productRadius_volume i hℓ) hℓ]
    exact hp
  have hv (i) := equalMean_volume (productRadius_volume i hℓ) hℓ hp.2 z
  exact ⟨logPrice_diverges hs hx β, logPrice_learns hi hs (he j) (hv j) hx
    (by rw [add_sub_cancel_right]; exact hβ.1), logPrice_full hi hs (he k) (hv k) hx
    (by rw [add_sub_cancel_right]; exact hβ.2)⟩

/-- One factor and two factors, with the price between their boundaries. -/
theorem logarithmic_example (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : p.val ∈ Ioo (0 : ℝ) 1) :
    let ρ := equalMeanPrior p (productRadius 0 1) 0
    let σ := equalMeanPrior p (productRadius 1 1) 0
    let c := logPrice S 2 (1 / 2)
    Tendsto c atTop atTop ∧
      Tendsto (fun n => ownRelative S ρ n (c n)) atTop (𝓝 0) ∧
      Tendsto (fun n => ownRelative S σ n (c n)) atTop (𝓝 1) := by
  have hh := multiplicity_separation hi hs hp zero_lt_one 0 (j := 0) (k := 1) (β := 1/2)
    (by norm_num)
  rw [show (1 : ℝ) + (1 + (0 : unitInterval).val) = 2 by norm_num] at hh
  exact hh

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
