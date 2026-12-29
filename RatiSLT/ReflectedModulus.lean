/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledModulus
import RatiSLT.SignalReflection
import RatiSLT.TiltedKernel

/-! # Even and odd directions cannot mask each other

Reflecting all signals permutes records without changing the
discrimination of any pair of population laws. Thus the modulus
of a sum of even and odd parts measures their absolute changes
added on a single close pair. This works for every design.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {m k : ℕ} {d : ℝ}
open BinaryEvidence

def mirrorPopulation (μ : Population) : Population := μ.map reflectSignal

theorem mirror_mean (μ : Population) {f : Signal → ℝ} (hf : Continuous f) :
    populationMean f (mirrorPopulation μ) = populationMean (f ∘ reflectSignal) μ := by
  rw [mirrorPopulation, populationMean, ProbabilityMeasure.toMeasure_map,
    integral_map_of_stronglyMeasurable continuous_reflectSignal.measurable hf.stronglyMeasurable]
  rfl

theorem mirror_moment (μ : Population) (k : ℕ) :
    moment k (mirrorPopulation μ) = (-1)^k * moment k μ := by
  rw [moment, mirror_mean _ (continuous_power _)]
  have he : power k ∘ reflectSignal = fun x => (-1 : ℝ)^k * power k x := by
    ext x
    simp [power, reflectSignal, ← mul_pow]
  rw [he]
  simp only [populationMean, integral_const_mul]

def flipRow (m : ℕ) : Row m ≃ Row m where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

theorem flip_choice (z : ℝ) (b : Bool) : choice (-z) (!b) = choice z b := by
  cases b <;> simp [(choice_split _).1, (choice_split _).2, Real.tanh_neg, sub_eq_add_neg]

theorem mirror_record (m : ℕ) (d : ℝ) (μ : Population) (w : Row m) :
    (records m d).population (mirrorPopulation μ) (flipRow m w) =
      (records m d).population μ w := by
  let f (a : Row m) (x : Signal) := (choice (d * x.val)).iid m a
  have hc (a) : Continuous (f a) := by
    simp only [f, ProbDist.iid_apply]
    exact continuous_finsetProd _ fun j _ =>
      (ProbePlan.continuous_choice (a j)).comp (continuous_const.mul continuous_subtype_val)
  change populationMean (f (flipRow m w)) (mirrorPopulation μ) = populationMean (f w) μ
  rw [mirror_mean _ (hc _)]
  refine congrArg (fun g => populationMean g μ) ?_
  funext x
  simp only [Function.comp_apply, f, ProbDist.iid_apply, reflectSignal, mul_neg]
  exact Finset.prod_congr rfl fun j _ => flip_choice (d * x.val) (w j)

theorem Schedule.contrast_mirror (S : Schedule) (n : ℕ) (μ ν : Population) :
    S.contrast n (mirrorPopulation μ) (mirrorPopulation ν) = S.contrast n μ ν := by
  rw [contrast_eq, contrast_eq]
  refine Finset.sum_congr rfl fun i _ => congrArg (_ * ·) ?_
  exact ProbDist.triangular_reindex _ _ _ _ (flipRow _) (mirror_record _ _ _)
    (mirror_record _ _ _)

theorem Schedule.modulus_bound (S : Schedule) (n : ℕ) (hg : Continuous g)
    (h : S.contrast n μ ν ≤ 1) : |g μ - g ν| ≤ S.modulus n g :=
  (S.modulus_le_iff n hg).mp le_rfl μ ν h

theorem Schedule.modulus_split_iff (S : Schedule) (n : ℕ) (hg : Continuous g)
    {f h : Population → ℝ} (he : ∀ μ, g μ = f μ + h μ)
    (ho : ∀ μ, f (mirrorPopulation μ) = -f μ) (hp : ∀ μ, h (mirrorPopulation μ) = h μ) :
    S.modulus n g ≤ r ↔ ∀ μ ν, S.contrast n μ ν ≤ 1 →
      |f μ - f ν| + |h μ - h ν| ≤ r := by
  rw [S.modulus_le_iff n hg]
  constructor
  · intro hh μ ν hμ
    have h₁ := hh μ ν hμ
    have h₂ := hh (mirrorPopulation μ) (mirrorPopulation ν)
      ((S.contrast_mirror n μ ν).trans_le hμ)
    simp only [he, ho, hp, abs_le] at h₁ h₂
    rcases abs_choice (f μ - f ν) with hf | hf <;>
      rcases abs_choice (h μ - h ν) with hh | hh <;> rw [hf, hh]
    all_goals linarith only [h₁.1, h₁.2, h₂.1, h₂.2]
  intro hh μ ν hμ
  rw [he, he, add_sub_add_comm]
  exact (abs_add_le _ _).trans (hh μ ν hμ)

end Rati.SLT.DiscountProbe.FreshPanel
