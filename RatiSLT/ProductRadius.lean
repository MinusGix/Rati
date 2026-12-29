/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EqualMeanPriors
import Rati.Math.LocalTranslation
import SLT.VolumeScaling.LFoldProduct

/-! # A prior radius with any positive power and integer multiplicity

Start with independent uniform factors, take the absolute
product, then raise it to a positive power. Keep the
distribution on the unit interval so it can be used on
any of the equal-mean paths.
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
variable {a u : unitInterval}
open SingularLearningTheory
variable {h : ℕ}
variable {σ : ProbabilityMeasure unitInterval} {ℓ θ : ℝ} {p : unitInterval}

section
variable {X : Type*} [MeasurableSpace X] {ν₀ : Measure X} {U : Set X} {F : X → ℝ}

def radiusLaw (hp : ν₀ U ≠ 0) (hf : ν₀ U ≠ ∞) (F : X → ℝ) : ProbabilityMeasure unitInterval :=
  ProbabilityMeasure.map (⟨ProbabilityTheory.cond ν₀ U, Math.cond_probability hp hf⟩ :
    ProbabilityMeasure X)
    (fun x => projIcc (0 : ℝ) 1 zero_le_one (F x))

theorem radiusLaw_volume (hp : ν₀ U ≠ 0) (hf : ν₀ U ≠ ∞) (hs : MeasurableSet U)
    (hm : Measurable F) (hu : ∀ x ∈ U, F x ∈ Icc (0 : ℝ) 1)
    (hv : HasLLCExponentsOn ν₀ U F ℓ θ) :
    RadiusVolume (radiusLaw hp hf F) ℓ θ := by
  let c := (ν₀ U).toReal⁻¹
  have hc : 0 < c := inv_pos.mpr (ENNReal.toReal_pos hp hf)
  have he : sublevelVol (radiusLaw hp hf F : Measure unitInterval) univ (fun x => x.val) =
      fun t => c * sublevelVol ν₀ U F t := by
    funext t
    let f (x) := projIcc (0 : ℝ) 1 zero_le_one (F x)
    have hm' : Measurable f := continuous_projIcc.measurable.comp hm
    rw [sublevelVol, univ_inter]
    change ((ProbabilityTheory.cond ν₀ U).map f {u | u.val ≤ t}).toReal = _
    rw [Measure.map_apply hm' (measurableSet_le measurable_subtype_coe measurable_const)]
    have he' : U ∩ f ⁻¹' {u | u.val ≤ t} = U ∩ {x | F x ≤ t} := by
      ext x
      simp only [mem_inter_iff, mem_preimage, mem_ofPred_eq]
      exact and_congr_right fun hx => by simp [f, projIcc_of_mem _ (hu x hx)]
    rw [ProbabilityTheory.cond_apply hs, he', ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  rw [RadiusVolume, HasLLCExponentsOn, he]
  exact Asymptotics.IsTheta.const_mul_left hc.ne' hv
end

def radiusCube (k : ℕ) := Set.univ.pi fun _ : Fin (k + 1) => Icc (-1 : ℝ) 1

theorem radiusCube_finite (k : ℕ) :
    volume (radiusCube k) ≠ 0 ∧ volume (radiusCube k) ≠ ∞ := by
  rw [radiusCube, volume_pi_pi]
  simp only [Real.volume_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  constructor
  · positivity
  exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top

def productRadius (k : ℕ) (ℓ : ℝ) :=
  radiusLaw (radiusCube_finite k).1 (radiusCube_finite k).2
    (fun x => ((∏ i, x i) ^ 2) ^ ((1 / 2 : ℝ) / ℓ))

theorem productRadius_volume (k : ℕ) (hℓ : 0 < ℓ) :
    RadiusVolume (productRadius k ℓ) ℓ (k + 1) := by
  have hr : 0 < (1 / 2 : ℝ) / ℓ := by positivity
  apply radiusLaw_volume
  · exact (isCompact_univ_pi fun _ => isCompact_Icc).measurableSet
  · fun_prop
  · intro x hx
    exact ⟨rpow_nonneg (sq_nonneg _) _, rpow_le_one (sq_nonneg _)
      (by simpa only [sq_abs, one_pow] using
        pow_le_pow_left₀ (abs_nonneg _) (abs_prod_le_one hx) 2) hr.le⟩
  have hv := (hasLLCOn_prod_sq k).hasLLCExponentsOn (by positivity)
  have hh := hv.rpow_comp hr (fun _ _ => sq_nonneg _)
  rw [show (1 / 2 : ℝ) / (1 / 2 / ℓ) = ℓ by field_simp] at hh
  exact hh

end Rati.SLT.DiscountProbe.FreshPanel
