/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ShortEvidence

/-! # Observable signal losses in the three-model posterior

The latent signal is xy. Multiplying the likelihood by |xy|^p
therefore gives its p-th absolute moment numerator. At p = 0 the
report is precisely the posterior probability of a non-null branch.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p w : ℝ} {F : ℝ → ℝ}

def signalNumerator (ρ p : ℝ) (F : ℝ → ℝ) :=
  direct F (fun x => |x| ^ p) + ρ * latent (signalTilt p F) 1

def signalMoment (r ρ p : ℝ) (F : ℝ → ℝ) :=
  signalNumerator ρ p F / (r * F 0 + mixture ρ F 1)

def nonnull (r ρ : ℝ) (F : ℝ → ℝ) := mixture ρ F 1 / (r * F 0 + mixture ρ F 1)

theorem signalMoment_zero (r ρ : ℝ) (F : ℝ → ℝ) :
    signalMoment r ρ 0 F = nonnull r ρ F := by
  have he : signalTilt 0 F = F := by ext; simp [signalTilt]
  simp only [signalMoment, signalNumerator, he, Real.rpow_zero, nonnull, mixture, Pi.one_def]

theorem signalMoment_eq (r ρ p : ℝ) (F : ℝ → ℝ) :
    signalMoment r ρ p F =
      (direct F (fun x => |x| ^ p) + ρ * ((∫ x in ProductModel.unitInterval,
        ∫ y in ProductModel.unitInterval, |x * y| ^ p * F (x * y)) / 4)) /
          (r * F 0 + mixture ρ F 1) := by
  simp only [signalMoment, signalNumerator, latent, Pi.one_apply, one_mul]
  rfl

variable (hc : Continuous F) (hf : ∀ x, 0 < F x) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
include hc hf hρ hp

omit hc hp in
theorem signalNumerator_nonneg (p : ℝ) : 0 ≤ signalNumerator ρ p F := by
  simp only [signalNumerator, direct, latent, Pi.one_apply, one_mul, slice]
  refine add_nonneg (div_nonneg (integral_nonneg fun x =>
    signalTilt_nonneg (fun y => (hf y).le) p x) zero_le_two)
    (mul_nonneg hρ (div_nonneg (integral_nonneg fun _ =>
      integral_nonneg fun _ => signalTilt_nonneg (fun y => (hf y).le) _ _) (by norm_num)))

theorem signalMoment_mem (hr : 0 ≤ r) : signalMoment r ρ p F ∈ Icc (0 : ℝ) 1 := by
  have hd := direct_pos hc hf
  have hl := latent_pos hc hf
  have h₀ := hf 0
  have hd' : 0 < r * F 0 + mixture ρ F 1 := by simp only [mixture, Pi.one_apply]; positivity
  refine ⟨div_nonneg (signalNumerator_nonneg hf hρ p) hd'.le,
    (div_le_one hd').mpr (le_trans ?_ (le_add_of_nonneg_left (mul_nonneg hr h₀.le)))⟩
  have hh (x) (hx : |x| ≤ 1) : signalTilt p F x ≤ F x :=
    mul_le_of_le_one_left (hf x).le (Real.rpow_le_one (abs_nonneg _) hx hp)
  have hi := continuous_signalTilt hp hc
  simp only [signalNumerator, mixture, direct, latent, Pi.one_apply, one_mul]
  refine add_le_add (div_le_div_of_nonneg_right (setIntegral_mono_on
    hi.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc fun x hx =>
      hh x (abs_le.mpr hx)) zero_le_two) (mul_le_mul_of_nonneg_left ?_ hρ)
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (continuous_slice hi).integrableOn_Icc (continuous_slice hc).integrableOn_Icc
    measurableSet_Icc ?_) (by norm_num)
  intro x hx
  have hj : Continuous (fun y => signalTilt p F (x * y)) := hi.comp (by fun_prop)
  have hk : Continuous (fun y => F (x * y)) := by fun_prop
  refine setIntegral_mono_on hj.integrableOn_Icc hk.integrableOn_Icc measurableSet_Icc
    fun y hy => hh _ ?_
  rw [abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (abs_le.mpr hx)).trans (abs_le.mpr hy)

def signalBoost (w ρ : ℝ) := 1 + ρ * (-Real.log w)

theorem signalNumerator_bounds (hw : 0 < w) (hw' : w ≤ 1) :
    signalBoost w ρ * direct F (fun x => |x| ^ p) -
        ρ * ((w ^ 2)⁻¹ / 2) * direct F (fun x => |x| ^ (p + 2)) ≤ signalNumerator ρ p F ∧
    signalNumerator ρ p F ≤ signalBoost w ρ * direct F (fun x => |x| ^ p) +
        ρ * w ^ p * shortEvidence F w := by
  have hi := continuous_signalTilt hp hc
  have hn : ∀ x, 0 ≤ signalTilt p F x := signalTilt_nonneg (fun y => (hf y).le) p
  have hl := evidence_lower hi hn hw hw'
  have hu := (evidence_split_upper hi hn hw hw').trans (add_le_add le_rfl
    (shortEvidence_tilt hc (fun y => (hf y).le) hp hw.le))
  have he : direct (signalTilt p F) 1 = direct F (fun x => |x| ^ p) := by
    simp only [direct, Pi.one_apply, one_mul, signalTilt]
  have he' : direct (signalTilt p F) (fun x => x ^ 2) =
      direct F (fun x => |x| ^ (p + 2)) := by
    simp only [direct, signalTilt, Real.rpow_add_of_nonneg (abs_nonneg _) hp zero_le_two,
      Real.rpow_two, sq_abs, mul_assoc]
    simp_rw [mul_left_comm (_ ^ 2) (|_| ^ p)]
  rw [he, he'] at hl
  rw [he] at hu
  unfold signalBoost signalNumerator
  constructor
  · linarith only [mul_le_mul_of_nonneg_left hl hρ]
  linarith only [mul_le_mul_of_nonneg_left hu hρ]

end Rati.SLT.DiscountProbe.Atom
