/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalGap

/-! # Comparing signal and reward costs on every record -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology
open ProductModel ScaleIdentity

variable {r ρ v p w : ℝ} {F : ℝ → ℝ}

variable (hc : Continuous F) (hf : ∀ x, 0 < F x) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
include hc hf hr hρ hp

theorem signalMoment_pos : 0 < signalMoment r ρ p F := by
  have hd := direct_pos hc hf
  have hl := latent_pos hc hf
  have h₀ := hf 0
  have hd' : 0 < direct F (fun x => |x| ^ p) := by
    rcases hp.eq_or_lt with he | hh
    · simpa only [← he, Real.rpow_zero, Pi.one_def] using hd
    exact direct_power_pos hc hf hh
  have hl' : 0 ≤ latent (signalTilt p F) 1 := by
    simp only [latent, Pi.one_apply, one_mul, slice]
    exact div_nonneg (integral_nonneg fun _ => integral_nonneg fun _ =>
      signalTilt_nonneg (fun y => (hf y).le) _ _) (by norm_num)
  simp only [signalMoment, signalNumerator, mixture, Pi.one_apply]
  positivity

theorem signal_le_reward : signalMoment r ρ p F ≤ fullMoment r ρ p F := by
  have hd := direct_pos hc hf
  have hl := latent_pos hc hf
  have h₀ := hf 0
  have hd' : 0 < r * F 0 + mixture ρ F 1 := by simp only [mixture, Pi.one_apply]; positivity
  refine div_le_div_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ hρ)) hd'.le
  simp only [latent, Pi.one_apply, one_mul]
  have hi := continuous_signalTilt hp hc
  have hj := ((Real.continuous_rpow_const hp).comp continuous_abs).mul (continuous_slice hc)
  refine div_le_div_of_nonneg_right (setIntegral_mono_on
    (continuous_slice hi).integrableOn_Icc hj.integrableOn_Icc measurableSet_Icc ?_) (by norm_num)
  intro x _
  dsimp only [Function.comp_apply, slice]
  rw [← integral_const_mul]
  have hk : Continuous (fun y => signalTilt p F (x * y)) := hi.comp (by fun_prop)
  have hq : Continuous (fun y => F (x * y)) := by fun_prop
  refine setIntegral_mono_on hk.integrableOn_Icc (hq.integrableOn_Icc.const_mul _)
    measurableSet_Icc fun y hy => ?_
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (abs_nonneg _)
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hy)) hp) (hf _).le

end Rati.SLT.DiscountProbe.Atom

namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

private theorem sampling_pos {f : Ω → ℝ} (hi : Integrable f P) (hf : ∀ ω, 0 < f ω) :
    SamplingWeight P f := by
  refine ⟨fun ω => (hf ω).le, hi, ?_⟩
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hf ω).le) hi,
    show Function.support f = Set.univ from Set.eq_univ_of_forall fun ω => (hf ω).ne',
    measure_univ]
  exact one_pos

theorem signal_weight {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hp : 0 ≤ p) :
    SamplingWeight P (signalReport D Y R S p n) :=
  sampling_pos (hx.joint_law.integrable_comp_of_integrable
    (g := fun a => signalMoment (R n) (S n) p (likelihood (D n) a)) Integrable.of_finite)
    (fun _ => signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hs hp)

theorem reward_weight {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hp : 0 ≤ p) :
    SamplingWeight P (fullReport D Y R S p n) :=
  sampling_pos (hx.joint_law.integrable_comp_of_integrable
    (g := fun a => fullMoment (R n) (S n) p (likelihood (D n) a)) Integrable.of_finite)
    (fun _ => (signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hs hp).trans_le
      (signal_le_reward (continuous_likelihood _ _) (likelihood_pos _ _) hr hs hp))

theorem signal_gap_mem {n : ℕ} (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ R n) (hs : 0 ≤ S n) (hp : 0 ≤ p) :
    signalGap P D Y R S p n ∈ Ico (0 : ℝ) 1 := by
  have hf := signal_weight hx hr hs hp
  have hg := reward_weight hx hr hs hp
  exact ⟨sub_nonneg.mpr ((div_le_one hg.pos).mpr (integral_mono hf.finite hg.finite
    fun ω => signal_le_reward (continuous_likelihood _ _) (likelihood_pos _ _) hr hs hp)),
    sub_lt_self _ (div_pos hf.pos hg.pos)⟩

end Rati.SLT.DiscountProbe.Local
