/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ExperimentMixture
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Integral

/-!
# When the nuisance parameter can absorb a change in the target

If two experiments coincide after translating a nuisance parameter,
total variation between their marginal laws is controlled by translation
of its density alone. The observation spaces may grow arbitrarily fast.
-/

noncomputable section
namespace Rati.SLT.LawFamily

open Rati.Learning MeasureTheory Filter
open scoped Topology ENNReal

private theorem continuous_diff {f : ℝ → ℝ} (hf : Integrable f) :
    Continuous fun d : ℝ => ∫ t, |f t - f (t + d)| := by
  let g (d : ℝ) : C(ℝ, ℝ) := ⟨fun t => t + d, by fun_prop⟩
  have hg : Continuous g :=
    ContinuousMap.continuous_of_continuous_uncurry _ (continuous_snd.add continuous_fst)
  have hm (d : ℝ) : MeasurePreserving (g d) volume volume :=
    measurePreserving_add_right volume d
  have ht := (continuous_const (y := hf.toL1 f)).compMeasurePreservingLp hg hm (by norm_num)
  refine (Continuous.norm ((continuous_const (y := hf.toL1 f)).sub ht)).congr fun d => ?_
  have hd : Integrable (f ∘ g d) := (hm d).integrable_comp_of_integrable hf
  change ‖hf.toL1 f - Lp.compMeasurePreserving (g d) (hm d) (hf.toL1 f)‖ = _
  have he : Lp.compMeasurePreserving (g d) (hm d) (hf.toL1 f) = hd.toL1 _ :=
    Lp.toLp_compMeasurePreserving (memLp_one_iff_integrable.mpr hf) (hm d)
  rw [he, ← Integrable.toL1_sub, Integrable.norm_toL1_eq_lintegral_eNorm,
    ← integral_norm_eq_lintegral_eNorm (hf.sub hd).aestronglyMeasurable]
  simp only [Pi.sub_apply, Function.comp_apply, Real.norm_eq_abs]
  rfl

variable {A : Type*} [Fintype A] {P Q : LawFamily ℝ A}
  {μ : Measure ℝ} [IsProbabilityMeasure μ] {d : ℝ}

def density (μ : Measure ℝ) (t : ℝ) := (μ.rnDeriv volume t).toReal

theorem density_integrable (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    Integrable (density μ) := by
  rw [← integrableOn_univ]
  exact Measure.integrableOn_toReal_rnDeriv (measure_ne_top _ _)

/-- An upper bound which does not involve the size or informativeness
of the observed record. -/
theorem shift_tv (hμ : μ ≪ volume) (h : ∀ t, P.law t = Q.law (t + d)) :
    tvDist (P.average μ) (Q.average μ) ≤
      1 / 2 * ∫ t, |density μ t - density μ (t + d)| := by
  let D (a : A) (t : ℝ) := (density μ t - density μ (t + d)) * P.law t a
  have e (a : A) (t : ℝ) : D a t =
      density μ t * P.law t a - density μ (t + d) * Q.law (t + d) a := by
    unfold D
    rw [sub_mul, h]
  have hd (a : A) : Integrable (D a) ∧
      (∫ t, D a t) = P.average μ a - Q.average μ a := by
    have hp : Integrable (fun t => density μ t * P.law t a) :=
      (integrable_toReal_rnDeriv_mul_iff hμ).mpr (P.integrable μ a)
    have hq := (integrable_toReal_rnDeriv_mul_iff hμ).mpr (Q.integrable μ a)
    have ht : Integrable (fun t => density μ (t + d) * Q.law (t + d) a) :=
      (measurePreserving_add_right volume d).integrable_comp_of_integrable
        (g := fun t => density μ t * Q.law t a) hq
    rw [funext (e a)]
    refine ⟨hp.sub ht, ?_⟩
    rw [integral_sub hp ht, integral_add_right_eq_self
      (fun t => density μ t * Q.law t a) d]
    unfold density
    rw [integral_toReal_rnDeriv_mul hμ, integral_toReal_rnDeriv_mul hμ]
    rfl
  have he (t : ℝ) : |density μ t - density μ (t + d)| = ∑ a, |D a t| := by
    simp only [D, abs_mul, abs_of_nonneg ((P.law t).nonneg _), ← Finset.mul_sum,
      (P.law t).sum_eq_one, mul_one]
  unfold tvDist
  conv_rhs => enter [2, 2, t]; rw [he]
  rw [integral_finsetSum _ (f := fun a t => |D a t|) (fun a _ => (hd a).1.abs)]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ?_) (by norm_num)
  rw [← (hd a).2]
  exact abs_integral_le_integral_abs

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {F G : ∀ n, LawFamily ℝ (I n)}
  {δ : ℕ → ℝ}

theorem shift_tv_tendsto (hμ : μ ≪ volume)
    (hδ : Tendsto δ atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ t, (F n).law t = (G n).law (t + δ n)) :
    Tendsto (fun n => tvDist ((F n).average μ) ((G n).average μ)) atTop (𝓝 0) := by
  have ht := ((continuous_diff (density_integrable μ)).tendsto 0).comp hδ
  simp only [add_zero, sub_self, abs_zero, integral_zero] at ht
  have hu := ht.const_mul (1 / 2)
  rw [mul_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => tvDist_nonneg _ _) (h.mono fun _ hn => shift_tv hμ hn)

end Rati.SLT.LawFamily
