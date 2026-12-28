/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBudget
import RatiSLT.NormalSelection
import RatiSLT.EffectCurve

/-! # How large a data-dependent weight can reverse the two averages?

Normalize the cap on the null odds by √t. The limiting minimum
selected loss decreases from two to one as this cap grows. It gives
the largest possible relative effect on the mean risks.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology

open Selection

variable {a c : ℝ}

def adaptiveScale := lowerMean (gaussianReal 0 1) normalEvidence normalRisk

private theorem normalRisk_continuous : Continuous normalRisk := by
  unfold normalRisk
  fun_prop

theorem normalModel : Model (gaussianReal 0 1) normalEvidence normalRisk :=
  ⟨normalEvidence_continuous.measurable, normalEvidence_pos,
    normalRisk_continuous.measurable, normalRisk_integrable⟩

private theorem normal_all_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ᵐ z ∂gaussianReal 0 1, f z ≤ g z) (z : ℝ) : f z ≤ g z := by
  have he : (fun x => min (f x) (g x)) =ᵐ[volume] f :=
    (gaussianReal_absolutelyContinuous' 0 one_ne_zero).ae_le (h.mono fun _ hx => min_eq_left hx)
  exact min_eq_left_iff.mp (congrFun ((Continuous.ae_eq_iff_eq volume (hf.min hg) hf).mp he) z)

theorem normalRisk_low {x : ℝ} (hx : 1 < x) :
    ¬ ∀ᵐ z ∂gaussianReal 0 1, x ≤ normalRisk z := by
  intro h
  have hi := normal_all_le (continuous_const (y := x)) normalRisk_continuous h 0
  exact hx.not_ge (by simpa [normalRisk] using hi)

theorem normalRisk_high (x : ℝ) : ¬ ∀ᵐ z ∂gaussianReal 0 1, normalRisk z ≤ x := by
  intro h
  have hi := normal_all_le normalRisk_continuous (continuous_const (y := x)) h x
  change 1 + x ^ 2 ≤ x at hi
  nlinarith only [hi, sq_nonneg (x - 1/2)]

theorem adaptiveScale_zero : adaptiveScale 0 = 2 := by
  rw [adaptiveScale, normalModel.zero, ← normalSelected_zero]
  exact (Selection.mean_zero _ normalEvidence_pos _).symm

theorem adaptiveScale_continuous : ContinuousOn adaptiveScale (Ici 0) := normalModel.continuous

theorem adaptiveScale_strict : StrictAntiOn adaptiveScale (Ici 0) :=
  normalModel.strict (normalRisk_high _)

theorem adaptiveScale_top : Tendsto adaptiveScale atTop (𝓝 1) :=
  normalModel.top (fun _ => le_add_of_nonneg_right (sq_nonneg _)) (fun _ => normalRisk_low)

theorem adaptiveScale_mem (ha : 0 ≤ a) : adaptiveScale a ∈ Ioc (1 : ℝ) 2 := by
  refine ⟨?_, (adaptiveScale_strict.antitoneOn self_mem_Ici ha ha).trans_eq adaptiveScale_zero⟩
  have h : a < a + 1 := lt_add_one _
  exact ((normalModel.problem (ha.trans h.le)).bound
    (fun _ => le_add_of_nonneg_right (sq_nonneg _))).trans_lt
    (adaptiveScale_strict ha (ha.trans h.le) h)

def adaptiveEffect (c a : ℝ) := ModelEffect.fraction c (adaptiveScale a)

theorem adaptiveEffect_zero (c : ℝ) : adaptiveEffect c 0 = c / (4 + c) := by
  rw [adaptiveEffect, adaptiveScale_zero, ModelEffect.fraction, show (2 : ℝ) * 2 = 4 by norm_num]

theorem adaptiveEffect_continuous (hc : 0 < c) :
    ContinuousOn (adaptiveEffect c) (Ici 0) := by
  refine continuousOn_const.div
    ((continuousOn_const.mul adaptiveScale_continuous).add continuousOn_const) fun a ha => ?_
  have hp := zero_lt_one.trans (adaptiveScale_mem ha).1
  exact (show 0 < 2 * adaptiveScale a + c by positivity).ne'

theorem adaptiveEffect_strict (hc : 0 < c) : StrictMonoOn (adaptiveEffect c) (Ici 0) := by
  intro a ha b hb hab
  have hp := zero_lt_one.trans (adaptiveScale_mem hb).1
  exact div_lt_div_of_pos_left hc (by positivity)
    (by linarith only [adaptiveScale_strict ha hb hab])

theorem adaptiveEffect_top (hc : 0 < c) : Tendsto (adaptiveEffect c) atTop (𝓝 (c / (2 + c))) := by
  have ht := (adaptiveScale_top.const_mul 2).add_const c
  rw [mul_one] at ht
  exact tendsto_const_nhds.div ht (by positivity)

theorem exists_crossover (hc : 0 < c) :
    ∃! a, 0 < a ∧ adaptiveEffect c a = gaussianEffect c := by
  have hl := (adaptiveEffect_zero c).trans_lt (gaussianEffect_lower hc)
  obtain ⟨b, hb, hu⟩ := ((eventually_ge_atTop 0).and
    ((adaptiveEffect_top hc).eventually (lt_mem_nhds (gaussianEffect_upper hc)))).exists
  obtain ⟨a, ha, he⟩ := intermediate_value_Icc hb
    ((adaptiveEffect_continuous hc).mono Icc_subset_Ici_self)
    (show gaussianEffect c ∈ Icc (adaptiveEffect c 0) (adaptiveEffect c b) from
      ⟨hl.le, (show gaussianEffect c < adaptiveEffect c b from hu).le⟩)
  exact ⟨a, ⟨lt_of_le_of_ne ha.1 (fun he' => hl.ne (he' ▸ he)), he⟩,
    fun x hx => (adaptiveEffect_strict hc).injOn hx.1.le ha.1 (hx.2.trans he.symm)⟩

end Rati.SLT.DiscountProbe.Local
