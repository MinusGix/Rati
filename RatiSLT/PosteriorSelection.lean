/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorMaximum

/-! # Learning a maximum under likelihood separation

Uniform likelihood ratios across separated levels force the posterior
toward the maximizing set, even when this set has zero prior mass.
Only comparisons within the support of the restricted prior matter.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter Set
open scoped ENNReal Topology

variable {W : Type*} [MetricSpace W] [MeasurableSpace W] [BorelSpace W]
  [TopologicalSpace.SeparableSpace W] {μ : Measure W} {S : Set W} {x y : W}
  {f g F : W → ℝ} {L : ℕ → W → ℝ} {a b c ε : ℝ}
variable {n : ℕ}

structure SelectsMaximum (μ : Measure W) (S : Set W) (f : W → ℝ)
    (L : ℕ → W → ℝ) : Prop extends CompactPrior μ S where
  objective : Continuous f
  cont : ∀ n, Continuous (L n)
  pos : ∀ n x, 0 < L n x
  gap : ∀ a b, a < b → b < priorMax μ S f → ∀ ε > (0 : ℝ), ∀ᶠ n in atTop,
    ∀ x ∈ (μ.restrict S).support, ∀ y ∈ (μ.restrict S).support,
      f x ≤ a → b ≤ f y → L n x ≤ ε * L n y

namespace SelectsMaximum
variable [IsFiniteMeasure μ] (h : SelectsMaximum μ S f L)
include h

omit [TopologicalSpace.SeparableSpace W] in
theorem integrable (n : ℕ) : IntegrableOn (L n) S μ :=
  (h.cont n).continuousOn.integrableOn_compact h.compact

omit [TopologicalSpace.SeparableSpace W] in
theorem evidence (n : ℕ) : 0 < ∫ x in S, L n x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (h.pos n x).le) (h.integrable n)]
  have he : Function.support (L n) = univ := Set.eq_univ_of_forall fun _ => (h.pos n _).ne'
  simpa only [he, univ_inter, pos_iff_ne_zero] using h.nonzero

theorem low_density (ha : a < priorMax μ S f) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ x ∈ (μ.restrict S).support, f x ≤ a →
      L n x ≤ ε * ∫ y in S, L n y ∂μ := by
  obtain ⟨b, hab, hb⟩ := exists_between ha
  let ν := μ.restrict S
  let T := {y | b < f y}
  have ht : MeasurableSet T := (isOpen_lt continuous_const h.objective).measurableSet
  have hm : 0 < ν.real T := ENNReal.toReal_pos (h.above h.objective hb).ne' (measure_ne_top _ _)
  filter_upwards [h.gap a b hab hb _ (mul_pos hm he)] with n hn x hx hxa
  have hi : Integrable (L n) ν := h.integrable n
  have hl : (∫ _ in T, L n x ∂ν) ≤ ∫ y in T, ν.real T * ε * L n y ∂ν := by
    refine setIntegral_mono_on_ae (integrable_const _) ((hi.const_mul _).integrableOn) ht ?_
    filter_upwards [Measure.support_mem_ae (μ := ν)] with y hy hby
    exact hn x hx y hy hxa (le_of_lt hby)
  rw [setIntegral_const, smul_eq_mul, integral_const_mul] at hl
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [← mul_assoc]
  exact hl.trans (mul_le_mul_of_nonneg_left
    (setIntegral_le_integral hi (ae_of_all _ fun y => (h.pos n y).le)) (mul_pos hm he).le)

theorem low_mass (ha : a < priorMax μ S f) :
    Tendsto (fun n => (∫ x in {x | f x ≤ a}, L n x ∂μ.restrict S) / ∫ x in S, L n x ∂μ)
      atTop (𝓝 0) := by
  let A := {x | f x ≤ a}
  have hm : MeasurableSet A := (isClosed_le h.objective continuous_const).measurableSet
  have hp : 0 < μ.real S := ENNReal.toReal_pos h.nonzero (measure_ne_top _ _)
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n =>
    hb.trans_le (div_nonneg (integral_nonneg fun _ => (h.pos n _).le) (h.evidence n).le),
    fun ε he => ?_⟩
  let δ := (ε / 2) / μ.real S
  filter_upwards [h.low_density ha (show 0 < δ from div_pos (half_pos he) hp)] with n hn
  have hi : Integrable (L n) (μ.restrict S) := h.integrable n
  have hu : (∫ x in A, L n x ∂μ.restrict S) ≤
      ∫ _ in A, δ * (∫ y in S, L n y ∂μ) ∂μ.restrict S := by
    refine setIntegral_mono_on_ae hi.integrableOn (integrable_const _) hm ?_
    filter_upwards [Measure.support_mem_ae (μ := μ.restrict S)] with x hx using hn x hx
  have heq : μ.real S * δ = ε / 2 := mul_div_cancel₀ _ hp.ne'
  have hs : (μ.restrict S).real A ≤ μ.real S := by
    rw [measureReal_def, Measure.restrict_apply hm]
    exact measureReal_mono inter_subset_right
  rw [setIntegral_const, smul_eq_mul] at hu
  rw [div_lt_iff₀ (h.evidence n)]
  refine hu.trans_lt (lt_of_le_of_lt (mul_le_mul_of_nonneg_right hs
    (mul_nonneg (div_nonneg (half_pos he).le hp.le) (h.evidence n).le)) ?_)
  rw [← mul_assoc, heq]
  exact mul_lt_mul_of_pos_right (half_lt_self he) (h.evidence n)

/-- At finite sample size, an error bound on a near-maximal region
costs only the remaining posterior probability times a global bound. -/
theorem payoff_bound (hg : Continuous g) (hε : 0 ≤ ε)
    (hn : ∀ x ∈ (μ.restrict S).support, a < f x → |g x - c| ≤ ε)
    (hm : ∀ x ∈ (μ.restrict S).support, |g x - c| ≤ b) (n : ℕ) :
    |posteriorMean μ S g (L n) - c| ≤ ε + b *
      ((∫ x in {x | f x ≤ a}, L n x ∂μ.restrict S) / ∫ x in S, L n x ∂μ) := by
  let A := {x | f x ≤ a}
  have ha : MeasurableSet A := (isClosed_le h.objective continuous_const).measurableSet
  have hi : Integrable (L n) (μ.restrict S) := h.integrable n
  have hj : Integrable (fun x => g x * L n x) (μ.restrict S) :=
    (hg.mul (h.cont n)).continuousOn.integrableOn_compact h.compact
  have hd := h.evidence n
  apply (mul_le_mul_iff_left₀ hd).mp
  rw [← abs_of_pos hd, ← abs_mul, abs_of_pos hd, sub_mul, posteriorMean, div_mul_cancel₀ _ hd.ne',
    add_mul, mul_assoc, div_mul_cancel₀ _ hd.ne', ← integral_const_mul,
    ← integral_sub hj (hi.const_mul c)]
  refine abs_integral_le_integral_abs.trans ?_
  have hu : Integrable (fun x => b * A.indicator (L n) x) (μ.restrict S) :=
    (hi.indicator ha).const_mul _
  have hk : (∫ x in S, b * A.indicator (L n) x ∂μ) =
      b * ∫ x in A, L n x ∂μ.restrict S := by rw [integral_const_mul, integral_indicator ha]
  rw [← hk, ← integral_const_mul, ← integral_add (hi.const_mul ε) hu]
  refine integral_mono_ae (hj.sub (hi.const_mul c)).abs ((hi.const_mul ε).add hu) ?_
  filter_upwards [Measure.support_mem_ae (μ := μ.restrict S)] with x hx
  simp only [← sub_mul, abs_mul, abs_of_pos (h.pos n x)]
  by_cases hl : x ∈ A
  · rw [indicator_of_mem hl]
    exact (mul_le_mul_of_nonneg_right (hm x hx) (h.pos n x).le).trans
      (le_add_of_nonneg_left (mul_nonneg hε (h.pos n x).le))
  rw [indicator_of_notMem hl, mul_zero, add_zero]
  exact mul_le_mul_of_nonneg_right (hn x hx (lt_of_not_ge hl)) (h.pos n x).le

theorem payoff (hg : Continuous g)
    (hmax : ∀ x ∈ (μ.restrict S).support, f x = priorMax μ S f → g x = c) :
    Tendsto (fun n => posteriorMean μ S g (L n)) atTop (𝓝 c) := by
  obtain ⟨M, hM⟩ := h.support.bddAbove_image (hg.sub continuous_const).abs.continuousOn
    (f := fun x => |g x - c|)
  have hm : ∀ x ∈ (μ.restrict S).support, |g x - c| ≤ M :=
    fun _ hx => hM (mem_image_of_mem _ hx)
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  obtain ⟨a, ha, hb⟩ := h.near_max h.objective hg hmax (half_pos he)
  have ht := (h.low_mass ha).const_mul M
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos he))] with n hn
  rw [Real.dist_eq]
  exact (h.payoff_bound hg (half_pos he).le
    (fun y hy hl => (hb y hy hl).le) hm n).trans_lt
    ((add_lt_add_right hn (ε / 2)).trans_eq (add_halves ε))

end SelectsMaximum
end Rati.SLT
