/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PrefixValue
import Rati.Learning.SeparatingMoments

/-! # Residuals with zero moments against every finite record

The multipliers preserving these moment equations form an algebra.
If their continuous representatives separate the possible features,
zero record moments imply zero moments against all functions of those
features on a compactly supported feature law.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : W → T} {b : W → ℝ}
variable {h f : W → ℝ}

/-- Every likelihood-weighted numerator of h vanishes. -/
structure ZeroMoments (ν : Measure W) (h : W → ℝ) : Prop where
  integrable : Integrable h ν
  zero : ∀ n (a : Row n), (∫ w, h w * (M.rows n).law w a ∂ν) = 0

variable {M}

omit [IsProbabilityMeasure ν] in
theorem ZeroMoments.mean (hh : M.ZeroMoments ν h) : (∫ w, h w ∂ν) = 0 := by
  have he := hh.zero 0 (fun _ => false)
  have ho (w : W) : (M.rows 0).law w (fun _ => false) = 1 := by
    have hs := ((M.rows 0).law w).sum_eq_one
    rw [Fintype.sum_unique] at hs
    exact (congrArg ((M.rows 0).law w).prob (Subsingleton.elim _ _)).trans hs
  simpa only [ho, mul_one] using he

omit [IsProbabilityMeasure ν] in
theorem ZeroMoments.add (hh : M.ZeroMoments ν h) (hf : M.ZeroMoments ν f) :
    M.ZeroMoments ν (fun w => h w + f w) := by
  refine ⟨hh.integrable.add hf.integrable, fun n a => ?_⟩
  simp_rw [add_mul]
  rw [integral_add (M.integrable_weight hh.integrable a) (M.integrable_weight hf.integrable a),
    hh.zero, hf.zero, add_zero]

omit [IsProbabilityMeasure ν] in
theorem ZeroMoments.scale (hh : M.ZeroMoments ν h) (c : ℝ) :
    M.ZeroMoments ν (fun w => h w * c) := by
  refine ⟨hh.integrable.mul_const c, fun n a => ?_⟩
  simp_rw [mul_right_comm (h _) c]
  rw [integral_mul_const, hh.zero, zero_mul]

variable (M)

/-- A parameter statistic whose multiplication preserves all zero
record moments. The definition requires no estimator of the statistic. -/
def Multiplier (ν : Measure W) (f : W → ℝ) : Prop :=
  ∀ ⦃h⦄, M.ZeroMoments ν h → M.ZeroMoments ν (fun w => h w * f w)

variable {X : Type*} [TopologicalSpace X]

def multipliers (ν : Measure W) (V : W → X) : Subalgebra ℝ C(X, ℝ) where
  carrier := {a | M.Multiplier ν (a ∘ V)}
  add_mem' := by
    intro a b ha hb h hh
    change M.Multiplier ν (a ∘ V) at ha
    change M.Multiplier ν (b ∘ V) at hb
    simp only [ContinuousMap.add_apply, Function.comp_apply, mul_add]
    exact (ha hh).add (hb hh)
  mul_mem' := by
    intro a b ha hb h hh
    change M.Multiplier ν (a ∘ V) at ha
    change M.Multiplier ν (b ∘ V) at hb
    simp only [ContinuousMap.mul_apply, Function.comp_apply, ← mul_assoc]
    exact hb (ha hh)
  algebraMap_mem' c := fun _ hh => hh.scale c

variable {M} {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    {V : W → E} {K : Set E}

variable {μ : Measure W} [IsFiniteMeasure μ]

/-- A bounded signed residual undetected by any finite record is also
undetected by every integrable function of the features. -/
theorem ZeroMoments.orthogonal (hh : M.ZeroMoments μ h) (hb : ∀ᵐ w ∂μ, ‖h w‖ ≤ 1)
    (hV : Measurable V) (hK : IsCompact K) (hs : ∀ᵐ w ∂μ, V w ∈ K)
    (hsep : (M.multipliers μ V).SeparatesPoints) {r : E → ℝ} (hm : Measurable r)
    (hr : Integrable (r ∘ V) μ) : (∫ w, h w * r (V w) ∂μ) = 0 := by
  refine SeparatingMoments.test hsep hK hV hs hh.integrable hb ?_ hm hr
  intro a ha
  change M.Multiplier μ (a ∘ V) at ha
  exact (ha hh).mean

theorem ZeroMoments.ae_zero (hh : M.ZeroMoments μ h) (hb : ∀ᵐ w ∂μ, ‖h w‖ ≤ 1)
    (hV : Measurable V) (hK : IsCompact K) (hs : ∀ᵐ w ∂μ, V w ∈ K)
    (hsep : (M.multipliers μ V).SeparatesPoints) (hf : Factors μ V h) : h =ᵐ[μ] 0 := by
  refine SeparatingMoments.ae_zero hsep hK hV hs hh.integrable hb ?_ hf
  intro a ha
  change M.Multiplier μ (a ∘ V) at ha
  exact (ha hh).mean

omit [IsProbabilityMeasure ν] in
theorem Factors.sub (hg : Factors ν L g) (hb : Factors ν L b) :
    Factors ν L (fun w => g w - b w) := by
  obtain ⟨r, hr, he⟩ := hg
  obtain ⟨s, hs, he'⟩ := hb
  exact ⟨r - s, hr.sub hs, he.sub he'⟩

variable (M)

theorem sameRisk_iff_zeroMoments (hr : M.Reveals ν L) (hL : Measurable L)
    (hg : UnitCost ν g) :
    M.fullRisk ν g = labelRisk ν L g ↔
      M.ZeroMoments ν (fun w => g w - labelMean ν L g w) := by
  rw [M.sameRisk_iff_moments hr hL hg]
  constructor
  · intro h
    refine ⟨hg.integrable.sub (labelMean_unit hL hg).integrable, fun n a => ?_⟩
    simp_rw [mul_comm (g _ - _)]
    exact h n a
  · intro h n a
    unfold recordMoment
    simp_rw [mul_comm ((M.rows n).law _ a)]
    exact h.zero n a

/-- A single experiment can have strictly positive prediction value
on every unresolved feature task while identifying no new feature. -/
theorem strict_of_separation (hr : M.Reveals ν L) (hL : Measurable L)
    (hg : UnitCost ν g) (hV : Measurable V) (hK : IsCompact K)
    (hs : ∀ᵐ w ∂ν, V w ∈ K) (hsep : (M.multipliers ν V).SeparatesPoints)
    (hl : Factors ν V L) (hf : Factors ν V g) :
    M.fullRisk ν g < labelRisk ν L g ↔ ¬ Factors ν L g := by
  constructor
  · intro h h'
    rw [(labelRisk_zero hL hg).mpr h'] at h
    exact (M.fullRisk_nonneg ν g).not_gt h
  intro hn
  refine lt_of_le_of_ne (hr.fullRisk_le hL hg) fun he => hn ?_
  have hh := (M.sameRisk_iff_zeroMoments hr hL hg).mp he
  have hz := hh.ae_zero (hg.abs_le (labelMean_unit hL hg)) hV hK hs hsep
    (hf.sub (hl.trans (labelMean_factors ν L g)))
  obtain ⟨r, hm, hr⟩ := labelMean_factors ν L g
  exact ⟨r, hm, EventuallyEq.trans (hz.mono fun _ h => sub_eq_zero.mp h) hr⟩

end Rati.SLT.BinaryEvidence.HistoryModel
