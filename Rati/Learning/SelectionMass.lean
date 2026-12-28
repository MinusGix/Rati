/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelectionBudget
import Rati.Learning.SelectionLimit
import Rati.Learning.ScaleCurve

/-! # Sampling mean of the posterior probability

The reciprocal of the sampling mean is a calibration scale.
Weak convergence of the positive evidence suffices.
-/

noncomputable section
namespace Rati.Learning.Selection
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {H : Ω → ℝ} {a : ℝ}

def selectionMass (P : Measure Ω) (H : Ω → ℝ) (a : ℝ) :=
  ∫ ω, share a (H ω) ∂P

theorem selectionMass_pos (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (ha : 0 ≤ a) :
    0 < selectionMass P H a :=
  (weight hm hp (integrable_const (μ := P) (0 : ℝ)) ha).pos

theorem selectionMass_strict (hm : Measurable H) (hp : ∀ ω, 0 < H ω) :
    StrictAntiOn (selectionMass P H) (Ici 0) := by
  intro a ha b hb hab
  have h (ω) : 0 < share a (H ω) - share b (H ω) :=
    sub_pos.mpr (share_strict (hp ω) ha hb hab)
  have hi := (weight hm hp (integrable_const (μ := P) (0 : ℝ)) ha).weight
  have hj := (weight hm hp (integrable_const (μ := P) (0 : ℝ)) hb).weight
  rw [selectionMass, selectionMass, ← sub_pos, ← integral_sub hi hj,
    integral_pos_iff_support_of_nonneg (fun ω => (h ω).le) (hi.sub hj),
    show Function.support (fun ω => share a (H ω) - share b (H ω)) = univ from
      eq_univ_of_forall fun ω => (h ω).ne', measure_univ]
  exact zero_lt_one

theorem selectionMass_continuous (hm : Measurable H) (hp : ∀ ω, 0 < H ω) :
    ContinuousOn (selectionMass P H) (Ici 0) := by
  refine continuousOn_of_dominated (F := fun a ω => share a (H ω))
    (fun _ ha => (weight hm hp (integrable_const (μ := P) (0 : ℝ)) ha).weight.aestronglyMeasurable)
    (fun _ ha => ae_of_all _ fun ω => ?_) (integrable_const 1)
    (ae_of_all _ fun ω => share_continuous (hp ω))
  rw [Real.norm_eq_abs, abs_of_pos (share_mem ha (hp ω)).1]
  exact (share_mem ha (hp ω)).2

theorem selectionMass_top (hm : Measurable H) (hp : ∀ ω, 0 < H ω) :
    Tendsto (selectionMass P H) atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, (eventually_ge_atTop 0).mono
    fun _ ha => selectionMass_pos hm hp ha⟩
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
    ((eventually_ge_atTop 0).mono fun _ ha =>
      (weight hm hp (integrable_const (μ := P) (0 : ℝ)) ha).weight.aestronglyMeasurable)
    ((eventually_ge_atTop 0).mono fun _ ha => ae_of_all _ fun ω => ?_)
    (integrable_const _) (ae_of_all _ fun ω => share_tendsto (H ω))
  rw [Real.norm_eq_abs, abs_of_pos (share_mem ha (hp ω)).1]
  exact (share_mem ha (hp ω)).2

variable {ι : Type*} {L : Filter ι}
  {Ω' : ι → Type*} [∀ i, MeasurableSpace (Ω' i)] {Q : (i : ι) → Measure (Ω' i)}
  [∀ i, IsProbabilityMeasure (Q i)] {E : (i : ι) → Ω' i → ℝ}

theorem selectionMass_curve (h : TendstoInDistribution E L H Q P)
    (hm : Measurable H) (hp : ∀ ω, 0 < H ω) (he : ∀ i, Measurable (E i))
    (hi : ∀ i ω, 0 < E i ω) :
    ScaleCurve L (fun i a => (selectionMass (Q i) (E i) a)⁻¹)
      (fun a => (selectionMass P H a)⁻¹) := by
  have hn (a : ℝ) (ha : 0 ≤ a) := selectionMass_pos (P := P) hm hp ha
  refine ⟨?_, fun i => inv_pos.mpr (selectionMass_pos (he i) (hi i) le_rfl),
    fun a ha => (share_limit h hp hi ha).inv₀ (hn a ha).ne', ?_,
    inv_pos.mpr (hn _ le_rfl), (selectionMass_continuous hm hp).inv₀ fun _ ha => (hn _ ha).ne',
    (selectionMass_top hm hp).inv_tendsto_nhdsGT_zero⟩
  · intro i a ha b hb hab
    exact (inv_le_inv₀ (selectionMass_pos (he i) (hi i) ha)
      (selectionMass_pos (he i) (hi i) hb)).mpr
      ((selectionMass_strict (he i) (hi i)).antitoneOn ha hb hab)
  intro a ha b hb hab
  exact (inv_lt_inv₀ (hn a ha) (hn b hb)).mpr (selectionMass_strict hm hp ha hb hab)

end Rati.Learning.Selection
