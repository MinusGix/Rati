/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConcentrationBands
import RatiSLT.SignMixture

/-! # Prescribing the positive sign probability inside each band

Assign the signs once, before the experiment. For every controlled
record in a given clock window, the posterior sign probability then
differs from the corresponding target by at most the posterior mass
outside that band.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r a b c ε : ℝ}

variable {W : ℕ → ℝ → ℝ}
variable {p : ℕ → ℝ} {P : SignRule} {j k : ℕ} {x : ℝ}

namespace ConcentrationBands
variable (B : ConcentrationBands μ W)

def band (j : ℕ) := {x : ℝ | |x| ∈ Ioc (B.radius j) (B.radius (j + 1))}

theorem measurable_band (j : ℕ) : MeasurableSet (B.band j) :=
  measurable_id'.abs measurableSet_Ioc

theorem unique_band (hx : x ∈ B.band j) (hy : x ∈ B.band k) : j = k := by
  rcases lt_trichotomy j k with h | he | h
  · exact (hy.1.not_ge (hx.2.trans (B.increasing.monotone h))).elim
  · exact he
  exact (hx.1.not_ge (hy.2.trans (B.increasing.monotone h))).elim

def assigns (P : SignRule) (p : ℕ → ℝ) :=
  ∀ j, ∀ x ∈ B.band j, P.chance x = p j

/-- The old sign is retained below the first band. -/
theorem assign (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) :
    ∃ P : SignRule, B.assigns P p ∧
      ∀ x, x ∉ ⋃ j, B.band j → P.chance x = (if 0 ≤ x then 1 else 0) := by
  classical
  let f := fun j => (B.band j).indicator (fun _ => p j)
  let g := fun x => ⨆ j, f j x
  have hg : Measurable g := Measurable.iSup fun j =>
    measurable_const.indicator (B.measurable_band j)
  have hf (j : ℕ) (x : ℝ) : f j x ∈ Icc (0 : ℝ) 1 := by
    by_cases hx : x ∈ B.band j
    · simpa only [f, indicator_of_mem hx] using hp j
    simp [f, hx]
  have hb (x : ℝ) : BddAbove (range fun j => f j x) :=
    ⟨1, forall_mem_range.mpr fun j => (hf j x).2⟩
  let h := fun x => if x ∈ ⋃ j, B.band j then g x else (if 0 ≤ x then (1 : ℝ) else 0)
  have hm : Measurable h :=
    Measurable.ite (MeasurableSet.iUnion B.measurable_band) hg
      (Measurable.ite measurableSet_Ici measurable_const measurable_const)
  have hu (x : ℝ) : h x ∈ Icc (0 : ℝ) 1 := by
    unfold h
    split
    · exact ⟨(hf 0 x).1.trans (le_ciSup (hb x) 0), ciSup_le fun j => (hf j x).2⟩
    split <;> simp
  refine ⟨⟨h, hm, hu⟩, ?_, fun x hx => ite_eq_right hx⟩
  intro j x hx
  change h x = p j
  rw [show h x = g x from ite_eq_left (mem_iUnion.mpr ⟨j, hx⟩)]
  refine le_antisymm (ciSup_le fun k => ?_) ?_
  · by_cases he : x ∈ B.band k
    · rw [B.unique_band he hx]
      exact (indicator_of_mem hx (fun _ => p j)).le
    simpa only [f, indicator_of_notMem he] using (hp j).1
  exact (indicator_of_mem hx (fun _ => p j)).ge.trans (le_ciSup (hb x) j)

variable {B} [IsFiniteMeasure μ]

theorem chance_bound (hμ : μ ProductModel.unitInterval ≠ 0)
    (hc : c ∈ Icc (0 : ℝ) 1) (he : 0 ≤ ε)
    (hf : ∀ x, |x| ∈ Ioc a b → |P.chance x - c| ≤ ε)
    (z : ControlledRecord (priorRadius μ)) :
    |posteriorMean μ ProductModel.unitInterval P.chance z.density - c| ≤
      ε + (z.mass μ {x | |x| ≤ a} + z.mass μ (outside b)) := by
  let ν := μ.restrict ProductModel.unitInterval
  let A := {x : ℝ | |x| ≤ a}
  let C := outside b
  have ha : MeasurableSet A := measurableSet_le measurable_id'.abs measurable_const
  have hb : MeasurableSet C := outside_measurable _
  have hi : Integrable z.density ν := z.continuous.integrableOn_Icc
  have hu := P.integrable_mul hi
  have hv := hi.const_mul c
  have hd := z.evidence hμ
  have hh (x : ℝ) : |P.chance x * z.density x - c * z.density x| ≤
      ε * z.density x + (A.indicator z.density x + C.indicator z.density x) := by
    have h₀ : |P.chance x - c| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith only [(P.unit x).1, (P.unit x).2, hc.1, hc.2]
    rw [← sub_mul, abs_mul, abs_of_pos (z.positive x)]
    have hl := mul_le_of_le_one_left (z.positive x).le h₀
    have hk := mul_nonneg he (z.positive x).le
    by_cases h₁ : x ∈ A
    · rw [indicator_of_mem h₁]
      exact hl.trans (le_add_of_nonneg_of_le hk (le_add_of_nonneg_right
        (indicator_nonneg (fun y _ => (z.positive y).le) x)))
    rw [indicator_of_notMem h₁, zero_add]
    by_cases h₂ : x ∈ C
    · rw [indicator_of_mem h₂]
      exact le_add_of_nonneg_of_le hk hl
    rw [indicator_of_notMem h₂, add_zero]
    exact mul_le_mul_of_nonneg_right (hf x ⟨lt_of_not_ge h₁, le_of_not_gt h₂⟩)
      (z.positive x).le
  have hi' : Integrable (fun x => A.indicator z.density x + C.indicator z.density x) ν :=
    (hi.indicator ha).add (hi.indicator hb)
  have ht := (integral_error_abs hu hv).trans
    (integral_mono (hu.sub hv).abs ((hi.const_mul ε).add hi') hh)
  simp only [Pi.add_apply] at ht
  rw [integral_add (hi.const_mul ε) hi',
    integral_add (hi.indicator ha) (hi.indicator hb), integral_const_mul,
    integral_const_mul, integral_indicator ha, integral_indicator hb] at ht
  rw [ControlledRecord.mass, ControlledRecord.mass, ← add_div, posteriorMean,
    div_sub' hd.ne', mul_comm _ c, abs_div, abs_of_pos hd, div_le_iff₀ hd,
    add_mul, div_mul_cancel₀ _ hd.ne']
  exact ht

theorem window_error (hμ : μ ProductModel.unitInterval ≠ 0)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hf : B.assigns P p)
    {z : ControlledRecord (priorRadius μ)} (hz : z.clock ∈ B.window j) :
    |posteriorMean μ ProductModel.unitInterval P.chance z.density - p j| < bandError j := by
  have ht := chance_bound (P := P) (a := B.radius j) (b := B.radius (j + 1)) hμ
    (hp j) le_rfl (fun x hx => by rw [hf j x hx, sub_self, abs_zero]) z
  rw [zero_add] at ht
  exact ht.trans_lt (B.small j z hz)

/-- Between successive windows only the two neighboring bands matter. -/
theorem adjacent_error (hμ : μ ProductModel.unitInterval ≠ 0)
    (hp : ∀ j, p j ∈ Icc (0 : ℝ) 1) (hf : B.assigns P p)
    {z : ControlledRecord (priorRadius μ)}
    (hl : B.start j ≤ z.clock) (hu : z.clock ≤ windowEnd W (j + 1) (B.start (j + 1))) :
    |posteriorMean μ ProductModel.unitInterval P.chance z.density - p j| <
      |p (j + 1) - p j| + (bandError j / 2 + bandError (j + 1) / 2) := by
  refine lt_of_le_of_lt (chance_bound hμ (hp j) (abs_nonneg _) ?_ z)
    (add_lt_add_right (add_lt_add (B.low j z hl) (B.high (j + 1) z hu)) _)
  intro x hx
  rcases le_or_gt |x| (B.radius (j + 1)) with he | he
  · rw [hf j x ⟨hx.1, he⟩, sub_self, abs_zero]
    exact abs_nonneg _
  rw [hf (j + 1) x ⟨he, hx.2⟩]

end ConcentrationBands
end Rati.SLT.DiscountProbe
