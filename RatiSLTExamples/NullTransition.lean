/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullScales

/-! # Two thresholds for the effect of a latent model

The tested quantity is one minus the ratio of baseline cost to the
new cost. On records the odds threshold is 1/t. Taking the means
before forming the ratio moves the threshold to log(t)/t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {R : ℕ → ℝ} {Z : ℕ → Ω → ℝ}

/-- Change in model-averaged posterior risk on this record. -/
def effect (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ρ : ℝ) (ω : Ω) :=
  ModelEffect.change (baseCost r D Xs n ω) (assessment r D Xs n ρ ω)

/-- Change in the two mean risks, each evaluated at the true atom. -/
def meanEffect (P : Measure Ω) (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool)
    (n : ℕ) (ρ : ℝ) :=
  ModelEffect.change (∫ ω, baseCost r D Xs n ω ∂P) (∫ ω, assessment r D Xs n ρ ω ∂P)

theorem record_transition (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hz : ∀ᶠ z in highProbability P atTop, 0 ≤ Z z.1 z.2) :
    ModelEffect.Transition (highProbability P atTop)
      (fun z => effect r D Xs z.1 (Z z.1 z.2) z.2)
      (fun z => Z z.1 z.2 * scale D z.1) := by
  have hh : ∀ᶠ z in highProbability P atTop, ModelEffect.Bounds (baseCost r D Xs z.1 z.2)
      (assessment r D Xs z.1 (Z z.1 z.2) z.2) (mass r D Xs z.1 z.2) (Z z.1 z.2)
      (ceiling (scale D z.1)) := by
    filter_upwards [hz, (ht.comp (highProbability.fst P _)).eventually
      (eventually_ge_atTop 1)] with z hρ he
    exact bounds hr (hd _) he hρ Xs _
  have hu := scale_atTop_iff.mpr ht
  have h := ModelEffect.random_transition (x := fun n ω => assessment r D Xs n (Z n ω) ω)
    (ρ := Z) (u := fun n => ceiling (scale D n)) hh
    ((hu.eventually (eventually_gt_atTop 0)).mono fun _ hn => inv_pos.mpr hn)
    (record_order hiid hr hd) (ceiling_negligible.1.comp hu)
  exact h.congr EventuallyEq.rfl (Eventually.of_forall fun _ => div_inv_eq_mul _ _)

theorem mean_transition (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) :
    ModelEffect.Transition atTop (fun n => meanEffect P r D Xs n (R n))
      (fun n => R n * scale D n / Real.log (scale D n)) := by
  have hh : ∀ᶠ n in atTop, ModelEffect.Bounds (∫ ω, baseCost r D Xs n ω ∂P)
      (∫ ω, assessment r D Xs n (R n) ω ∂P) (∫ ω, mass r D Xs n ω ∂P) (R n)
      (ceiling (scale D n)) := by
    filter_upwards [hR, ht.eventually (eventually_ge_atTop 1)] with n hρ he
    exact mean_bounds hiid hr (hd n) he hρ
  have hu := scale_atTop_iff.mpr ht
  have hv : ∀ᶠ n in atTop, 0 < meanScale (scale D n) :=
    (hu.eventually (eventually_gt_atTop 1)).mono fun _ hn =>
      div_pos (Real.log_pos hn) (zero_lt_one.trans hn)
  have h := ModelEffect.deterministic_transition hh hv (mean_order hiid hr hd)
    (ceiling_negligible.2.comp hu)
  exact h.congr EventuallyEq.rfl (Eventually.of_forall fun _ => div_div_eq_mul_div _ _ _)

theorem record_iff (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hR : ∀ᶠ n in atTop, 0 ≤ R n) :
    let E := fun n => effect r D Xs n (R n)
    let Q := fun n => R n * scale D n
    (TendstoInMeasure P E atTop (fun _ => 0) ↔ Tendsto Q atTop (𝓝 0)) ∧
    (TendstoInMeasure P E atTop (fun _ => 1) ↔ Tendsto Q atTop atTop) := by
  have h := record_transition (Z := fun n _ => R n) hiid hr hd ht
    ((highProbability.fst P _).eventually hR)
  intro E Q
  rw [highProbability.constant, highProbability.constant]
  have h₀ := (highProbability.deterministic (f := Q) (P := P) (L := atTop)
    (l := 𝓝 0))
  have h₁ := (highProbability.deterministic (f := Q) (P := P) (L := atTop)
    (l := atTop))
  exact ⟨h.zero.trans h₀, h.one.trans h₁⟩

end Rati.SLT.DiscountProbe.Atom
