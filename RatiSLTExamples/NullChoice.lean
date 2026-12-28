/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.NullBase
import RatiSLT.ModelEffectPhase

/-! # Choosing among three reward models

Compare the model averaging cost for odds r : 1 : ρ to its value
at ρ = 0. The baseline odds of the null relative to the direct model
stay fixed. The latent-to-direct odds may change with the horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {F : ℝ → ℝ}
  {n : ℕ}

def record (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  likelihood (D n) (fun i => Xs i ω)

def mass (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  ProductModel.slab r (record D Xs n ω)

def assessment (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ρ : ℝ) (ω : Ω) :=
  ProductModel.withNull r ρ (record D Xs n ω)

def baseCost (r : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) :=
  assessment r D Xs n 0

def ceiling (t : ℝ) := Real.log t / 2 + Real.exp (1 / 2)

theorem factor_ceiling (hd : ∀ i, |D n i| ≤ 1) (hn : 1 ≤ strength (D n))
    (a : Fin n → Bool) : ProductModel.factor (likelihood (D n) a) ≤ ceiling (scale D n) := by
  have hc := ProductModel.direct_pos (continuous_likelihood (D n) a) (likelihood_pos (D n) a)
  rw [ProductModel.factor, div_le_iff₀ hc]
  refine (ProductModel.probe_upper (hd) hn _).trans (mul_le_mul_of_nonneg_right ?_ hc.le)
  exact add_le_add (div_le_div_of_nonneg_right
    (Real.log_le_log (zero_lt_one.trans_le hn) (le_add_of_nonneg_left (by norm_num)))
      zero_le_two) le_rfl

omit [MeasurableSpace Ω] in
theorem bounds (hr : 0 < r) (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n))
    (hρ : 0 ≤ ρ) (Xs : ℕ → Ω → Bool) (ω : Ω) :
    ModelEffect.Bounds (baseCost r D Xs n ω) (assessment r D Xs n ρ ω)
      (mass r D Xs n ω) ρ (ceiling (scale D n)) := by
  have hc : Continuous (record D Xs n ω) := continuous_likelihood _ _
  have hp (x) : 0 < record D Xs n ω x := likelihood_pos _ _ _
  have hu : ProductModel.factor (record D Xs n ω) ≤ ceiling (scale D n) :=
    factor_ceiling hd ht _
  obtain ⟨hl, hh⟩ := ProductModel.withNull_bounds hc hp hr.le hρ hu
  exact ⟨ProductModel.withNull_pos hc hp hr.le le_rfl,
    ProductModel.withNull_pos hc hp hr.le hρ, (ProductModel.slab_mem hc hp hr.le).1,
    hρ, (ProductModel.factor_pos hc hp).le.trans hu, hl, hh⟩

omit [MeasurableSpace Ω] in
theorem base_div_mass (hr : 0 < r) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    baseCost r D Xs n ω / mass r D Xs n ω = knownCost D Xs n ω := by
  have hc : Continuous (record D Xs n ω) := continuous_likelihood _ _
  have hp (x) : 0 < record D Xs n ω x := likelihood_pos _ _ _
  rw [baseCost, assessment, mass, ProductModel.without_latent hc hp hr.le,
    mul_div_cancel_left₀ _ (ProductModel.slab_mem hc hp hr.le).1.ne', ← direct_square hc]
  rfl

private theorem weighted_alternative (q : ℝ) :
    weightedPrior (ENNReal.ofReal q • volume) alternative = ENNReal.ofReal q • volume := by
  rw [weightedPrior, withDensity_smul_measure]
  exact congrArg (fun μ : Measure W => ENNReal.ofReal q • μ) alternative_weight

private theorem slab_exponents {q : ℝ} (hq : 0 < q) :
    HasLLCExponentsOn (ENNReal.ofReal q • volume) box (fun w => (w 0 - 0) ^ 2) (1 / 2) 1 := by
  refine Spike.scale_prior ?_ hq
  simpa only [prior_zero, sub_zero, zero_add] using xSq_exponents (a := 0) le_rfl

private theorem alternative_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    {q : ℝ} (hq : 0 < q) (hd : ∀ n i, |D n i| ≤ 1) :
    Spike.Rates P (fun n ω => designCost (mixed q) box alternative (fun w => w 0)
      (D n) (fun i => Xs i ω)) (scale D) (1 / 2) 1 := by
  have hw : (0 : W) ∈ box := by intro i _; norm_num
  have hμ : volume box ≠ ⊤ := prior_zero ▸ prior_finite (a := 0) le_rfl
  have hν : (ENNReal.ofReal q • (volume : Measure W)) box ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  have h := slab_exponents hq
  refine probe_spike_rates (f := fun w : W => w 0) (u := 0) (by norm_num) h ?_ (by norm_num)
    box_measurable hν (by fun_prop) (fun _ hw => abs_coord_le hw 0) hw rfl
    alternative_measurable (fun w _ => alternative_mem w) (by simp [alternative])
    hd (fair_sample hiid D)
  rw [weighted_alternative]
  exact h

theorem mass_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1) :
    Spike.Rates P (mass r D Xs) (scale D) (1 / 2) 1 := by
  let q := (4 * r)⁻¹
  have hq : 0 < q := by unfold q; positivity
  have he : mass r D Xs = fun n ω =>
      designCost (mixed q) box alternative (fun w => w 0) (D n) (fun i => Xs i ω) := by
    funext n ω
    exact slab_eq (continuous_likelihood (D n) (fun i => Xs i ω)) hr
  rw [he]
  exact alternative_rates hiid hq hd

theorem base_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hr : 0 < r) (hd : ∀ n i, |D n i| ≤ 1) :
    Spike.Rates P (baseCost r D Xs) (scale D) (3 / 2) 1 := by
  have he : baseCost r D Xs = known (4 * r)⁻¹ D Xs := by
    funext n ω
    exact without_latent_eq (continuous_likelihood _ _) hr
  rw [he]
  exact known_rates hiid (by positivity) hd

end Rati.SLT.DiscountProbe.Atom
