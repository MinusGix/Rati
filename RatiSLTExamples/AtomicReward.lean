/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeSpikeRates
import RatiSLT.SpikeActions
import RatiSLTExamples.Vanishing

/-! # An explicit hypothesis of zero reward

The alternatives are uniform on the square. The point mass at the
origin makes both signals costless there. The second coordinate of
the atom is immaterial, including in the latent-mismatch model.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ α : ℝ}

/-- The atom has mass one and the alternatives have mass 4ρ. -/
def mixed (ρ : ℝ) : Measure W := Measure.dirac 0 + ENNReal.ofReal ρ • volume

def cost (f : W → ℝ) (ρ : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :=
  designCost (mixed ρ) box (fun w => w 0 ^ 2) f (D n) (fun i => Xs i ω)

abbrev known (ρ : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) :=
  cost (fun w => w 0) ρ D Xs

abbrev latent (ρ : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) :=
  cost (fun w => w 0 * w 1) ρ D Xs

def scale (D : Design) (n : ℕ) := 2 + strength (D n)

theorem scale_atTop_iff :
    Tendsto (scale D) atTop atTop ↔ Tendsto (fun n => strength (D n)) atTop atTop := by
  constructor
  · intro ht
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop (2 + b))] with n hn
    exact le_of_add_le_add_left hn
  · exact fun ht => tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) ht

private theorem zero_box : (0 : W) ∈ box := by
  intro i _
  norm_num

theorem square_mem (w : W) (hw : w ∈ box) : 0 ≤ w 0 ^ 2 ∧ w 0 ^ 2 ≤ 1 :=
  ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (abs_nonneg _) (abs_coord_le hw 0) 2⟩

omit [MeasurableSpace Ω] in
theorem cost_nonneg (f : W → ℝ) (ρ : ℝ) (D : Design) (Xs : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    0 ≤ cost f ρ D Xs n ω :=
  (posteriorMean_bounded box_measurable zero_le_one (fun w _ =>
    (likelihood_pos (D n) (fun i => Xs i ω) (f w)).le) square_mem).1

omit [IsProbabilityMeasure P] in
theorem cost_measurable (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (f : W → ℝ) (ρ : ℝ) (D : Design) (n : ℕ) :
    Measurable (cost f ρ D Xs n) :=
  (measurable_of_finite (designCost (mixed ρ) box (fun w => w 0 ^ 2) f (D n))).comp
    (fair_sample hiid D n).joint_law.measurable

private theorem square_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (hd : ∀ n i, |D n i| ≤ 1)
    (f : W → ℝ) (hf : Measurable f) (hf₀ : f 0 = 0) (hb : ∀ w ∈ box, |f w| ≤ 1)
    {m a : ℝ} (h : HasLLCExponentsOn (prior 0) box (fun w => f w ^ 2) (1 / 2) m)
    (h' : HasLLCExponentsOn (prior 2) box (fun w => f w ^ 2) a 1) :
    Spike.Rates P (cost f ρ D Xs) (scale D) a 1 := by
  rw [prior_zero] at h
  rw [prior_two] at h'
  have hμ : volume box ≠ ⊤ := prior_zero ▸ prior_finite (a := 0) le_rfl
  have hν : (ENNReal.ofReal ρ • (volume : Measure W)) box ≠ ⊤ := by
    rw [smul_apply, smul_eq_mul]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hμ
  refine probe_spike_rates (f := f) (u := 0) (by norm_num) (l := 1 / 2) (m := m) ?_ ?_
    (by norm_num) box_measurable hν hf hb zero_box hf₀ (by fun_prop) square_mem
    (by simp) hd (fair_sample hiid D)
  · simpa only [sub_zero] using Spike.scale_prior h hρ
  · simpa only [sub_zero, weightedPrior, withDensity_smul_measure] using Spike.scale_prior h' hρ

theorem known_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (hd : ∀ n i, |D n i| ≤ 1) :
    Spike.Rates P (known ρ D Xs) (scale D) (3 / 2) 1 := by
  refine square_rates hiid hρ hd (fun w => w 0) (by fun_prop) rfl
    (fun _ hw => abs_coord_le hw 0) (m := 1) ?_ ?_
  · simpa using xSq_exponents (a := 0) le_rfl
  · convert xSq_exponents (a := 2) (by norm_num) using 1
    norm_num

theorem latent_rates (hiid : IsIIDSample (choice 0).toPMF.toMeasure Xs P)
    (hρ : 0 < ρ) (hd : ∀ n i, |D n i| ≤ 1) :
    Spike.Rates P (latent ρ D Xs) (scale D) (1 / 2) 1 :=
  square_rates hiid hρ hd (fun w => w 0 * w 1) (by fun_prop) (by simp)
    (fun _ hw => abs_prod_le hw) (m := 2)
    (by simp only [mul_pow]; exact base_plain)
    (by simp only [mul_pow]; exact base_weighted)

end Rati.SLT.DiscountProbe.Atom
