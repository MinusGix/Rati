/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ActionLearning
import RatiSLT.PopulationMean

/-! # A finite prior witnessing failure of action learning

If no action works on an entire feature fiber, pick one truth
there against each action. Equal weight on the resulting list
suffices to witness a strictly positive decision risk for all time.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B I : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}
    {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : ∀ i, LawFamily W (A i)}
    {f : I → W → ℝ}

/-- Draw a uniform index, then use the corresponding prior. -/
def averagePrior (ρ : B → ProbabilityMeasure W) : ProbabilityMeasure W :=
  ⟨(Fintype.card B : ℝ≥0∞)⁻¹ • ∑ b, (ρ b : Measure W), ⟨by
    rw [smul_apply, smul_eq_mul, sum_apply]
    simp only [measure_univ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero) (by simp)⟩⟩

theorem averagePrior_null {ρ : B → ProbabilityMeasure W} {s : Set W} :
    (averagePrior ρ : Measure W) s = 0 ↔ ∀ b, (ρ b : Measure W) s = 0 := by
  change ((Fintype.card B : ℝ≥0∞)⁻¹ • ∑ a, (ρ a : Measure W)) s = 0 ↔ _
  rw [smul_apply, smul_eq_mul, sum_apply, mul_eq_zero,
    or_iff_right (ENNReal.inv_ne_zero.mpr (by simp)), Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => zero_le)]
  simp

theorem averagePrior_diffuse {ρ : B → ProbabilityMeasure W}
    (hd : ∀ b, NullSingletonClass (ρ b : Measure W)) :
    NullSingletonClass (averagePrior ρ : Measure W) :=
  ⟨fun w => averagePrior_null.mpr fun b => @measure_singleton W _ _ (hd b) w⟩

/-- Equal weights with repetitions allowed. -/
def listPrior (y : B → W) : ProbabilityMeasure W :=
  averagePrior fun b => ⟨Measure.dirac (y b), inferInstance⟩

theorem listPrior_full {y : B → W} {s : Set W} (hs : MeasurableSet s)
    (h : (listPrior y : Measure W) sᶜ = 0) (b : B) : y b ∈ s := by
  have ha : Measure.dirac (y b) sᶜ = 0 := averagePrior_null.mp h b
  by_contra hn
  simp [Measure.dirac_apply' _ hs.compl, hn] at ha

theorem listPrior_integral [MeasurableSingletonClass W] (y : B → W) (g : W → ℝ) :
    ∫ w, g w ∂(listPrior y : Measure W) = (Fintype.card B : ℝ)⁻¹ * ∑ a, g (y a) := by
  change (∫ w, g w ∂((Fintype.card B : ℝ≥0∞)⁻¹ • ∑ a, Measure.dirac (y a))) = _
  rw [integral_smul_measure, integral_finsetSum_measure (fun _ _ => integrable_dirac (by simp))]
  simp

omit [Fintype B] [Nonempty B] in
theorem common_action_ae (h : CommonActionOn f L univ) (π : Measure W) :
    AECommonAction π f L := ⟨univ, MeasurableSet.univ, by simp, h⟩

theorem common_action_lists :
    (∀ y : B → W, AECommonAction (listPrior y : Measure W) f L) ↔
      CommonActionOn f L univ := by
  refine ⟨fun h x _ => ?_, fun h _ => common_action_ae h _⟩
  by_contra! hn
  choose y _ hf hl using hn
  obtain ⟨s, hs, hz, hc⟩ := h y
  have hy := listPrior_full hs hz
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨a, ha⟩ := hc _ (hy b)
  exact hl a (ha _ (hy a) fun j => (hf b j).symm.trans (hf a j))

theorem action_witness (hl : BoundedLoss L) (ht : Transfers (fun i => (P i).law) f)
    (hn : ¬ CommonActionOn f L univ) :
    ∃ y : B → W, ∃ c > 0, ∀ n, c ≤ (P n).optimalRisk (listPrior y : Measure W) L := by
  obtain ⟨y, hy⟩ := not_forall.mp (mt common_action_lists.mp hn)
  exact ⟨y, optimalRisk_floor hl ht hy⟩

/-- At completely indistinguishable truths with equal total
loss for each action, even the exact finite-sample risk is fixed. -/
theorem constant_list_risk [MeasurableSingletonClass W] {Y : Type*} [Fintype Y]
    (Q : LawFamily W Y) {y : B → W} {p : ProbDist Y ℝ} {c : ℝ}
    (hq : ∀ a, Q.law (y a) = p) (hl : ∀ b, ∑ a, L (y a) b = c) (d : Y → B) :
    Q.policyRisk (listPrior y : Measure W) L d = (Fintype.card B : ℝ)⁻¹ * c := by
  rw [policyRisk, listPrior_integral]
  simp only [hq, ProbDist.expect]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hl]
  rw [← Finset.sum_mul, p.sum_eq_one, one_mul]

end Rati.SLT.LawFamily
