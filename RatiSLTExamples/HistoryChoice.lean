/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryModels

/-!
# Model selection along a fair history

On a single event of probability one, all speed laws supported on
[0, 1 / 2] favor the latent model eventually at any fixed positive
prior odds. The law can even be reweighted using the history. The
averaged reward cost is asymptotic to the latent cost on each path.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter BinaryEvidence SingularLearningTheory
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool}

theorem ae_model_choice (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P) :
    ∀ᵐ ω ∂P, ∀ ν : ℕ → Measure ℝ, (∀ n, IsProbabilityMeasure (ν n)) →
      (∀ n, ∀ᵐ α ∂ν n, α ∈ speeds) →
      Tendsto (fun n => bayesFactor (ν n) n (history X n ω)) atTop atTop ∧
      Tendsto (fun n => bayesFactor (ν n) n (history X n ω) *
        fullLatent (ν n) n (history X n ω)) atTop (𝓝 (1 / 2)) ∧
      ∀ ρ : ℝ, 0 < ρ →
        Tendsto (fun n => modelProb (ν n) ρ n (history X n ω)) atTop (𝓝 0) ∧
        Tendsto (fun n => averaged (ν n) ρ n (history X n ω) /
          fullLatent (ν n) n (history X n ω)) atTop (𝓝 1) := by
  filter_upwards [ae_zero hiid] with ω h
  intro ν hν hs
  let a := fun n => history X n ω
  let D := fun n => fullDirect (ν n) n (a n)
  let L := fun n => fullLatent (ν n) n (a n)
  let K := fun n => bayesFactor (ν n) n (a n)
  have ht := h ν (fun _ => inferInstance)
  have hd : Tendsto D atTop (𝓝 0) := by
    exact ht.1.congr' (Eventually.of_forall fun n =>
      (jointCost_eq (hs n) isCompact_Icc.measure_lt_top.ne measurable_id
        square_integrable (a n)).symm)
  have hl : Tendsto L atTop (𝓝 0) := by
    exact ht.2.congr' (Eventually.of_forall fun n =>
      (jointCost_eq (f := fun w : ProbeRates.W => w 0 * w 1) (hs n)
        box_finite (by fun_prop) box_integrable (a n)).symm)
  have hid (n : ℕ) : 2 * K n * L n = 1 - D n := model_identity (hs n) _
  have hp (n : ℕ) : 0 < L n := (normal_costs (hs n) (a n)).2.2.1
  have hkl : Tendsto (fun n => K n * L n) atTop (𝓝 (1 / 2)) := by
    have he := (tendsto_const_nhds (x := 1) |>.sub hd).div_const 2
    rw [sub_zero] at he
    exact he.congr' (Eventually.of_forall fun n => by linarith only [hid n])
  have hi : Tendsto L atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hl, Eventually.of_forall hp⟩
  have hk : Tendsto K atTop atTop := by
    refine (hkl.pos_mul_atTop (by norm_num) (tendsto_inv_nhdsGT_zero.comp hi)).congr' ?_
    exact Eventually.of_forall fun n => mul_inv_cancel_right₀ (hp n).ne' _
  refine ⟨hk, hkl, ?_⟩
  intro ρ hρ
  have hr := tendsto_const_nhds (x := ρ) (f := atTop (α := ℕ))
  have hone := tendsto_const_nhds (x := (1 : ℝ)) (f := atTop (α := ℕ))
  constructor
  · exact (hone.div_atTop (tendsto_atTop_mono
      (fun _ => le_add_of_nonneg_left zero_le_one) (hr.pos_mul_atTop hρ hk))).congr'
      (Eventually.of_forall fun n => (probability_formula (hs n) ρ _).symm)
  have he := (hd.add ((hr.div_const 2).mul (hone.sub hd))).div
    (hl.add (hr.mul hkl)) (by positivity)
  rw [zero_add, zero_add, sub_zero, mul_one, ← mul_div_assoc, mul_one,
    div_self (by positivity : ρ / 2 ≠ 0)] at he
  refine he.congr' (Eventually.of_forall fun n => ?_)
  dsimp only [Pi.div_apply]
  rw [averaging_formula (hs n), probability_formula (hs n)]
  change (D n + ρ / 2 * (1 - D n)) / (L n + ρ * (K n * L n)) =
    1 / (1 + ρ * K n) * (D n + ρ / 2 * (1 - D n)) / L n
  rw [show L n + ρ * (K n * L n) = (1 + ρ * K n) * L n by ring,
    ← div_div, one_div, inv_mul_eq_div]

end Rati.SLT.DiscountProbe.Ages
