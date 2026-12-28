/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionMean
import RatiSLT.RareEvents

/-!
# When atypical samples carry the mean

The typical scale divided by the mean scale splits into two nonnegative
terms. One measures the remaining information at the edge of the prior,
the other the relative growth of the two information scales. This gives
a necessary and sufficient condition, including slopes near the boundary.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Filter Asymptotics MeasureTheory BinaryRegression ShiftedQuadratic
open scoped Topology

variable {ι : Type*} [Fintype ι] (D : Intervention ι)

/-- Fraction of minimum information accounted for by regularization
and the distance of the unconstrained optimum outside the bias prior. -/
def boundaryShare := (2 + D.biasScale * excess D.slope ^ 2) / D.zeroScale

theorem boundaryShare_pos : 0 < D.boundaryShare := by
  have := D.biasScale_pos
  exact div_pos (by positivity) D.zeroScale_pos

theorem relative_rate :
    D.zeroRate / D.meanRate = D.boundaryShare + D.inflation⁻¹ := by
  have hd := D.zeroScale_pos
  have hw := D.width_pos
  have hi := D.inflation_pos
  change (D.zeroScale * D.width)⁻¹ / (D.meanScale * D.width)⁻¹ = _
  rw [inv_div_inv, mul_div_mul_right _ _ hw.ne', meanScale, minimum, meanBase, boundaryShare]
  field_simp
  ring

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] (Q : ∀ n, Intervention (I n))

theorem inflation_tendsto_iff :
    Tendsto (fun n => (Q n).inflation) atTop atTop ↔
    Tendsto (fun n => (Q n).biasScale / (Q n).zeroScale) atTop atTop := by
  constructor
  · intro h
    have ht := (Real.tendsto_exp_atTop.comp h).atTop_div_const
      (by norm_num : (0 : ℝ) < 8)
    have hw : Tendsto (fun n => (Q n).width) atTop atTop := by
      simpa only [Function.comp_apply, exp_inflation, mul_div_cancel_left₀ _ (by norm_num :
        (8 : ℝ) ≠ 0)] using ht
    have he := tendsto_atTop_add_const_left _ (-2) (Real.tendsto_exp_atTop.comp hw)
    refine he.congr' (Eventually.of_forall fun n => ?_)
    have := (Q n).biasScale_pos
    have := (Q n).zeroScale_pos
    rw [Function.comp_apply, width, Real.exp_log (by positivity)]
    ring
  · intro h
    have hw := Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ 2 h)
    exact Real.tendsto_log_atTop.comp (hw.const_mul_atTop (by norm_num : (0 : ℝ) < 8))

/-- Simultaneous divergence of relative loading information and
vanishing of the regularization and boundary share. -/
def Gap : Prop :=
  Tendsto (fun n => (Q n).biasScale / (Q n).zeroScale) atTop atTop ∧
  Tendsto (fun n => (Q n).boundaryShare) atTop (𝓝 0)

theorem relative_rate_tendsto_iff :
    Tendsto (fun n => (Q n).zeroRate / (Q n).meanRate) atTop (𝓝 0) ↔ Gap Q := by
  simp_rw [relative_rate]
  constructor
  · intro h
    have hi : Tendsto (fun n => (Q n).inflation⁻¹) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
        (fun n => (inv_pos.mpr (Q n).inflation_pos).le)
        (fun n => le_add_of_nonneg_left (Q n).boundaryShare_pos.le)
    have ht := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hi
        (Eventually.of_forall fun n => inv_pos.mpr (Q n).inflation_pos))
    refine ⟨(inflation_tendsto_iff Q).mp (by simpa only [Function.comp_def, inv_inv] using ht), ?_⟩
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
      (fun n => (Q n).boundaryShare_pos.le)
      (fun n => le_add_of_nonneg_right (inv_pos.mpr (Q n).inflation_pos).le)
  · rintro ⟨h, h'⟩
    simpa using h'.add ((inflation_tendsto_iff Q).mpr h).inv_tendsto_atTop

variable [DecidableEq ι] [∀ n, DecidableEq (I n)]

theorem expectedCost_pos : 0 < D.expectedCost := by
  obtain ⟨l, hl, he⟩ := expectedCost_lower
  exact (mul_pos hl D.meanRate_pos).trans_le (he D)

theorem expectedCost_order :
    (fun n => (Q n).expectedCost) =Θ[atTop] (fun n => (Q n).meanRate) := by
  obtain ⟨l, hl, u, _, he⟩ := expectedCost_sharp
  constructor
  · refine isBigO_iff.mpr ⟨u, Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Q n).expectedCost_pos,
      abs_of_pos (Q n).meanRate_pos]
    exact (he (Q n)).2
  · refine isBigO_iff.mpr ⟨l⁻¹, Eventually.of_forall fun n => ?_⟩
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Q n).expectedCost_pos,
      abs_of_pos (Q n).meanRate_pos, ← div_eq_inv_mul, le_div_iff₀' hl]
    exact (he (Q n)).1

theorem zeroRate_div_expectedCost_iff :
    Tendsto (fun n => (Q n).zeroRate / (Q n).expectedCost) atTop (𝓝 0) ↔ Gap Q :=
  ((isTheta_refl (fun n => (Q n).zeroRate) atTop).div (expectedCost_order Q)).tendsto_zero_iff.trans
    (relative_rate_tendsto_iff Q)

theorem mean_gap_iff :
    Tendsto (fun n => (Q n).expectedCost / (Q n).zeroRate) atTop atTop ↔ Gap Q := by
  rw [← zeroRate_div_expectedCost_iff]
  constructor
  · intro h
    simpa only [Pi.inv_def, inv_div] using h.inv_tendsto_atTop
  · intro h
    have ht := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h
        (Eventually.of_forall fun n => div_pos (Q n).zeroRate_pos (Q n).expectedCost_pos))
    simpa only [Function.comp_def, inv_div] using ht

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ∀ n, I n → Ω → Bool}

theorem cost_div_expectedCost_iff (h : ∀ n, IsProbeSample P 0 0 (X n)) :
    TendstoInMeasure P
      (fun n ω => (Q n).cost (fun i => X n i ω) / (Q n).expectedCost) atTop (fun _ => 0) ↔
      Gap Q := by
  have ht := (cost_rate Q h).div (fun n => (Q n).expectedCost_pos)
  exact (ht.tendstoInMeasure_zero_iff (Eventually.of_forall fun n =>
    (div_pos (Q n).zeroRate_pos (Q n).expectedCost_pos).le)).trans
      (zeroRate_div_expectedCost_iff Q)

/-- A vanishing fraction of records carries asymptotically all the
frequentist mean. No independence between different rows is assumed. -/
theorem rare_records (h : ∀ n, IsProbeSample P 0 0 (X n)) (hg : Gap Q) :
    let Y := fun n ω => (Q n).cost (fun i => X n i ω)
    let E := fun n => {ω | Real.sqrt ((Q n).zeroRate * (Q n).expectedCost) ≤ Y n ω}
    Tendsto (fun n => P.real (E n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (∫ ω in E n, Y n ω ∂P) / (Q n).expectedCost) atTop (𝓝 1) := by
  refine (cost_rate Q h).rare_events (fun n => (Q n).zeroRate_pos)
    (fun n => (Q n).expectedCost_pos)
    (fun n => (measurable_of_finite (Q n).cost).comp (h n).joint_law.measurable)
    (fun n _ => ((Q n).cost_mem _).1) ?_ ((zeroRate_div_expectedCost_iff Q).mpr hg)
  intro n
  have heq : probeChannel (0 : I n → ℝ) 0 = law 0 := by
    ext x; simp [probeChannel_apply, likelihood, law]
  rw [(h n).integral_joint (Q n).cost, heq, expectedCost]

end Rati.SLT.DiscountProbe.Intervention
