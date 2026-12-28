/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MixtureOptimal
import RatiSLT.FiniteCentral

/-! # Mixture optimality and relative finite variance

The unit central condition is exactly the absence of a better partial
mixture. Given that condition, RFV for a finite alphabet is equivalent
to a uniform lower bound on the likelihood ratio on the data support.
The latter follows on a compact region with continuous probabilities
and support containment.
-/

noncomputable section
namespace Rati.SLT
open Rati.Learning SingularLearningTheory MeasureTheory Filter Set
open scoped Topology ENNReal

variable {X : Type*} [Fintype X] [MeasurableSpace X] [MeasurableSingletonClass X] {d : ℕ}
  {Q : ProbDist X ℝ} {w₀ : Fin d → ℝ} {M : (Fin d → ℝ) → ProbDist X ℝ}
  {S : Set (Fin d → ℝ)}

theorem centralCondition_iff_mixtureOptimal (h₀ : AbsCont Q (M w₀))
    (hsupp : ∀ w ∈ S, AbsCont Q (M w)) :
    CentralCondition Q.toPMF.toMeasure S (logDensityRatio (fun v => (M v).prob) w₀) 1 ↔
      ∀ w ∈ S, MixtureOptimal Q (M w₀) (M w) := by
  simp only [centralCondition_one_iff h₀ hsupp, MixtureOptimal.iff_expect_le h₀]

/-- Only likelihood ratios on outcomes with positive probability matter. -/
def RatioFloor (Q : ProbDist X ℝ) (M : (Fin d → ℝ) → ProbDist X ℝ)
    (w₀ : Fin d → ℝ) (S : Set (Fin d → ℝ)) : Prop :=
  ∃ ρ > (0 : ℝ), ρ ≤ 1 ∧ ∀ w ∈ S, ∀ x, Q x ≠ 0 → ρ * M w₀ x ≤ M w x

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem ratioFloor_of_pointwise
    (h : ∀ x, Q x ≠ 0 → ∃ ε > (0 : ℝ), ∀ w ∈ S, ε * M w₀ x ≤ M w x) :
    RatioFloor Q M w₀ S := by
  have he : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x, Q x ≠ 0 → ∀ w ∈ S, ε * M w₀ x ≤ M w x := by
    rw [eventually_all]
    intro x
    by_cases hx : Q x = 0
    · simp [hx]
    obtain ⟨r, hr, hu⟩ := h x hx
    filter_upwards [Ioo_mem_nhdsGT hr] with ε hε
    exact fun _ w hw => (mul_le_mul_of_nonneg_right hε.2.le ((M w₀).nonneg x)).trans (hu w hw)
  have h₁ : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨ε, hε, hu⟩ := (h₁.and he).exists
  exact ⟨ε, hε.1, hε.2.le, fun w hw x hx => hu x hx w hw⟩

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
theorem ratioFloor_compact (hS : IsCompact S) (hM : ∀ x, ContinuousOn (fun w => M w x) S)
    (hsupp : ∀ w ∈ S, AbsCont Q (M w)) (w₀ : Fin d → ℝ) : RatioFloor Q M w₀ S := by
  refine ratioFloor_of_pointwise fun x hx => ?_
  rcases S.eq_empty_or_nonempty with he | he
  · exact ⟨1, zero_lt_one, by simp [he]⟩
  obtain ⟨v, hv, hu⟩ := hS.exists_isMinOn he (hM x)
  have hp := (hsupp v hv).pos_of_pos (lt_of_le_of_ne (Q.nonneg x) hx.symm)
  exact ⟨M v x, hp, fun w hw => (mul_le_of_le_one_right hp.le ((M w₀).le_one x)).trans
    (hu hw)⟩

private theorem exp_remainder {x ρ : ℝ} (hρ : ρ ≤ 1) (h : ρ ≤ Real.exp (-x)) :
    ρ / 4 * x ^ 2 ≤ Real.exp (-x) - 1 + x := by
  let t := Real.exp (-x / 2)
  have ht : 0 < t := Real.exp_pos _
  have he : t ^ 2 = Real.exp (-x) := by
    unfold t
    rw [sq, ← Real.exp_add]
    ring_nf
  have hu : (t - 1) ^ 2 ≤ Real.exp (-x) - 1 + x := by
    have hl : -x / 2 + 1 ≤ t := Real.add_one_le_exp _
    nlinarith
  refine le_trans ?_ hu
  rcases le_total x 0 with hx | hx
  · have hl : -x / 2 + 1 ≤ t := Real.add_one_le_exp _
    nlinarith [mul_le_mul_of_nonneg_right hρ (sq_nonneg x),
      pow_le_pow_left₀ (by linarith : 0 ≤ -x / 2) (show -x / 2 ≤ t - 1 by linarith) 2]
  · have hid : t * Real.exp (x / 2) = 1 := by
      unfold t
      rw [← Real.exp_add, show -x / 2 + x / 2 = 0 by ring, Real.exp_zero]
    have hb : t * (x / 2) ≤ 1 - t := by
      linarith only [hid, mul_le_mul_of_nonneg_left (Real.add_one_le_exp (x / 2)) ht.le]
    have hu' := pow_le_pow_left₀ (by positivity) hb 2
    nlinarith only [hu', mul_le_mul_of_nonneg_right (h.trans_eq he.symm) (sq_nonneg x)]

omit [MeasurableSpace X] [MeasurableSingletonClass X] in
private theorem ratio_eq_exp (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    {w : Fin d → ℝ} (hw : w ∈ S) {x : X} (hx : Q x ≠ 0) :
    M w x / M w₀ x = Real.exp (-logDensityRatio (fun v => (M v).prob) w₀ x w) := by
  have hx' := lt_of_le_of_ne (Q.nonneg x) hx.symm
  rw [logDensityRatio, Real.exp_neg, Real.exp_log
    (div_pos (h₀.pos_of_pos hx') ((hsupp w hw).pos_of_pos hx')), inv_div]

theorem RatioFloor.rfv (h : RatioFloor Q M w₀ S) (h₀ : AbsCont Q (M w₀))
    (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hc : CentralCondition Q.toPMF.toMeasure S (logDensityRatio (fun v => (M v).prob) w₀) 1) :
    RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S := by
  obtain ⟨ρ, hρ, hρ', hu⟩ := h
  refine ⟨ρ / 4, by positivity, fun w hw => ⟨MemLp.of_discrete, ?_⟩⟩
  let f := fun x => logDensityRatio (fun v => (M v).prob) w₀ x w
  have hm : ∀ᵐ x ∂Q.toPMF.toMeasure, ρ / 4 * f x ^ 2 ≤ Real.exp (-f x) - 1 + f x := by
    filter_upwards [ae_support Q] with x hx
    refine exp_remainder hρ' ?_
    rw [← ratio_eq_exp h₀ hsupp hw hx, le_div_iff₀
      (h₀.pos_of_pos (lt_of_le_of_ne (Q.nonneg _) hx.symm))]
    exact hu w hw x hx
  have he := integral_mono_ae (μ := Q.toPMF.toMeasure) (f := fun x => ρ / 4 * f x ^ 2)
    (g := fun x => Real.exp (-f x) - 1 + f x) Integrable.of_finite Integrable.of_finite hm
  rw [integral_const_mul, integral_add Integrable.of_finite Integrable.of_finite,
    integral_sub Integrable.of_finite Integrable.of_finite, integral_const, probReal_univ,
    one_smul] at he
  have hi : (∫ x, Real.exp (-f x) ∂Q.toPMF.toMeasure) ≤ 1 := by
    simpa only [one_mul, f] using (hc w hw).2
  exact he.trans (add_le_of_nonpos_left (sub_nonpos.mpr hi))

theorem ratioFloor_of_rfv (h₀ : AbsCont Q (M w₀))
    (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (h : RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S) :
    RatioFloor Q M w₀ S := by
  obtain ⟨B, hB, hb⟩ := rfv_loss_bounds h
  obtain ⟨C, hC, hc⟩ := h
  refine ratioFloor_of_pointwise fun x hx => ?_
  have hx' := lt_of_le_of_ne (Q.nonneg x) hx.symm
  refine ⟨_, Real.exp_pos (-(B / C / Q x + 1)), fun w hw => ?_⟩
  let f := fun i => logDensityRatio (fun v => (M v).prob) w₀ i w
  have hu := (hc w hw).2.trans (hb w hw).2
  rw [ProbDist.integral_toPMF, ProbDist.expect] at hu
  have hv : Q x * f x ^ 2 ≤ ∑ i, Q i * f i ^ 2 :=
    Finset.single_le_sum (f := fun i => Q i * f i ^ 2)
      (fun i _ => mul_nonneg (Q.nonneg i) (sq_nonneg _)) (Finset.mem_univ x)
  have hl : f x ^ 2 ≤ B / C / Q x := by
    rw [le_div_iff₀ hx', le_div_iff₀ hC, mul_comm _ C, mul_comm (f x ^ 2)]
    exact (mul_le_mul_of_nonneg_left hv hC.le).trans hu
  rw [← le_div_iff₀ (h₀.pos_of_pos hx'), ratio_eq_exp h₀ hsupp hw hx, Real.exp_le_exp]
  change _ ≤ -f x
  nlinarith [sq_nonneg (f x - 1 / 2)]

/-- An exact finite-alphabet test for RFV when p₀ is optimal against
all partial mixtures. No assumption that the model contains Q. -/
theorem rfv_iff_ratioFloor (h₀ : AbsCont Q (M w₀))
    (hsupp : ∀ w ∈ S, AbsCont Q (M w)) (hopt : ∀ w ∈ S, MixtureOptimal Q (M w₀) (M w)) :
    RelativelyFiniteVariance Q.toPMF.toMeasure (fun v => (M v).prob) w₀ S ↔
      RatioFloor Q M w₀ S :=
  ⟨ratioFloor_of_rfv h₀ hsupp, fun h => h.rfv h₀ hsupp
    ((centralCondition_iff_mixtureOptimal h₀ hsupp).mpr hopt)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {μ : Measure (Fin d → ℝ)} {g : (Fin d → ℝ) → ℝ}
  {l m l' m' β q : ℝ}

/-- A compact-model criterion stated directly in terms of forecast
mixtures. No separate variance or central condition is required. -/
theorem compact_mixture_moments
    (hiid : IsIIDSample Q.toPMF.toMeasure Xs P)
    (h₀ : AbsCont Q (M w₀)) (hsupp : ∀ w ∈ S, AbsCont Q (M w))
    (hopt : ∀ w ∈ S, MixtureOptimal Q (M w₀) (M w))
    (hM : ∀ x, Continuous fun w => M w x)
    (h : HasLLCExponentsOn μ S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S
      (excessLoss Q.toPMF.toMeasure (fun v => (M v).prob) w₀) l' m')
    (hS : IsCompact S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hf : μ S ≠ ⊤) (hf' : weightedPrior μ g S ≠ ⊤)
    (hβ : 0 < β) (hq : 0 < q) (hs : q * β < 1) :
    HasLogMomentRate P (fun n ω => gibbsCost μ S g
      (empiricalExcessLoss (fun v => (M v).prob) w₀ Xs n ω) (β * n))
      (fun n => (n : ℝ) ^ (l - l') * Real.log n ^ (m' - m)) q := by
  have hr := ratioFloor_compact hS (fun x => (hM x).continuousOn) hsupp w₀
  have hc := (centralCondition_iff_mixtureOptimal h₀ hsupp).mpr hopt
  exact finite_central_moments hiid (fun x => (hM x).measurable) (hr.rfv h₀ hsupp hc) hc h h'
    hS.measurableSet hg hg₀ hf hf' hβ hq hs

end Rati.SLT
