/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Perturbation
import RatiSLT.Phase.Exchangeability

/-!
# The Gaussian coefficient in the WBIC expansion

The correction is the normalized sum of a *single* mean-zero function
of the observations. We prove square integrability in the chart sup
norm from the second-moment case of the vendored empirical process
bound, then commute the essential-face functional with integration.
This also gives an exact test for cancellation, including degeneracy
due to relations between different charts.

Finally the chart bound and the tail deviation estimate hold with
arbitrarily high probability, without choosing an inverse temperature.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Atlas

open Filter MeasureTheory ProbabilityTheory Real SingularLearningTheory Set Topology
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} (A : B.Atlas)

/-- Centered quotient of one observation, with the sign of the
perturbation in the empirical exponent. -/
def innovation (x : X) : A.R.ChartFunctions :=
  fun α => A.R.chartMonomial α - A.L.a α x

theorem measurable_innovation : Measurable A.innovation :=
  measurable_pi_iff.mpr fun α => measurable_const.sub (A.L.a_measurable α)

/-- The chart field used here agrees pointwise with the one used in
the free energy theorem. -/
def field (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  A.L.chartProcess Xs x.1 x.2

theorem field_eq (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    A.field Xs x = (√x.1)⁻¹ • ∑ i ∈ Finset.range x.1, A.innovation (Xs i x.2) := by
  funext α
  simp only [field, ResolutionAtlas.ResolvedLikelihood.chartProcess, Pi.smul_apply,
    Finset.sum_apply, innovation, Finset.sum_sub_distrib, neg_smul, ← smul_neg, neg_sub]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} [IsProbabilityMeasure q]

private theorem second_moment {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] (hiid : IsIIDSample q Xs P)
    (E : EmpiricalProcessLimit q A.charts.f Xs P P') :
    E.MomentBound 2 := by
  refine E.momentBound_even (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep (m := 1) le_rfl
    A.charts.continuous ?_
  intro u
  obtain ⟨S, ho, hu, ⟨F⟩⟩ := A.charts.loc u
  refine ⟨S, ho, hu, F, ?_⟩
  simp only [Nat.cast_one, mul_one]
  exact ⟨F.b_memLp, F.summable_c⟩

/-- In particular the supremum of the absolute quotient over the
charts is square integrable after centering. -/
theorem memLp_innovation : MemLp A.innovation 2 q := by
  have hiid := Stream.iid q
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P', hP', ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  obtain ⟨C, hC, h⟩ := A.second_moment hiid E
  have hE : MemLp (E.Ψ 1) 2 (Stream.law q) := by
    rw [memLp_two_iff_integrable_sq_norm (E.Ψ_measurable 1).aestronglyMeasurable]
    refine ⟨((E.Ψ_measurable 1).norm.pow_const _).aestronglyMeasurable,
      hasFiniteIntegral_iff_eNorm.mpr ?_⟩
    simp only [eNorm_pow, eNorm_norm, ContinuousMap.eNorm_eq_iSup_eNorm]
    exact (h 1).trans_lt hC.lt_top
  have hq : MemLp A.innovation 2 ((Stream.law q).map (Stream.obs 0)) := by
    rw [memLp_map_measure_iff A.measurable_innovation.aestronglyMeasurable (hm 0).aemeasurable]
    refine hE.of_le (A.measurable_innovation.comp (hm 0)).aestronglyMeasurable ?_
    filter_upwards [A.L.toResolvedLikelihood.ae_chartProcess_eq E 1] with ω hω
    change A.field Stream.obs (1, ω) = _ at hω
    simp only [field_eq, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
      sqrt_one, inv_one, one_smul] at hω
    rw [Function.comp_apply, hω, norm_neg]
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α =>
      (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => ?_
    exact ContinuousMap.norm_coe_le_norm (E.Ψ 1 ω) ⟨α, u⟩
  rwa [hl] at hq

theorem mean_innovation : ∫ x, A.innovation x ∂q = 0 := by
  have hi := A.memLp_innovation.integrable (by norm_num)
  funext α
  ext u
  rw [eval_integral hi.eval, ContinuousMap.integral_apply (hi.eval α)]
  simp only [innovation, ContinuousMap.sub_apply, Pi.zero_apply, ContinuousMap.zero_apply]
  rw [integral_sub (integrable_const _) ((A.L.memLp α u).integrable (by norm_num)),
    A.L.mean, integral_const, probReal_univ, one_smul]
  exact sub_self _

/-- Influence of one observation on the first correction. -/
def influence (x : X) : ℝ := A.correction (A.innovation x)

theorem measurable_influence : Measurable A.influence :=
  A.correction.continuous.measurable.comp A.measurable_innovation

theorem memLp_influence : MemLp A.influence 2 q :=
  A.memLp_innovation.continuousLinearMap_comp A.correction

theorem mean_influence : ∫ x, A.influence x ∂q = 0 := by
  change ∫ x, A.correction (A.innovation x) ∂q = 0
  rw [A.correction.integral_comp_comm
    (A.memLp_innovation.integrable (by norm_num)), mean_innovation, map_zero]

/-- The correction, normalized as a coefficient of √β. -/
def score (Xs : ℕ → Ω → X) (x : ℕ × Ω) := A.correction (A.field Xs x)

omit [MeasurableSpace Ω] in
theorem score_eq (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    A.score Xs x = (√x.1)⁻¹ * ∑ i ∈ Finset.range x.1, A.influence (Xs i x.2) := by
  rw [score, field_eq, map_smul, map_sum]
  rfl

theorem score_clt (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution (fun n ω => A.score Xs (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[A.influence; q].toNNReal) := by
  simpa only [score_eq, A.mean_influence, mul_zero, sub_zero] using
    centered_clt A.measurable_influence A.memLp_influence hiid

theorem zero_iff : Var[A.influence; q] = 0 ↔ A.influence =ᵐ[q] 0 := by
  constructor
  · intro h
    change ∀ᵐ x ∂q, A.influence x = 0
    simpa only [A.mean_influence] using ae_eq_integral_of_variance_eq_zero A.memLp_influence h
  · intro h
    rw [variance_congr h, variance_zero]

omit [IsProbabilityMeasure P] in
theorem score_zero (hiid : IsIIDSample q Xs P) (h : Var[A.influence; q] = 0) :
    ∀ᵐ ω ∂P, ∀ n, A.score Xs (n, ω) = 0 := by
  filter_upwards [ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae
    (A.zero_iff.mp h)] with ω hw n
  rw [score_eq, Finset.sum_eq_zero (fun i _ => hw i), mul_zero]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
/-- Resolved perturbation identity for the actual empirical loss. -/
theorem field_identity (hiid : IsIIDSample q Xs P) {n : ℕ} (hn : 0 < n) :
    ∀ᵐ ω ∂P, ∀ α (u : cube B.d (A.R.b α)),
      B.perturbation Xs (n, ω) (A.R.g α u) =
        √(excessLoss q B.p B.w₀ (A.R.g α u)) * A.field Xs (n, ω) α u := by
  refine ae_all_iff.mpr fun α => ?_
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  filter_upwards [A.L.toResolvedLikelihood.empiricalLoss_comp_g Xs hm hl hn α] with ω he u
  change √n * (excessLoss q B.p B.w₀ (A.R.g α u) -
    empiricalLoss (logDensityRatio B.p B.w₀) Xs n ω (A.R.g α u)) = _
  rw [he u, A.R.monomial α u u.2, Finset.prod_pow_two_mul, sqrt_sq
    (Finset.prod_nonneg (fun j _ => pow_nonneg (u.2.1 j) _)), sub_sub_cancel]
  simp only [field]
  have : 0 < √(n:ℝ) := by positivity
  field_simp

/-- One common high-probability bound for all coordinates and all
essential-face variations. -/
theorem field_bound (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | ¬ Radial.Bound A.R.toResolutionAtlas M (A.field Xs (n, ω))} ≤ ε := by
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P', hP', ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  obtain ⟨D, N, hD⟩ := E.tendsto.eventually_measure_norm_gt_le (half_pos hε)
  obtain ⟨C, K, hC⟩ := A.L.primaryLipschitzTight hm hl hiid.indep E.Ψ_ae_eq
    _ (half_pos hε)
  let M := max 0 (max D C)
  have hM : 0 ≤ M := le_max_left _ _
  refine ⟨M, hM, ?_⟩
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop K] with n hn hn'
  have h₁ := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hD n hn)
  have h₂ := ENNReal.toReal_le_of_le_ofReal (half_pos hε).le (hC n hn')
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add h₁ h₂).trans_eq (add_halves ε)))
  filter_upwards [A.L.toResolvedLikelihood.ae_chartProcess_eq E n] with ω he hω
  refine or_iff_not_imp_left.mpr fun h₃ h₄ => hω ?_
  have hd : ‖E.Ψ n ω‖ ≤ D := le_of_not_gt h₃
  refine ⟨hM, fun α => ?_, fun α u => ?_⟩
  · rw [field, he, Pi.neg_apply, norm_neg]
    refine (ContinuousMap.norm_le _ hM).mpr fun u => ?_
    exact (ContinuousMap.norm_coe_le_norm (E.Ψ n ω) ⟨α, u⟩).trans
      (hd.trans (le_max_of_le_right (le_max_left D C)))
  · rw [field, he, Pi.neg_apply, ContinuousMap.neg_apply, ContinuousMap.neg_apply, neg_sub_neg,
      abs_sub_comm]
    exact (h₄ α u).trans (mul_le_mul_of_nonneg_right
      (le_max_of_le_right (le_max_right D C)) (Finset.sum_nonneg fun j _ => u.2.1 j))

/-- The chart and off-chart controls are simultaneous. The bounds
may depend on the confidence level and the basin. -/
theorem control (hiid : IsIIDSample q Xs P) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ n : ℕ in atTop,
      P.real {ω | ¬ A.Control Xs (n, ω) M D (A.field Xs (n, ω))} ≤ ε := by
  obtain ⟨M, hm, hM⟩ := A.field_bound hiid (half_pos hε)
  obtain ⟨D, hD, _, he⟩ := B.deviation_tight hiid
  obtain ⟨C, hC⟩ := hD _ (half_pos hε)
  refine ⟨M, hm, max C 0, le_max_right _ _, ?_⟩
  filter_upwards [hM, hC, eventually_gt_atTop 0] with n hn hc hn'
  refine (ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hn hc).trans_eq (add_halves ε)))
  filter_upwards [B.ae_valid hiid, he, A.field_identity hiid hn'] with ω hv hd hi hω
  refine or_iff_not_imp_left.mpr fun hf => by
    by_contra hs
    refine hω ⟨hv n, ?_, not_not.mp hf, hi⟩
    filter_upwards [hd n hn', ae_restrict_mem B.standing.compact.measurableSet] with w hw hw' hp
    exact (hw hp).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans ((le_of_not_gt hs).trans (le_max_left C 0)))
        (B.standing.rfv.excessLoss_nonneg _ hw'))

/-! ## Finite-sample moments and contrasts on shared observations -/

omit [IsProbabilityMeasure P] in
theorem influence_law (hiid : IsIIDSample q Xs P) (i : ℕ) :
    IdentDistrib (A.influence ∘ Xs i) A.influence P q := by
  have h : IdentDistrib (Xs i) id P q :=
    ⟨(hiid.measurePreserving i).measurable.aemeasurable, measurable_id.aemeasurable,
      (hiid.measurePreserving i).map_eq.trans Measure.map_id.symm⟩
  exact h.comp A.measurable_influence

omit [IsProbabilityMeasure P] in
theorem memLp_score (hiid : IsIIDSample q Xs P) (n : ℕ) :
    MemLp (fun ω => A.score Xs (n, ω)) 2 P := by
  simp only [score_eq]
  exact (memLp_finsetSum _ (fun i _ =>
    A.memLp_influence.comp_measurePreserving (hiid.measurePreserving i))).const_mul _

omit [IsProbabilityMeasure P] in
theorem mean_score (hiid : IsIIDSample q Xs P) (n : ℕ) :
    ∫ ω, A.score Xs (n, ω) ∂P = 0 := by
  simp only [score_eq, integral_const_mul]
  have h (i : ℕ) : Integrable (fun ω => A.influence (Xs i ω)) P :=
    (A.influence_law hiid i).integrable_iff.mpr (A.memLp_influence.integrable (by norm_num))
  rw [integral_finsetSum _ (fun i _ => h i)]
  have he (i : ℕ) : ∫ ω, A.influence (Xs i ω) ∂P = 0 :=
    (A.influence_law hiid i).integral_eq.trans A.mean_influence
  simp only [he, Finset.sum_const_zero, mul_zero]

omit [IsProbabilityMeasure P] in
theorem variance_score (hiid : IsIIDSample q Xs P) {n : ℕ} (hn : 0 < n) :
    Var[fun ω => A.score Xs (n, ω); P] = Var[A.influence; q] := by
  have hs : Var[∑ i ∈ Finset.range n, A.influence ∘ Xs i; P] =
      ∑ i ∈ Finset.range n, Var[A.influence ∘ Xs i; P] :=
    IndepFun.variance_sum
      (fun i _ => A.memLp_influence.comp_measurePreserving (hiid.measurePreserving i))
      (fun _ _ _ _ h => (hiid.indep.indepFun h).comp A.measurable_influence A.measurable_influence)
  simp_rw [fun i => (A.influence_law hiid i).variance_eq] at hs
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hs
  have he : (fun ω => A.score Xs (n, ω)) =
      fun ω => (√n)⁻¹ * (∑ i ∈ Finset.range n, A.influence ∘ Xs i) ω := by
    ext ω
    simp only [score_eq, Finset.sum_apply, Function.comp_apply]
  rw [he, variance_const_mul, hs, inv_pow, sq_sqrt (Nat.cast_nonneg _),
    inv_mul_cancel_left₀ (by positivity : (n:ℝ) ≠ 0)]

theorem score_tight (hiid : IsIIDSample q Xs P) : Tight P (A.score Xs) := by
  intro ε hε
  obtain ⟨M, N, hM⟩ := (A.score_clt hiid).eventually_measure_norm_gt_le hε
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ENNReal.toReal_le_of_le_ofReal hε.le (by simpa only [norm_eq_abs] using hM n hn)

/-- Subtract the influence functions *before* taking the variance.
The two scores see the same data and can cancel exactly. -/
theorem contrast_clt {C : Basin q} (F : C.Atlas) (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution (fun n ω => A.score Xs (n, ω) - F.score Xs (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[A.influence - F.influence; q].toNNReal) := by
  have h := centered_clt (A.measurable_influence.sub F.measurable_influence)
    (A.memLp_influence.sub F.memLp_influence) hiid
  have he : (∫ x, (A.influence - F.influence) x ∂q) = 0 := by
    rw [integral_sub' (A.memLp_influence.integrable (by norm_num))
      (F.memLp_influence.integrable (by norm_num)), mean_influence, mean_influence, sub_zero]
  simp only [he, mul_zero, sub_zero] at h
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, mul_sub] at h
  simpa only [score_eq] using h

end Rati.SLT.Phase.Basin.Atlas
