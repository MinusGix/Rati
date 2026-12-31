/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Basin
import Mathlib.Probability.CentralLimitTheorem

/-!
# When equal expected losses do not cancel

The empirical log odds contain a sum of reference log likelihood
contrasts. Its centered fluctuations on the square-root scale dominate
both logarithmic penalties. The CLT therefore supplies a converse to
the equal-reference selection rule. At tied expected loss, different
reference laws with finite contrast variance each beat the other by
*any fixed log margin* with probability approaching one half.

All limits in this file are for the original data law. The two models
can have different dimensions and priors and use the same data. Only
pointwise tightness of their two local remainders is required.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter MeasureTheory ProbabilityTheory Topology Set Real SingularLearningTheory
open scoped NNReal ProbabilityTheory

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {β : ℝ}

/-- Symmetry and no atom at the tie suffice for equal winning chances. -/
theorem symmetric_half {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h : μ.map (fun x => -x) = μ) (h₀ : μ {0} = 0) :
    μ.real (Ioi 0) = 1 / 2 := by
  have hs : μ (Iio 0) = μ (Ioi 0) := by
    have he := congrArg (fun ν : Measure ℝ => ν (Ioi 0)) h
    simp only [Measure.map_apply measurable_neg measurableSet_Ioi] at he
    rwa [show (fun x : ℝ => -x) ⁻¹' Ioi 0 = Iio 0 by ext; simp] at he
  have hd : Disjoint (Iio (0 : ℝ)) (Ioi 0) :=
    disjoint_left.mpr fun x h h' => lt_asymm (show x < 0 from h) h'
  have hu := measureReal_union (μ := μ) hd measurableSet_Ioi
  rw [Iio_union_Ioi, measureReal_compl (measurableSet_singleton _)] at hu
  simp only [measureReal_def, h₀, hs, measure_univ, ENNReal.toReal_zero,
    ENNReal.toReal_one, sub_zero] at hu
  change (μ (Ioi 0)).toReal = 1 / 2
  linarith

/-- A centered nondegenerate Gaussian lies above zero with probability one half. -/
theorem gaussian_half {v : ℝ≥0} (hv : v ≠ 0) :
    (gaussianReal 0 v).real (Ioi 0) = 1 / 2 :=
  symmetric_half (by simp only [gaussianReal_map_neg, neg_zero])
    (gaussianReal_absolutelyContinuous _ hv (measure_singleton _))

/-- Convert a weak limit to an operational test of a strict win. -/
theorem probability_win {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (h₀ : μ {0} = 0) (h : TendstoInDistribution Y atTop id (fun _ => P) μ) :
    Tendsto (fun n => P.real {ω | 0 < Y n ω}) atTop (𝓝 (μ.real (Ioi 0))) := by
  have hz : (μ.map id) (frontier (Ioi 0)) = 0 := by
    rwa [Measure.map_id, frontier_Ioi]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto
    (E := Ioi 0) hz
  change Tendsto (fun n => (P.map (Y n)) (Ioi 0)) atTop
    (𝓝 ((μ.map id) (Ioi 0))) at ht
  rw [Measure.map_id] at ht
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr fun n => ?_
  simp only [Function.comp_apply, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Ioi]
  rfl

/-- The Gaussian sign test for a nonzero linear influence. -/
theorem probability_positive {Y : ℕ → Ω → ℝ} {v : ℝ≥0} (hv : v ≠ 0)
    (h : TendstoInDistribution Y atTop id (fun _ => P) (gaussianReal 0 v)) :
    Tendsto (fun n => P.real {ω | 0 < Y n ω}) atTop (𝓝 (1 / 2)) := by
  rw [← gaussian_half hv]
  exact probability_win (gaussianReal_absolutelyContinuous _ hv (measure_singleton _)) h

theorem log_div_sqrt :
    Tendsto (fun n : ℕ => log n / √n) atTop (𝓝 0) := by
  simp_rw [sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop

/-- Scalar iid CLT on the original probability space. -/
theorem centered_clt {f : X → ℝ} (hm : Measurable f) (h₂ : MemLp f 2 q)
    (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution
      (fun n : ℕ => fun ω => (√n)⁻¹ * (∑ k ∈ Finset.range n, f (Xs k ω) -
        n * ∫ x, f x ∂q)) atTop id (fun _ => P)
      (gaussianReal 0 Var[f; q].toNNReal) := by
  have hi (k) : IdentDistrib (f ∘ Xs k) f P q := by
    have h : IdentDistrib (Xs k) id P q :=
      ⟨(hiid.measurePreserving k).measurable.aemeasurable, measurable_id.aemeasurable,
        (hiid.measurePreserving k).map_eq.trans Measure.map_id.symm⟩
    exact h.comp hm
  have hd (k) : IdentDistrib (f ∘ Xs k) (f ∘ Xs 0) P P := (hi k).trans (hi 0).symm
  have h := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun k => f ∘ Xs k) HasLaw.id (h₂.comp_measurePreserving (hiid.measurePreserving 0))
    (hiid.indep.comp (fun _ => f) (fun _ => hm)) hd
  rw [(hi 0).variance_eq, (hi 0).integral_eq] at h
  exact h

namespace Basin

variable (B C : Basin q)

/-- Reference log likelihood ratio on the support of `q`. -/
def contrast := B.reference - C.reference

theorem contrast_mean (hb : Integrable B.reference q) (hc : Integrable C.reference q) :
    ∫ x, B.contrast C x ∂q = C.loss - B.loss := by
  change ∫ x, B.reference x - C.reference x ∂q =
    -(∫ x, C.reference x ∂q) - -(∫ x, B.reference x ∂q)
  rw [integral_sub hb hc]
  ring

theorem penalty_div_sqrt :
    Tendsto (fun n : ℕ => B.penalty n / √n) atTop (𝓝 0) := by
  have h := (log_div_sqrt.const_mul B.lam).sub
    ((Profile.logLog_div_log.mul log_div_sqrt).const_mul ((B.m : ℝ) - 1))
  simp only [mul_zero, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [div_mul_div_cancel₀ hn.ne']
  unfold penalty
  ring

omit [MeasurableSpace Ω] in
theorem contrast_sum (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    ∑ i ∈ Finset.range n, B.contrast C (Xs i ω) =
      n * C.fit Xs (n, ω) - n * B.fit Xs (n, ω) := by
  rcases n.eq_zero_or_pos with rfl | hn
  · simp
  have h : (n : ℝ) ≠ 0 := by positivity
  simp only [contrast, Pi.sub_apply, Finset.sum_sub_distrib, fit, reference,
    empiricalNegativeLogLikelihood, mul_div_cancel₀ _ h]
  ring

/-- The normalized deviation of the log odds from their population
linear trend, allowing an additional deterministic margin `r n`. -/
def deviation (β : ℝ) (Xs : ℕ → Ω → X) (r : ℕ → ℝ) (n : ℕ) (ω : Ω) :=
  (C.energy β Xs (n, ω) - B.energy β Xs (n, ω) -
    n * β * (C.loss - B.loss) - r n) / (β * √n)

private theorem contrast_clt (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution
      (fun n : ℕ => fun ω => (√n)⁻¹ * (∑ k ∈ Finset.range n, B.contrast C (Xs k ω) -
        n * (C.loss - B.loss))) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.contrast C; q].toNNReal) := by
  rw [← B.contrast_mean C hb hc]
  exact centered_clt (B.measurable_reference.sub C.measurable_reference) h₂ hiid

omit [IsProbabilityMeasure P] in
theorem measurable_deviation (hiid : IsIIDSample q Xs P) (β : ℝ) (r : ℕ → ℝ) (n : ℕ) :
    AEMeasurable (B.deviation C β Xs r n) P :=
  ((((C.measurable_energy hiid β n).sub
    (B.measurable_energy hiid β n)).sub aemeasurable_const).sub aemeasurable_const).div_const _

/-- On the square-root scale, the actual centered log odds and
the centered reference contrast sum differ by a vanishing error. -/
theorem deviation_error (hβ : 0 < β)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / √n) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ × Ω => B.deviation C β Xs r x.1 x.2 -
      (√x.1)⁻¹ * (∑ k ∈ Finset.range x.1, B.contrast C (Xs k x.2) -
        x.1 * (C.loss - B.loss))) (inProbability P) (𝓝 0) := by
  have ht := (hC.sub hB).div_tendsto_zero
    (tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  have hp := ((C.penalty_div_sqrt.sub B.penalty_div_sqrt).sub hr).comp
    (horizon (P := P))
  have h := (ht.add hp).div_const β
  simp only [sub_zero, add_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  obtain ⟨n, ω⟩ := x
  change 0 < n at hx
  simp only [Function.comp_apply, deviation, contrast_sum]
  rw [C.energy_eq, B.energy_eq]
  field_simp
  ring

/-- Slutsky's theorem transfers the CLT from reference likelihoods
to actual local free energies. Even a changing log margin is allowed
if it is negligible on the square-root scale. -/
theorem gap_clt_of_tight (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / √n) atTop (𝓝 0)) :
    TendstoInDistribution (B.deviation C β Xs r) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.contrast C; q].toNNReal) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (B.contrast_clt C hb hc h₂ hiid) ?_ (B.measurable_deviation C hiid β r)
  exact (tendsto_inProbability_iff
    (f := fun x : ℕ × Ω => B.deviation C β Xs r x.1 x.2 - (√x.1)⁻¹ *
      (∑ k ∈ Finset.range x.1, B.contrast C (Xs k x.2) - x.1 * (C.loss - B.loss)))).mp
        (B.deviation_error C hβ hB hC hr)

variable [IsProbabilityMeasure q]

theorem contrast_variance (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (he : B.loss = C.loss)
    (hne : ¬ B.reference =ᵐ[q] C.reference) :
    0 < Var[B.contrast C; q] := by
  by_contra! h
  have hz := ae_eq_integral_of_variance_eq_zero h₂
    (le_antisymm h (variance_nonneg _ _))
  rw [B.contrast_mean C hb hc, he, sub_self] at hz
  exact hne (hz.mono fun _ h => sub_eq_zero.mp h)

/-- **Stochastic competition at a population tie.** Every fixed target
odds, every polynomial target odds and even `exp (o(√n))` have the same
limiting exceedance probability, irrespective of the RLCTs. -/
theorem half_of_tight (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    (he : B.loss = C.loss) (hne : ¬ B.reference =ᵐ[q] C.reference)
    {r : ℕ → ℝ} (hr : Tendsto (fun n => r n / √n) atTop (𝓝 0)) :
    Tendsto (fun n => P.real {ω | r n < C.energy β Xs (n, ω) - B.energy β Xs (n, ω)})
      atTop (𝓝 (1 / 2)) := by
  have hv := (toNNReal_pos.mpr (B.contrast_variance C hb hc h₂ he hne)).ne'
  have hl := B.gap_clt_of_tight C hb hc h₂ hβ hiid hB hC hr
  refine (probability_positive hv hl).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hd : 0 < β * √(n : ℝ) := by positivity
  simp only [deviation, he, sub_self, mul_zero, sub_zero, div_pos_iff_of_pos_right hd,
    sub_pos]

/-- Neither divergence to positive infinity nor tightness is
compatible with the half-probability tail law. -/
theorem conflict_of_tight (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : MemLp (B.contrast C) 2 q) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    (he : B.loss = C.loss) (hne : ¬ B.reference =ᵐ[q] C.reference) :
    let g := fun x => C.energy β Xs x - B.energy β Xs x
    (¬ Tendsto g (inProbability P) atTop) ∧ ¬ Tight P g := by
  intro g
  have hh (a : ℝ) : Tendsto (fun n => P.real {ω | a < g (n, ω)}) atTop (𝓝 (1 / 2)) :=
    B.half_of_tight C hb hc h₂ hβ hiid hB hC he hne (r := fun _ => a)
      (tendsto_const_nhds.div_atTop (tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
  constructor
  · intro h
    obtain ⟨n, hl, hr⟩ := (((hh 0).eventually (gt_mem_nhds (by norm_num :
      (1 : ℝ) / 2 < 3 / 4))).and
        (eventually_inProbability.mp (h.eventually_gt_atTop 0) (1 / 4) (by norm_num))).exists
    have hs := measureReal_union_le (μ := P) {ω | 0 < g (n, ω)} {ω | ¬0 < g (n, ω)}
    rw [show {ω | 0 < g (n, ω)} ∪ {ω | ¬0 < g (n, ω)} = univ by
      ext ω; exact iff_of_true (em _) trivial] at hs
    have hu : P.real univ = 1 := by simp [measureReal_def]
    linarith
  · intro h
    obtain ⟨M, hM⟩ := h (1 / 4) (by norm_num)
    obtain ⟨n, hn, hn'⟩ := (hM.and ((hh M).eventually
      (lt_mem_nhds (by norm_num : (1 : ℝ) / 4 < 1 / 2)))).exists
    have hs : {ω | M < g (n, ω)} ⊆ {ω | M < |g (n, ω)|} :=
      fun ω hω => (show M < g (n, ω) from hω).trans_le (le_abs_self _)
    exact hn'.not_ge ((measureReal_mono hs).trans hn)

/-- The strict selection criterion. Smaller RLCT, then larger
multiplicity, can decide a tie precisely in the common-reference case. -/
def Wins : Prop :=
  B.loss < C.loss ∨ B.loss = C.loss ∧ B.reference =ᵐ[q] C.reference ∧
    (B.lam < C.lam ∨ B.lam = C.lam ∧ C.m < B.m)

omit [IsProbabilityMeasure q] in
theorem gap_of_loss (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    (h : B.loss < C.loss) :
    Tendsto (fun x => C.energy β Xs x - B.energy β Xs x) (inProbability P) atTop := by
  refine Profile.gap_of_linear (tendsto_natCast_atTop_atTop.comp horizon) ?_
    (sub_pos.mpr (mul_lt_mul_of_pos_left h hβ))
  simp only [sub_div, Function.comp_apply]
  exact (C.energy_div hiid hc hC).sub (B.energy_div hiid hb hB)

omit [IsProbabilityMeasure q] in
theorem gap_of_wins (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hB : Tight P (B.residual β Xs)) (hC : Tight P (C.residual β Xs))
    (h : B.Wins C) :
    Tendsto (fun x => C.energy β Xs x - B.energy β Xs x) (inProbability P) atTop := by
  rcases h with h | ⟨he, hr, h⟩
  · exact B.gap_of_loss C hb hc hβ hiid hB hC h
  have hs : (B.profile β).Ahead (C.profile β) :=
    (Profile.basin_ahead_iff hβ).mpr (.inr ⟨he, h⟩)
  have ht := C.gap_tight B hC hB (C.noise_sub_tight B hiid hr.symm β)
  exact (ht.add_atTop (hs.gap.comp horizon)).congr fun _ => add_sub_cancel _ _

/-- A necessary and sufficient condition at finite second moments
of the *contrast* on ties. No such condition is needed off ties. -/
theorem gap_iff_of_tight (hb : Integrable B.reference q) (hc : Integrable C.reference q)
    (h₂ : B.loss = C.loss → MemLp (B.contrast C) 2 q) (hβ : 0 < β)
    (hiid : IsIIDSample q Xs P) (hB : Tight P (B.residual β Xs))
    (hC : Tight P (C.residual β Xs)) :
    Tendsto (fun x => C.energy β Xs x - B.energy β Xs x) (inProbability P) atTop ↔
      B.Wins C := by
  refine ⟨fun h => ?_, B.gap_of_wins C hb hc hβ hiid hB hC⟩
  have hn : ¬ C.Wins B := by
    intro h'
    have hh := C.gap_of_wins B hc hb hβ hiid hC hB h'
    obtain ⟨x, hx, hx'⟩ := ((h.eventually_gt_atTop 0).and (hh.eventually_gt_atTop 0)).exists
    exact lt_asymm (sub_pos.mp hx) (sub_pos.mp hx')
  rcases lt_trichotomy B.loss C.loss with hl | he | hl
  · exact .inl hl
  · have hr : B.reference =ᵐ[q] C.reference := by
      by_contra hne
      exact (B.conflict_of_tight C hb hc (h₂ he) hβ hiid hB hC he hne).1 h
    rcases (B.profile β).trichotomy (C.profile β) with hs | hs | hs
    · rw [profile, profile, Profile.basin_ahead_iff hβ] at hs
      exact .inr ⟨he, hr, (hs.resolve_left he.not_lt).2⟩
    · have ht := C.gap_tight B hC hB (C.noise_sub_tight B hiid hr.symm β)
      simp only [hs, sub_self, sub_zero] at ht
      exact (ht.not_atTop h).elim
    · rw [profile, profile, Profile.basin_ahead_iff hβ] at hs
      exact (hn (.inr ⟨he.symm, hr.symm, (hs.resolve_left he.symm.not_lt).2⟩)).elim
  · exact (hn (.inl hl)).elim

/-- For a finite family, no joint central limit theorem is required.
The moment condition is needed only against potential tied challengers. -/
theorem concentration_iff_of_tight [Fintype I] [Nonempty I]
    (D : I → Basin q) (i : I) (hβ : 0 < β) (hiid : IsIIDSample q Xs P)
    (hint : ∀ j, Integrable (D j).reference q)
    (h₂ : ∀ j, (D i).loss = (D j).loss → MemLp ((D i).contrast (D j)) 2 q)
    (hr : ∀ j, Tight P ((D j).residual β Xs)) :
    TendstoInMeasure P (fun n ω => posterior (energies D β Xs (n, ω)) i)
      atTop (fun _ => 1) ↔ ∀ j, j ≠ i → (D i).Wins (D j) := by
  rw [← tendsto_inProbability_iff (f := fun x => posterior (energies D β Xs x) i),
    posterior_tendsto_one_iff]
  exact forall_congr' fun j => imp_congr_right fun _ =>
    (D i).gap_iff_of_tight (D j) (hint i) (hint j) (h₂ j) hβ hiid (hr i) (hr j)

end Basin

end Rati.SLT.Phase
