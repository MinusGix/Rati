/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Realizable
import RatiSLT.Phase.Margins

/-!
# Watanabe's Gaussian correction and temperature calibration

[Watanabe 2013, Theorem 4 and Corollary 2]. We work on the original
iid space. For any β tending to zero in probability with β log n
bounded below by a positive constant with high probability, the
reference-centered extensive training and generalization losses are

    λ/β ∓ Hₙ/√β + Oₚ(1).

Here Hₙ is the same normalized sum at every temperature. The paper
writes Uₙ = -Hₙ / √(λ/2). The centering, CLT and variance estimate
are proved in Influence and Realizable. This file also identifies
the fluctuations of the free energy itself at these temperatures.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter MeasureTheory ProbabilityTheory Real SingularLearningTheory Set Topology

variable {Ω : Type*} {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ}

/-- A cooling likelihood power with asymptotic order at least 1/log n.
It may depend on the data. -/
structure WBICWindow (l : Filter (ℕ × Ω)) (b : ℕ × Ω → ℝ) : Prop where
  horizon : Tendsto Prod.fst l atTop
  zero : Tendsto b l (𝓝 0)
  lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in l, c ≤ b x * log x.1

namespace WBICWindow

theorem of_limit {a : ℝ} (hn : Tendsto Prod.fst l atTop) (ha : 0 < a)
    (hb : Tendsto (fun x => b x * log x.1) l (𝓝 a)) : WBICWindow l b := by
  refine ⟨hn, ?_, a/2, half_pos ha, hb.eventually (le_mem_nhds (half_lt_self ha))⟩
  have ht := Profile.log_top.comp hn
  refine (hb.div_atTop ht).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel_right₀ _ (ne_of_gt hx)

theorem logarithmic (hn : Tendsto Prod.fst l atTop) {a : ℝ} (ha : 0 < a) :
    WBICWindow l (invLog a) :=
  of_limit hn ha (invLog_mul a hn)

theorem scale (h : WBICWindow l b) : Tendsto (fun x => x.1 * b x) l atTop := by
  obtain ⟨c, hc, he⟩ := h.lower
  apply tendsto_atTop_mono' l _ (invLog_scale hc h.horizon)
  filter_upwards [he, (Profile.log_top.comp h.horizon).eventually_gt_atTop 0] with x hx hl
  exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mpr hx) (Nat.cast_nonneg _)

theorem pos (h : WBICWindow l b) : ∀ᶠ x in l, 0 < b x := by
  filter_upwards [h.scale.eventually_gt_atTop 0] with x hx
  exact pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem rate (h : WBICWindow l b) :
    ∃ R > (0:ℝ), ∀ᶠ x in l, b x + 1 / log (x.1 * b x) ≤ R * b x := by
  obtain ⟨c, hc, he⟩ := h.lower
  refine ⟨1 + 2/c, by positivity, ?_⟩
  have hs := (continuous_mul_log.tendsto 0).comp h.zero
  rw [zero_mul] at hs
  filter_upwards [he, h.pos, h.scale.eventually_gt_atTop 1,
    hs.eventually (le_mem_nhds (show -(c/2) < 0 by linarith))] with x hx hp ht hl
  have h₁ : 0 < (x.1 : ℝ) := pos_of_mul_pos_left (zero_lt_one.trans ht) hp.le
  have h₂ : c / 2 ≤ b x * log (x.1 * b x) := by
    rw [log_mul h₁.ne' hp.ne', mul_add]
    change -(c/2) ≤ b x * log (b x) at hl
    linarith
  rw [add_mul, one_mul, add_le_add_iff_left, div_le_iff₀ (log_pos ht), mul_assoc,
    div_mul_eq_mul_div, le_div_iff₀ hc]
  linarith

end WBICWindow

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {Xs : ℕ → Ω → X} {x : ℕ × Ω} {β H ε : ℝ}

/-- Relax the common budget. -/
theorem Corrected.mono (h : B.Corrected Xs x β H ε) {δ : ℝ} (he : ε ≤ δ) :
    B.Corrected Xs x β H δ :=
  ⟨h.partition.trans he, h.training.trans he, h.generalization.trans he⟩

theorem Corrected.energy (h : B.Corrected Xs x β H ε) (hv : B.Valid Xs x)
    (ht : 1 < x.1 * β) :
    |B.energy β Xs x - B.approximation β (x.1 * β) Xs x +
      log B.amplitude + 2 * √β * H| ≤ ε := by
  have hp := hv.positive β
  have he := h.partition
  rw [log_div hp.ne' (laplaceScale_pos ht).ne'] at he
  rw [Basin.energy, freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem _ _ hp, approximation, fit, ← abs_neg]
  apply le_trans _ he
  unfold relative
  exact le_of_eq (by congr 1; ring)

private theorem divide_estimate {T m c a : ℝ} (hb : 0 < β)
    (h : |β * T - (m + √β * c)| ≤ a * β) :
    |T - (m / β + c / √β)| ≤ a := by
  rw [← mul_le_mul_iff_right₀ hb, ← abs_of_pos hb, ← abs_mul, abs_of_pos hb, mul_comm β a]
  rw [show β * (T - (m / β + c / √β)) = β * T - (m + √β * c) by
    rw [mul_sub, mul_add, mul_div_cancel₀ _ hb.ne']
    congr 2
    rw [← mul_div_assoc, div_eq_iff (by positivity : √β ≠ 0)]
    nlinarith [congrArg (· * c) (sq_sqrt hb.le)]]
  exact h

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Atlas

variable (A : B.Atlas)

/-- Joint probability bound with one constant shared by the three
observables at a data-dependent temperature. -/
theorem corrected (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      P.real {ω | ¬ B.Corrected Xs (n, ω) (b (n, ω)) (A.score Xs (n, ω)) (C * b (n, ω))} ≤ δ := by
  obtain ⟨M, hm, D, hd, hD⟩ := A.control hiid (half_pos hδ)
  obtain ⟨C, hc, hC⟩ := A.expansion_bound (Ω := Ω) hm hd
  obtain ⟨R, hr, hR⟩ := hb.rate
  refine ⟨C * R, by positivity, ?_⟩
  have he := ((hb.scale.prodMk hb.zero).eventually hC).and hR
  filter_upwards [hD, eventually_inProbability.mp he _ (half_pos hδ)] with n hn hu
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hu).trans_eq (add_halves δ)))
  intro ω hw
  refine or_iff_not_imp_left.mpr fun hx h => hw ?_
  exact (h.1 Xs (n, ω) _ (not_not.mp hx) rfl).mono
    ((mul_le_mul_of_nonneg_left h.2 hc).trans_eq (mul_assoc ..).symm)

private theorem tight (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b)
    {f : ℕ × Ω → ℝ}
    (h : ∀ x C, 0 < b x → 1 < x.1 * b x → B.Valid Xs x →
      B.Corrected Xs x (b x) (A.score Xs x) (C * b x) → |f x| ≤ C) : Tight P f := by
  intro δ hδ
  obtain ⟨C, _, hC⟩ := A.corrected hiid hb (half_pos hδ)
  refine ⟨C, ?_⟩
  have he := hb.pos.and ((hb.scale.eventually_gt_atTop 1).and
    (B.tempering hiid hb.zero hb.scale).valid)
  filter_upwards [hC, eventually_inProbability.mp he _ (half_pos hδ)] with n hn hu
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hu).trans_eq (add_halves δ)))
  intro ω hw
  exact or_iff_not_imp_left.mpr fun hx h' =>
    hw.not_ge (h _ _ h'.1 h'.2.1 h'.2.2 (not_not.mp hx))

/-- The Gaussian WBIC correction with bounded stochastic remainder.
The leading empirical fit, singular penalty and random correction
are all explicit. -/
theorem wbic_expansion (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => B.wbic Xs x (b x) - x.1 * B.fit Xs x -
      (B.lam / b x - A.score Xs x / √(b x))) := by
  apply A.tight hiid hb
  intro x C hp _ _ h
  have ht := h.training
  rw [sub_eq_add_neg B.lam, ← mul_neg] at ht
  rw [wbic, add_sub_cancel_left, sub_eq_add_neg (B.lam / _), ← neg_div]
  exact divide_estimate hp ht

/-- The same coefficient occurs with the opposite sign. -/
theorem generalization_expansion (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => B.generalization Xs x (b x) -
      (B.lam / b x + A.score Xs x / √(b x))) := by
  apply A.tight hiid hb
  intro x C hp _ _ h
  apply divide_estimate hp
  rw [generalization, ← mul_assoc, mul_comm (b x)]
  exact h.generalization

theorem energy_expansion (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => (B.energy (b x) Xs x - B.approximation (b x) (x.1 * b x) Xs x +
      log B.amplitude + 2 * √(b x) * A.score Xs x) / b x) := by
  apply A.tight hiid hb
  intro x C hp hs hv h
  rw [abs_div, abs_of_pos hp, div_le_iff₀ hp]
  exact h.energy hv hs

end Atlas

/-- The observed extensive excess after subtracting the RLCT
penalty. No population average is used for the reference fit. -/
def centeredTraining (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.training Xs x (b x) - B.lam / b x

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_training (B : Basin q) (hiid : IsIIDSample q Xs P) (n : ℕ)
    {β : Ω → ℝ} (hb : Measurable β) :
    Measurable (fun ω => B.training Xs (n, ω) (β ω)) := by
  have hn := measurable_uncurry_empiricalLoss
    (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀)
    (fun i => (hiid.measurePreserving i).measurable) n
  let : IsFiniteMeasure (priorMeasure B.φ B.W) :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  have he (ω : Ω) := B.tilt Xs (n, ω) (β ω)
  dsimp only at he
  simp only [training, gibbsTrainingError, he]
  refine Measurable.const_mul ?_ (n : ℝ)
  exact BayesGibbs.measurable_posterior_integral (priorMeasure B.φ B.W)
    (G := fun ω w => n * β ω * empiricalExcessLoss B.p B.w₀ Xs n ω w)
    (((hb.comp measurable_fst).const_mul _).mul hn) hn

private theorem zero_variance {Y : ℕ × Ω → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (h : TendstoInDistribution (fun n ω => Y (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 s.toNNReal))
    (hz : Tendsto Y (inProbability P) (𝓝 0)) : s = 0 := by
  have hm := tendsto_inProbability_iff.mp hz
  have he := tendstoInDistribution_unique _ h
    (hm.tendstoInDistribution_of_aemeasurable h.forall_aemeasurable aemeasurable_const)
  rw [Measure.map_id, Measure.map_const, measure_univ, one_smul,
    ← gaussianReal_zero_var] at he
  have hv := congrArg (fun μ => Var[id; μ]) he
  simpa only [variance_id_gaussianReal, Real.coe_toNNReal _ hs, NNReal.coe_zero] using hv

namespace Atlas

variable (A : B.Atlas)

/-- Remove the singular penalty from the actual WBIC. The remaining
term after adding Hₙ/√β stays bounded in probability. -/
theorem centered (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => B.centeredTraining Xs b x + A.score Xs x / √(b x)) := by
  refine (A.wbic_expansion hiid hb).congr (Eventually.of_forall fun x => ?_)
  change B.wbic Xs x (b x) - x.1 * B.fit Xs x - _ = B.centeredTraining Xs b x + _
  rw [wbic, add_sub_cancel_left, centeredTraining]
  ring

theorem scaled (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tendsto (fun x => √(b x) * B.centeredTraining Xs b x + A.score Xs x)
      (inProbability P) (𝓝 0) := by
  have h₀ := hb.zero.sqrt
  rw [sqrt_zero] at h₀
  refine ((A.centered hiid hb).mul_vanishing h₀).congr' ?_
  filter_upwards [hb.pos] with x hx
  rw [add_mul, div_mul_cancel₀ _ (by positivity : √(b x) ≠ 0), mul_comm]

/-- The random correction can equally be measured from the log
evidence at a single temperature, on the actual training sample. -/
theorem scaled_energy (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tendsto (fun x => (B.energy (b x) Xs x - B.approximation (b x) (x.1 * b x) Xs x +
        log B.amplitude) / √(b x) + 2 * A.score Xs x) (inProbability P) (𝓝 0) := by
  have h₀ := hb.zero.sqrt
  rw [sqrt_zero] at h₀
  refine ((A.energy_expansion hiid hb).mul_vanishing h₀).congr' ?_
  filter_upwards [hb.pos] with x hx
  have he (a c β : ℝ) (hp : 0 < β) :
      (a + 2 * √β * c) / β * √β = a / √β + 2*c := by
    field_simp
    nlinarith [congrArg (· * a) (sq_sqrt hp.le), congrArg (· * (2*√β*c)) (sq_sqrt hp.le)]
  exact he _ _ _ hx

/-- CLT for the observed Gibbs statistic. The schedule can be
adaptive. Only measurability is added for convergence in law. -/
theorem wbic_clt (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, Measurable (fun ω => b (n, ω))) :
    TendstoInDistribution (fun n ω => √(b (n, ω)) * B.centeredTraining Xs b (n, ω))
      atTop id (fun _ => P) (gaussianReal 0 Var[A.influence; q].toNNReal) := by
  have h := (A.score_clt hiid).continuous_comp (g := fun x : ℝ => -x) continuous_neg
  have he : TendstoInDistribution (fun n ω => -A.score Xs (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[A.influence; q].toNNReal) := by
    refine ⟨h.forall_aemeasurable, aemeasurable_id, ?_⟩
    convert h.tendsto using 1
    simp only [Function.comp_def, id_eq, Measure.map_id, gaussianReal_map_neg, neg_zero]
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ he ?_ ?_
  · change TendstoInMeasure P (fun n ω => √(b (n, ω)) * B.centeredTraining Xs b (n, ω) -
      -A.score Xs (n, ω)) atTop (fun _ => 0)
    simpa only [sub_neg_eq_add] using tendsto_inProbability_iff.mp (A.scaled hiid hb)
  intro n
  exact ((hm n).sqrt.mul ((B.measurable_training hiid n (hm n)).sub
    (measurable_const.div (hm n)))).aemeasurable

/-- A bounded centered WBIC remainder is *equivalent* to cancellation
of the signed face integral, even when cancellation involves several
different critical charts. -/
theorem bounded_iff (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tight P (B.centeredTraining Xs b) ↔ A.influence =ᵐ[q] 0 := by
  constructor
  · intro h
    apply A.zero_iff.mp
    apply zero_variance (variance_nonneg _ _) (A.score_clt hiid)
    have h₀ := hb.zero.sqrt
    rw [sqrt_zero] at h₀
    have he := (A.scaled hiid hb).sub (h.mul_vanishing h₀)
    rw [sub_self] at he
    exact he.congr fun x => by ring
  · intro hz
    refine (A.centered hiid hb).congr (eventually_of_ae (Eventually.of_forall fun n => ?_))
    filter_upwards [A.score_zero hiid (A.zero_iff.mpr hz)] with ω he
    rw [he, zero_div, add_zero]

/-- A vanishing difference on the original data stream is equivalent
to equality of the one-observation influences. -/
theorem score_difference_iff {C : Basin q} (F : C.Atlas)
    (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => A.score Xs x - F.score Xs x) (inProbability P) (𝓝 0) ↔
      A.influence =ᵐ[q] F.influence := by
  constructor
  · intro he
    have hz := zero_variance (Y := fun x => A.score Xs x - F.score Xs x)
      (variance_nonneg _ _) (A.contrast_clt F hiid) he
    have hg := ae_eq_integral_of_variance_eq_zero (A.memLp_influence.sub F.memLp_influence) hz
    rw [integral_sub' (A.memLp_influence.integrable (by norm_num))
      (F.memLp_influence.integrable (by norm_num)), mean_influence, mean_influence, sub_zero] at hg
    exact hg.mono fun x hx => sub_eq_zero.mp hx
  intro hz
  refine tendsto_const_nhds.congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae hz] with ω he
  simp only [score_eq, show ∀ i, A.influence (Xs i ω) = F.influence (Xs i ω) from he, sub_self]

/-- Cross-basin cancellation depends on equality as functions of
the common observation. Marginal Gaussian laws alone cannot decide it. -/
theorem difference_iff {C : Basin q} (F : C.Atlas)
    (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => B.centeredTraining Xs b x - C.centeredTraining Xs b x) ↔
      A.influence =ᵐ[q] F.influence := by
  constructor
  · intro h
    have h₀ := hb.zero.sqrt
    rw [sqrt_zero] at h₀
    have he := ((A.scaled hiid hb).sub (F.scaled hiid hb)).sub (h.mul_vanishing h₀)
    rw [sub_self, sub_self] at he
    exact (A.score_difference_iff F hiid).mp (he.congr fun x => by ring)
  · intro hz
    refine ((A.centered hiid hb).sub (F.centered hiid hb)).congr
      (eventually_of_ae (Eventually.of_forall fun n => ?_))
    filter_upwards [ae_all_iff.mpr fun i =>
      (hiid.measurePreserving i).quasiMeasurePreserving.ae hz] with ω he
    simp only [score_eq, show ∀ i, A.influence (Xs i ω) = F.influence (Xs i ω) from he,
      add_sub_add_right_eq_sub]

/-- The influence function is intrinsic up to null sets. -/
theorem intrinsic (F : B.Atlas) : A.influence =ᵐ[q] F.influence := by
  apply (A.difference_iff F (Stream.iid q) (WBICWindow.logarithmic horizon one_pos)).mp
  exact Tight.of_tendsto_zero (by simp only [sub_self]; exact tendsto_const_nhds)

/-! ## Matching the ordinary Bayesian free energy -/

/-- The explicit three-term target for calibration of the inverse
of a proposed power b. Both signs and multiplicity matter. -/
def discrepancy (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.lam * ((b x)⁻¹ - log x.1) + ((B.m : ℝ) - 1) * log (log x.1) -
    A.score Xs x * √(log x.1)

private def mismatch (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.lam * ((b x)⁻¹ - log x.1) + ((B.m : ℝ) - 1) * log (log x.1) -
    A.score Xs x / √(b x)

private theorem mismatch_iff (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) :
    Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)) ↔
      Tight P (A.mismatch Xs b) := by
  have hc : Tight P (fun _ => log B.mass) :=
    Tight.bounded (Eventually.of_forall fun _ => le_rfl)
  have ht := ((A.centered hiid hb).sub (B.residual_tight one_pos hiid)).sub hc
  constructor
  · intro h
    refine (h.sub ht).congr (Eventually.of_forall fun x => ?_)
    simp only [B.energy_eq, mismatch, penalty, wbic, centeredTraining]
    ring
  · intro h
    refine (h.add ht).congr (Eventually.of_forall fun x => ?_)
    simp only [B.energy_eq, mismatch, penalty, wbic, centeredTraining]
    ring

private theorem log_rate :
    Tendsto (fun n : ℕ => log (log n) / √(log n)) atTop (𝓝 0) := by
  simp_rw [sqrt_eq_rpow]
  exact (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2)).tendsto_div_nhds_zero.comp
    Profile.log_top

private theorem sqrt_rate : Tendsto (fun n : ℕ => √(log n)) atTop atTop :=
  tendsto_sqrt_atTop.comp Profile.log_top

omit [IsProbabilityMeasure q] in
private theorem leading {u : ℕ × Ω → ℝ}
    (h : Tight P (fun x => B.lam * ((b x)⁻¹ - log x.1) +
      ((B.m : ℝ) - 1) * log (log x.1) - u x)) :
    Tendsto (fun x => B.lam * (((b x)⁻¹ - log x.1) / √(log x.1)) - u x / √(log x.1))
      (inProbability P) (𝓝 0) := by
  have he := (h.div_tendsto_zero sqrt_rate).sub
    ((log_rate.comp horizon).const_mul ((B.m : ℝ) - 1))
  rw [mul_zero, sub_zero] at he
  exact he.congr fun x => by simp only [Function.comp_def]; ring

private theorem inverse_tight (hiid : IsIIDSample q Xs P)
    (he : Tendsto (fun x => B.lam * (((b x)⁻¹ - log x.1) / √(log x.1)) - A.score Xs x)
      (inProbability P) (𝓝 0)) :
    Tight P (fun x => ((b x)⁻¹ - log x.1) / √(log x.1)) := by
  refine (((Tight.of_tendsto_zero he).add (A.score_tight hiid)).div_const
    B.positive_type.1).congr (Eventually.of_forall fun x => ?_)
  simp only [sub_add_cancel, mul_div_cancel_left₀ _ B.positive_type.1.ne']

private theorem discrepancy_leading (h : Tight P (A.discrepancy Xs b)) :
    Tendsto (fun x => B.lam * (((b x)⁻¹ - log x.1) / √(log x.1)) - A.score Xs x)
      (inProbability P) (𝓝 0) := by
  refine (leading (B := B) (b := b) (u := fun x => A.score Xs x * √(log x.1)) h).congr' ?_
  filter_upwards [(sqrt_rate.comp horizon).eventually_gt_atTop 0] with x hx
  change 0 < √(log x.1) at hx
  rw [mul_div_cancel_right₀ _ (ne_of_gt hx)]

private theorem mismatch_leading (hiid : IsIIDSample q Xs P)
    (hb : Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 1))
    (h : Tight P (A.mismatch Xs b)) :
    Tendsto (fun x => B.lam * (((b x)⁻¹ - log x.1) / √(log x.1)) - A.score Xs x)
      (inProbability P) (𝓝 0) := by
  have hm := leading (B := B) (b := b) (u := fun x => A.score Xs x / √(b x)) h
  have hv := (hb.sqrt.inv₀ (by simp)).sub_const 1
  rw [sqrt_one, inv_one, sub_self] at hv
  have hu := hm.add ((A.score_tight hiid).mul_vanishing hv)
  rw [zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [(WBICWindow.of_limit horizon one_pos hb).pos] with x hx
  rw [sqrt_mul hx.le, div_div]
  ring

private theorem scale_of_inverse_tight
    (h : Tight P (fun x => ((b x)⁻¹ - log x.1) / √(log x.1))) :
    Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 1) := by
  have he := (h.div_tendsto_zero sqrt_rate).add_const 1
  rw [zero_add] at he
  have hi := he.inv₀ one_ne_zero
  rw [inv_one] at hi
  refine hi.congr' ?_
  filter_upwards [(Profile.log_top.comp horizon).eventually_gt_atTop 0] with x hx
  change 0 < log x.1 at hx
  rw [div_div, mul_self_sqrt hx.le, sub_div, div_self hx.ne', sub_add_cancel,
    div_eq_mul_inv, mul_inv, inv_inv, inv_inv]

private theorem sqrt_tight (hb : WBICWindow (inProbability P) b)
    (h : Tight P (fun x => ((b x)⁻¹ - log x.1) / √(log x.1))) :
    Tight P (fun x => (√(b x))⁻¹ - √(log x.1)) := by
  apply h.abs.dominate
  filter_upwards [hb.pos, (Profile.log_top.comp hb.horizon).eventually_gt_atTop 0] with x hx hl
  change 0 < log x.1 at hl
  rw [abs_div, abs_of_pos (sqrt_pos.mpr hl), le_div_iff₀ (sqrt_pos.mpr hl)]
  have hh : (b x)⁻¹ - log x.1 =
      ((√(b x))⁻¹ - √(log x.1)) * ((√(b x))⁻¹ + √(log x.1)) := by
    rw [mul_comm (_ - _), ← sq_sub_sq, inv_pow, sq_sqrt hx.le, sq_sqrt hl.le]
  rw [hh, abs_mul, abs_of_pos (show 0 < (√(b x))⁻¹ + √(log x.1) by positivity)]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (abs_nonneg _)

/-- Exact calibration criterion for **any** proposed inverse
temperature, including sample-dependent schedules. A bounded
difference from the ordinary normalized free energy is equivalent
to getting the log, square-root-log and log-log terms right. -/
theorem calibration_iff (hiid : IsIIDSample q Xs P) (b : ℕ × Ω → ℝ) :
    Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)) ↔
      Tight P (A.discrepancy Xs b) := by
  constructor
  · intro h
    have hr := (B.residual_tight one_pos hiid).div_tendsto_zero Profile.log_top
    have hk (a : ℝ) (ha : 0 < a) := B.tempering_invLog hiid ha
    have hd := h.div_tendsto_zero Profile.log_top
    have h₁ := (optimal_scale (B := B) (Xs := Xs) (b := b) (l := inProbability P)
      horizon hk hr).mp hd
    have hb := WBICWindow.of_limit horizon one_pos h₁
    have hm := (A.mismatch_iff hiid hb).mp h
    have ht := A.inverse_tight hiid (A.mismatch_leading hiid h₁ hm)
    refine (hm.add ((A.score_tight hiid).mul (sqrt_tight hb ht))).congr
      (Eventually.of_forall fun x => ?_)
    simp only [mismatch, discrepancy]
    ring
  · intro h
    have ht := A.inverse_tight hiid (A.discrepancy_leading h)
    have hb := WBICWindow.of_limit horizon one_pos (scale_of_inverse_tight ht)
    apply (A.mismatch_iff hiid hb).mpr
    refine (h.sub ((A.score_tight hiid).mul (sqrt_tight hb ht))).congr
      (Eventually.of_forall fun x => ?_)
    simp only [mismatch, discrepancy]
    ring

private theorem exact_match (B : Basin q) (hiid : IsIIDSample q Xs P) :
    Tight P (fun x => B.wbic Xs x (B.optimal Xs x) - (B.energy 1 Xs x + log B.mass)) := by
  refine Tight.bounded (K := 0) ?_
  filter_upwards [(B.tempering_invLog hiid one_pos).valid] with x hx
  rw [hx.optimal_spec.2, sub_self, abs_zero]

/-- The inverse optimal power through multiplicity, with an Oₚ(1)
remainder. This strengthens the square-root-log approximation. -/
theorem optimal_inverse (hiid : IsIIDSample q Xs P) :
    Tight P (fun x => (B.optimal Xs x)⁻¹ - (log x.1 +
      A.score Xs x / B.lam * √(log x.1) - ((B.m : ℝ) - 1) / B.lam * log (log x.1))) := by
  have he := (A.calibration_iff hiid _).mp (exact_match B hiid)
  refine (he.div_const B.positive_type.1).congr (Eventually.of_forall fun x => ?_)
  simp only [discrepancy]
  have hp := B.positive_type.1
  field_simp
  ring

/-- [Watanabe 2013, Corollary 2]. The first correction is the
same observation sum, with the opposite sign to the reciprocal
temperature. The statement works for every calibrated proposal. -/
theorem calibrated_limit (hiid : IsIIDSample q Xs P)
    (h : Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass))) :
    Tendsto (fun x => √(log x.1) * (b x * log x.1 - 1) + A.score Xs x / B.lam)
      (inProbability P) (𝓝 0) := by
  have hi := A.discrepancy_leading ((A.calibration_iff hiid _).mp h)
  have ht := A.inverse_tight hiid hi
  have h₁ := scale_of_inverse_tight ht
  have h₀ := h₁.sub_const 1
  rw [sub_self] at h₀
  have he := ((ht.mul_vanishing h₀).add (hi.div_const B.lam)).neg
  rw [zero_div, add_zero, neg_zero] at he
  refine he.congr' ?_
  filter_upwards [(WBICWindow.of_limit horizon one_pos h₁).pos,
    (Profile.log_top.comp horizon).eventually_gt_atTop 0] with x hx hl
  change 0 < log x.1 at hl
  have hp := B.positive_type.1
  field_simp
  ring_nf
  simp only [sq_sqrt hl.le]
  ring

theorem optimal_fluctuation (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => √(log x.1) * (B.optimal Xs x * log x.1 - 1) + A.score Xs x / B.lam)
      (inProbability P) (𝓝 0) := by
  exact A.calibrated_limit hiid (exact_match B hiid)

end Atlas
end Rati.SLT.Phase.Basin
