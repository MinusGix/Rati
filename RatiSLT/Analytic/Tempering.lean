/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic
import RatiSLT.Analytic.Uniform
import RatiSLT.Phase.Pathwise

/-!
# Empirical free energy at vanishing inverse temperature

A limit for every *fixed* β does not authorize inserting a sequence
β → 0. We go back to the resolved likelihood in Wat09. Its empirical
process controls the squared error of the random loss relative to K
almost everywhere for the prior. Outside the resolved region the
tail process gives the same estimate.

This uniform error goes to zero on the scale of the tempered kernel
when β tends to zero. At diverging effective sample size nβ, the
deterministic Laplace constant from [Wat09, Theorem 7.1] survives.
Both conditions can hold in probability for a data-dependent β.
-/

noncomputable section

namespace Rati.SLT.Phase

open Set Filter MeasureTheory ProbabilityTheory Real Topology SingularLearningTheory
open scoped ENNReal

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X}

/-- The two processes live on charts and on the tail respectively.
Up to prior-null sets these domains cover the whole parameter space.
The transport identity only needs a bounded test. -/
theorem atlas_cover (R : ResolutionAtlas K φ W) (hW : IsCompact W)
    (hφ : FundamentalConditionII φ W) :
    ∀ᵐ w ∂volume.restrict W, φ w ≠ 0 →
      (∃ (α : R.ι) (u : cube d (R.b α)), w = R.g α u) ∨ R.δ ≤ K w := by
  classical
  let S := ⋃ α : R.ι, Set.range (fun u : cube d (R.b α) => R.g α u)
  have hm : MeasurableSet S := by
    refine MeasurableSet.iUnion fun α => IsCompact.measurableSet (isCompact_range ?_)
    exact (R.g_analytic α).continuousOn.comp_continuous continuous_subtype_val fun u => u.2
  let F := Sᶜ.indicator (fun _ => (1 : ℝ))
  have hf (α : R.ι) (u : Fin d → ℝ) (hu : u ∈ cube d (R.b α)) :
      F (R.g α u) = 0 := by
    have h : R.g α u ∈ S := mem_iUnion.mpr ⟨α, ⟨u, hu⟩, rfl⟩
    exact indicator_of_notMem (notMem_compl_iff.mpr h) _
  have hf' : Measurable F := measurable_const.indicator hm.compl
  obtain ⟨hi, he⟩ := R.integral_localized_eq_sum_of_bounded hW.measurableSet
    (fun _ hw => hφ.nonneg hw) (hφ.continuousOn.integrableOn_compact hW) hf'
    (fun α => ⟨0, fun u hu => by simp [hf α u hu]⟩)
  have hz : (fun w => F w * (R.χ w * φ w)) =ᵐ[volume.restrict W] 0 := by
    refine (integral_eq_zero_iff_of_nonneg_ae ?_ hi).mp (he.trans ?_)
    · filter_upwards [ae_restrict_mem hW.measurableSet] with w hw
      exact mul_nonneg (indicator_nonneg (fun _ _ => zero_le_one) _)
        (mul_nonneg (R.χ_nonneg _) (hφ.nonneg hw))
    · refine Finset.sum_eq_zero fun α _ => ?_
      apply setIntegral_eq_zero_of_forall_eq_zero
      exact fun u hu => by rw [hf α u hu, zero_mul]
  filter_upwards [ae_restrict_mem hW.measurableSet, hz] with w hw hw' hp
  by_cases h : w ∈ S
  · obtain ⟨α, u, rfl⟩ := mem_iUnion.mp h
    exact .inl ⟨α, u, rfl⟩
  have hc : R.χ w = 0 := by
    simpa [F, h, hp] using hw'
  exact .inr (R.δ_le_of_χ_lt_one hw (hc.trans_lt zero_lt_one))

private theorem tight_sq_norm {E Ω' : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [MeasurableSpace Ω'] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {f : ℕ → Ω → E} {g : Ω' → E}
    (h : TendstoInDistribution f atTop g (fun _ => P) P') :
    Tight P (fun x => ‖f x.1 x.2‖ ^ 2) := by
  intro ε hε
  obtain ⟨M, N, hM⟩ := h.eventually_measure_norm_gt_le hε
  refine ⟨M ^ 2, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono ?_).trans (hM n hn))
  intro ω hw
  by_contra hh
  have hle : ‖f n ω‖ ≤ M := le_of_not_gt hh
  exact hw.not_ge ((abs_of_nonneg (sq_nonneg _)).le.trans
    (pow_le_pow_left₀ (norm_nonneg _) hle 2))

private theorem on_chart {n : ℕ} (hn : 1 ≤ n) (z y D : ℝ) (h : |y| ≤ D) :
    (n : ℝ) * ((z ^ 2 - (√n)⁻¹ * z * y) - z ^ 2) ^ 2 ≤ D ^ 2 * z ^ 2 := by
  have he : (n : ℝ) * ((√n)⁻¹ : ℝ) ^ 2 = 1 := by
    rw [inv_pow, sq_sqrt (by positivity), mul_inv_cancel₀ (by positivity)]
  have hy : y ^ 2 ≤ D ^ 2 := by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy (sq_nonneg z))
  apply le_of_eq
  linear_combination (y ^ 2 * z ^ 2) * he

private theorem on_tail {n : ℕ} (hn : 1 ≤ n) {z : ℝ} (hz : 0 < z)
    (y D : ℝ) (h : |y / (√n * √z)| ≤ D) :
    (n : ℝ) * (y / n) ^ 2 ≤ D ^ 2 * z := by
  have hy := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, div_pow, mul_pow, sq_sqrt (by positivity), sq_sqrt hz.le] at hy
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hy hz.le)
  field_simp
  exact le_rfl

namespace Basin

variable (B : Basin q)

omit [IsProbabilityMeasure q] in
theorem prior_integrable : IntegrableOn B.φ B.W :=
  B.prior.continuousOn.integrableOn_compact B.standing.compact

/-- A relative empirical deviation bound. The statistic D can depend
on the observations, never on the parameter. -/
def Deviation (Xs : ℕ → Ω → X) (x : ℕ × Ω) (D : ℝ) : Prop :=
  ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
    (x.1 : ℝ) * (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - excessLoss q B.p B.w₀ w)^2 ≤
      D * excessLoss q B.p B.w₀ w

/-- A nondegenerate resolution and its analytic likelihood quotients.
One choice works for all temperatures, observations and sample sizes. -/
structure Atlas where
  R : NondegenerateResolutionAtlas (excessLoss q B.p B.w₀) B.φ B.W
  L : R.toResolutionAtlas.AnalyticResolvedLikelihood 2 q (logDensityRatio B.p B.w₀)

/-- Resolution of a basin from its standing and zero-set hypotheses. -/
theorem has_atlas : Nonempty B.Atlas := by
  have h := B.standing
  have hI := h.conditionI
  obtain ⟨U, hU, hWU, hK⟩ := h.analyticOnNhd_excessLoss
  obtain ⟨hKg, hφg, hvol⟩ := B.zeroSet
  obtain ⟨R₀⟩ := exists_nondegenerateResolutionAtlas h.compact B.prior hU hWU
    hK h.rfv.excessLoss_nonneg h.mem (excessLoss_self q B.p B.w₀) hKg hφg hvol
  let R := R₀.toResolutionAtlas
  obtain ⟨C, hC, hsq⟩ := h.rfv.exists_integral_sq_le_inv_mul
  have hcont : ∀ᵐ x ∂q, ∀ α, Continuous fun u : cube B.d (R.b α) =>
      logDensityRatio B.p B.w₀ x (R.g α u) := by
    filter_upwards [h.continuousOn] with x hx α
    exact hx.comp_continuous ((R.g_analytic α).continuousOn.comp_continuous
      continuous_subtype_val fun u => u.2) fun u => R.g_mapsTo α u.2
  obtain ⟨L⟩ := R.exists_analyticResolvedLikelihood hI.two_le (fun _ => rfl)
    hI.ls_analytic hC hsq hcont
  exact ⟨⟨R₀,L⟩⟩

/-- Uniform integrability of the squared chart maximum. The local
expansions are transported to the disjoint union of cubes. -/
theorem Atlas.chart_uniform {B : Basin q} (A : B.Atlas) {Ω' : Type*} [MeasurableSpace Ω']
    {P' : Measure Ω'} [IsProbabilityMeasure P'] (hiid : IsIIDSample q Xs P)
    (E : EmpiricalProcessLimit q (fun x (u : (α : A.R.ι) × cube B.d (A.R.b α)) =>
      A.L.a u.1 x u.2) Xs P P') :
    UniformIntegrable (fun n ω => ‖E.Ψ n ω‖ ^ 2) 1 P := by
  let : MetricSpace ((α : A.R.ι) × cube B.d (A.R.b α)) := Metric.Sigma.metricSpace
  refine Uniform.process E hiid
    (Eventually.of_forall fun x => continuous_sigma fun α => (A.L.a α x).continuous) ?_
  rintro ⟨α, u⟩
  obtain ⟨S, ho, hu, F, -⟩ := A.L.loc α u
  let j v := (⟨α, v⟩ : (a : A.R.ι) × cube B.d (A.R.b a))
  have hj : ∀ v ∈ S, ∀ w ∈ S, dist (j v) (j w) = dist v w :=
    fun v _ w _ => A.R.toResolutionAtlas.sigma_dist_same α v w
  exact ⟨j '' S, isOpenMap_sigmaMk _ ho, ⟨u, hu, rfl⟩, ⟨F.image j hj _ (fun _ _ _ => rfl)⟩⟩

/-- Self-normalized empirical loss on a singular model with arbitrary
observation space. The statistic is the sum of squared sup norms on
the resolved charts and on the tail. No exponent higher than two or
extra hypothesis on uniform fluctuations is needed. -/
theorem deviation_uniform (hiid : IsIIDSample q Xs P) :
    ∃ D : ℕ × Ω → ℝ, Tight P D ∧ (∀ x, 0 ≤ D x) ∧
      UniformIntegrable (fun n ω => D (n, ω)) 1 P ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → B.Deviation Xs (n, ω) (D (n, ω)) := by
  have h := B.standing
  have hI := h.conditionI
  obtain ⟨⟨R₀,L⟩⟩ := B.has_atlas
  let R := R₀.toResolutionAtlas
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P₁, hP₁, ⟨E⟩⟩ := L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  obtain ⟨P₂, hP₂, ⟨T⟩⟩ := hI.exists_tail_empiricalProcessLimit h.compact
    (fun w => (measurable_uncurry_logDensityRatio h.measurable B.w₀).comp
      (measurable_id.prodMk measurable_const)) h.continuousOn R.δ_pos hm hl hiid.indep
  let K := excessLoss q B.p B.w₀
  let A := {w // w ∈ B.W ∧ R.δ ≤ K w}
  have : CompactSpace A := isCompact_iff_compactSpace.mp (hI.isCompact_tail h.compact R.δ)
  refine ⟨_, (tight_sq_norm E.tendsto).add (tight_sq_norm T.tendsto),
    fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _), ?_, ?_⟩
  · have he := Atlas.chart_uniform (B := B) ⟨R₀, L⟩ hiid E
    have ht := Uniform.analytic (W := {w | w ∈ B.W ∧ R.δ ≤ K w})
      (g := fun x w => logDensityRatio B.p B.w₀ x w / √(K w))
      (hI.isCompact_tail h.compact R.δ) T hiid
      (hI.ae_continuousOn_tail h.continuousOn R.δ_pos) (hI.lsValuedAnalytic_tail R.δ_pos)
    exact Uniform.add he ht
  have hco := atlas_cover R h.compact B.prior
  refine ae_all_iff.mpr fun n => ae_all_iff.mpr fun hn => ?_
  have hci := ae_all_iff.mpr fun α =>
    L.toResolvedLikelihood.empiricalLoss_comp_g Xs hm hl hn α
  filter_upwards [hci, L.toResolvedLikelihood.ae_chartProcess_eq E n, T.Ψ_ae_eq n]
    with ω hω hE hT
  filter_upwards [hco, ae_restrict_mem h.compact.measurableSet] with w hw hw' hp
  have hk : 0 ≤ K w := h.rfv.excessLoss_nonneg w hw'
  rcases hw hp with ⟨α, u, rfl⟩ | ht
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (sq_nonneg ‖T.Ψ n ω‖)) hk)
    change (n : ℝ) * (empiricalLoss (logDensityRatio B.p B.w₀) Xs n ω (R.g α u) -
      K (R.g α u)) ^ 2 ≤ ‖E.Ψ n ω‖ ^ 2 * K (R.g α u)
    rw [hω α u, hE, show K (R.g α u) = _ from R.monomial α u u.2, Finset.prod_pow_two_mul]
    refine on_chart hn _ _ _ ?_
    simpa only [Pi.neg_apply, ContinuousMap.neg_apply, abs_neg, Real.norm_eq_abs,
      ResolutionAtlas.toChartFunctions_apply] using (ContinuousMap.norm_coe_le_norm
        (E.Ψ n ω) ⟨α, u⟩)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
      (sq_nonneg ‖E.Ψ n ω‖)) hk)
    have he : T.Ψ n ω ⟨w, hw', ht⟩ = tailProcess K (logDensityRatio B.p B.w₀) Xs n ω w := by
      rw [hT, tailProcess_eq_empiricalProcess (q := q) (K := K)
        (f := logDensityRatio B.p B.w₀) (fun _ => rfl)]
      rfl
    have hb := ContinuousMap.norm_coe_le_norm (T.Ψ n ω) ⟨w, hw', ht⟩
    rw [he, Real.norm_eq_abs, tailProcess, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hb
    have hn' : (n : ℝ) ≠ 0 := by positivity
    change (n : ℝ) * ((∑ i ∈ Finset.range n, logDensityRatio B.p B.w₀ (Xs i ω) w) / n -
      K w) ^ 2 ≤ ‖T.Ψ n ω‖ ^ 2 * K w
    rw [div_sub' hn']
    exact on_tail hn (R.δ_pos.trans_le ht) _ _ hb


theorem deviation_tight (hiid : IsIIDSample q Xs P) :
    ∃ D : ℕ × Ω → ℝ, Tight P D ∧ (∀ x, 0 ≤ D x) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → B.Deviation Xs (n, ω) (D (n, ω)) := by
  obtain ⟨D, ht, hp, -, h⟩ := B.deviation_uniform hiid
  exact ⟨D, ht, hp, h⟩

private theorem optimized {n d K V W : ℝ}
    (hn : 0 < n) (hK : 0 ≤ K) (hv : 0 < V) (hw : 0 ≤ W)
    (h : ∀ r : ℝ, 0 < r → n * |d| ≤ n / (2 * r) * (V * K) + r * W / 8) :
    n * d ^ 2 ≤ V * W / 4 * K := by
  rcases eq_or_lt_of_le hK with rfl | hp
  · have hd : d = 0 := by
      by_contra hd
      let r := n * |d| / (|W| + 1)
      have hr : 0 < r := by unfold r; positivity
      have h' : r * (|W| + 1) = n * |d| := div_mul_cancel₀ _ (by positivity)
      rw [abs_of_nonneg hw] at h'
      linarith [h r hr, mul_nonneg hr.le hw]
    simp [hd]
  by_cases hd : d = 0
  · rw [hd, zero_pow (by decide : 2 ≠ 0), mul_zero]
    positivity
  have hx : 0 < |d| := abs_pos.mpr hd
  have hu := h (V * K / |d|) (by positivity)
  field_simp at hu
  rw [← sq_abs d]
  linarith

open Frequencies

/-- On a finite alphabet the common frequency error gives a pathwise
version, simultaneously over all basins on that alphabet. -/
theorem deviation_count [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (B : Basin q) (V : ℝ), B.MomentBound V → ∀ n : ℕ, 0 < n →
      B.Deviation Xs (n, ω) (V * (weight q * countError q Xs n ω) / 4) := by
  filter_upwards [simultaneous hiid] with ω hω B V hv n hn
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw _
  have hn' : 0 < (n : ℝ) := by positivity
  refine optimized hn' (B.standing.rfv.excessLoss_nonneg w hw) hv.pos
    (mul_nonneg (weight_nonneg _) ((Frequencies.noise hiid).nonneg _ _)) ?_
  intro r hr
  have he := hω n hn (fun x => logDensityRatio B.p B.w₀ x w) r hr
  have hu := mul_le_mul_of_nonneg_left (hv.bound w hw) (show (0:ℝ) ≤ n / (2*r) by positivity)
  rw [← abs_of_pos hn', ← abs_mul]
  simp only [empiricalExcessLoss, abs_of_pos hn', mul_sub, mul_div_cancel₀ _ hn'.ne']
  refine he.trans (add_le_add hu ?_)
  exact le_of_eq (by ring)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
/-- Convert relative squared error into an envelope with arbitrary
relative slack and additive error D/(4ε). -/
theorem Deviation.envelope {x : ℕ × Ω} {D : ℝ} (hd : B.Deviation Xs x D)
    (hp : 0 ≤ D) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
      |x.1 * (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - excessLoss q B.p B.w₀ w)| ≤
        ε * x.1 * excessLoss q B.p B.w₀ w + D / (4 * ε) := by
  filter_upwards [hd, ae_restrict_mem B.standing.compact.measurableSet] with w hw hw' hφ
  let a := (x.1 : ℝ) * excessLoss q B.p B.w₀ w
  let z := (x.1 : ℝ) * (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - excessLoss q B.p B.w₀ w)
  have ha : 0 ≤ a := mul_nonneg (Nat.cast_nonneg _) (B.standing.rfv.excessLoss_nonneg w hw')
  have hz : z ^ 2 ≤ D * a := by
    unfold a z
    rw [mul_pow]
    linarith [mul_le_mul_of_nonneg_left (hw hφ) (Nat.cast_nonneg (α := ℝ) x.1)]
  rw [mul_assoc]
  change |z| ≤ ε * a + D / (4 * ε)
  have hr : 0 ≤ ε * a + D / (4 * ε) := by positivity
  refine (sq_le_sq₀ (abs_nonneg _) hr).mp ?_
  rw [sq_abs]
  field_simp
  nlinarith [sq_nonneg (4 * ε ^ 2 * a - D), mul_le_mul_of_nonneg_left hz (sq_nonneg ε)]

/-! ## A sharp leading constant -/

/-- Population partition function at effective sample size s. -/
def population (s : ℝ) :=
  SingularLearningTheory.laplaceIntegral (excessLoss q B.p B.w₀) B.φ B.W 1 s

/-- Empirical partition function after factoring out the likelihood
of the reference parameter. -/
def relative (β : ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  normalizedEvidence B.p B.w₀ B.W B.φ β Xs x.1 x.2

/-- Use the constant-carrying conclusion of [Wat09, Theorem 7.1(1)],
with both exponents fixed by the basin. -/
theorem population_limit :
    ∃ A > (0 : ℝ), Tendsto (fun s => B.population s / laplaceScale B.lam B.m s) atTop (𝓝 A) := by
  obtain ⟨_, _, hu, ha⟩ := B.standing.analyticOnNhd_excessLoss
  obtain ⟨A, hA, ht⟩ := tendsto_rpow_div_log_pow_mul_laplaceIntegral
    _ _ _ B.standing.compact (ha.mono hu) B.standing.rfv.excessLoss_nonneg B.prior
    B.zeroSet _ _ B.positive_type.1 B.positive_type.2 B.singularityType 1 one_pos
  refine ⟨A, hA, ht.congr' ?_⟩
  filter_upwards [eventually_gt_atTop 1] with s hs
  have hm : (B.m : ℝ) - 1 = ↑(B.m - 1 : ℕ) := (Nat.cast_pred B.positive_type.2).symm
  rw [population, laplaceScale, hm, rpow_natCast, rpow_neg (one_pos.trans hs).le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

/-- Intrinsic amplitude. This can depend on the prior and geometry
even when the learning coefficient and multiplicity agree. -/
def amplitude := B.population_limit.choose

theorem amplitude_pos : 0 < B.amplitude := B.population_limit.choose_spec.1

theorem amplitude_limit :
    Tendsto (fun s => B.population s / laplaceScale B.lam B.m s) atTop (𝓝 B.amplitude) :=
  B.population_limit.choose_spec.2

section Scaling

variable {α : Type*} {l : Filter α} {s u : α → ℝ} {c : ℝ}

omit [IsProbabilityMeasure q] in
/-- Relative scale limit at a varying positive multiplier. -/
theorem scale_ratio (hs : Tendsto s l atTop) (hu : Tendsto u l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun x => laplaceScale B.lam B.m (s x * u x) / laplaceScale B.lam B.m (s x))
      l (𝓝 (c ^ (-B.lam))) := by
  have hlog : Tendsto (fun x => log (s x * u x) / log (s x)) l (𝓝 1) := by
    have h := (hu.log hc.ne').div_atTop (tendsto_log_atTop.comp hs)
    refine (show Tendsto (fun x => 1 + log (u x) / log (s x)) l (𝓝 1) by
      simpa only [Function.comp_def, add_zero] using h.const_add 1).congr' ?_
    filter_upwards [hs.eventually_gt_atTop 1, hu.eventually (lt_mem_nhds hc)] with x hx hx'
    rw [log_mul (one_pos.trans hx).ne' hx'.ne', add_div, div_self (log_pos hx).ne']
  have ha := hu.rpow_const (p := -B.lam) (Or.inl hc.ne')
  have hb := hlog.rpow_const (p := (B.m : ℝ) - 1) (Or.inl one_ne_zero)
  rw [one_rpow] at hb
  have hh := ha.mul hb
  rw [mul_one] at hh
  refine hh.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 1, hu.eventually (lt_mem_nhds hc),
    (hs.atTop_mul_pos hc hu).eventually_gt_atTop 1] with x hx hu' hxu
  have hx' := one_pos.trans hx
  rw [laplaceScale, laplaceScale, mul_rpow hx'.le hu'.le,
    div_rpow (log_pos hxu).le (log_pos hx).le]
  have hp := (rpow_pos_of_pos hx' (-B.lam)).ne'
  field_simp

theorem population_scaled (hs : Tendsto s l atTop) (hu : Tendsto u l (𝓝 c)) (hc : 0 < c) :
    Tendsto (fun x => B.population (s x * u x) / laplaceScale B.lam B.m (s x))
      l (𝓝 (B.amplitude * c ^ (-B.lam))) := by
  have ht := hs.atTop_mul_pos hc hu
  refine ((B.amplitude_limit.comp ht).mul (B.scale_ratio hs hu hc)).congr' ?_
  filter_upwards [ht.eventually_gt_atTop 1] with x hx
  exact div_mul_div_cancel₀ (laplaceScale_pos hx).ne'

end Scaling

/-- A single good date for evaluating losses and posterior moments. -/
structure Valid (Xs : ℕ → Ω → X) (x : ℕ × Ω) : Prop where
  pos : ∀ i ∈ Finset.range x.1, ∀ w ∈ B.W, 0 < B.p w (Xs i x.2)
  cont : ContinuousOn (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2) B.W

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem ae_valid (hiid : IsIIDSample q Xs P) : ∀ᵐ ω ∂P, ∀ n, B.Valid Xs (n, ω) := by
  filter_upwards [ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae
      (B.standing.pos.and B.standing.continuousOn)] with ω hw n
  exact ⟨fun i _ => (hw i).1, (continuousOn_finsetSum _ fun i _ => (hw i).2).div_const _⟩

omit [IsProbabilityMeasure q] in
theorem integral_exp {f : (Fin B.d → ℝ) → ℝ} (hf : ContinuousOn f B.W) (s : ℝ) :
    IntegrableOn (fun w => exp (-(s * f w)) * B.φ w) B.W :=
  ((continuous_exp.comp_continuousOn (continuousOn_const.mul hf).neg).mul
    B.prior.continuousOn).integrableOn_compact B.standing.compact

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem Deviation.with_slack {x : ℕ × Ω} {D β ε z : ℝ} (hd : B.Deviation Xs x D)
    (hp : 0 ≤ D) (hβ : 0 < β) (hε : 0 < ε) (hu : D / (4 * ε) * β ≤ z) :
    ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
      |x.1 * β * (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - excessLoss q B.p B.w₀ w)| ≤
        ε * (x.1 * β) * excessLoss q B.p B.w₀ w + z := by
  filter_upwards [hd.envelope _ hp hε] with w hw hφ
  rw [mul_comm _ β, mul_assoc, abs_mul, abs_of_pos hβ]
  linarith [mul_le_mul_of_nonneg_left (hw hφ) hβ.le]

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem Deviation.tempered {x : ℕ × Ω} {D β ε : ℝ} (hd : B.Deviation Xs x D)
    (hp : 0 ≤ D) (hβ : 0 < β) (hε : 0 < ε) (h : D * β ≤ ε ^ 2) :
    ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 →
      |x.1 * β * (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - excessLoss q B.p B.w₀ w)| ≤
        ε * (x.1 * β) * excessLoss q B.p B.w₀ w + ε := by
  apply hd.with_slack B hp hβ hε
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

omit [MeasurableSpace Ω] in
/-- Sandwich at one date. No regularity in the choice of temperature
is required. Both bounding partition functions are deterministic
functions of the chosen scale and slack. -/
theorem partition_bounds_with_slack {x : ℕ × Ω} {D β ε z : ℝ} (hv : B.Valid Xs x)
    (hd : B.Deviation Xs x D) (hp : 0 ≤ D) (hβ : 0 < β) (hε : 0 < ε)
    (h : D / (4 * ε) * β ≤ z) :
    exp (-z) * B.population (x.1 * β * (1 + ε)) ≤ B.relative β Xs x ∧
    B.relative β Xs x ≤ exp z * B.population (x.1 * β * (1 - ε)) := by
  let K := excessLoss q B.p B.w₀
  let f := empiricalExcessLoss B.p B.w₀ Xs x.1 x.2
  let t := x.1 * β
  have hf := B.integral_exp hv.cont t
  have hk (s : ℝ) := B.integral_exp B.standing.conditionI.continuousOn_K s
  have hb : ∀ᵐ w ∂volume.restrict B.W,
      exp (-z) * (exp (-(t * (1 + ε) * K w)) * B.φ w) ≤ exp (-(t * f w)) * B.φ w ∧
      exp (-(t * f w)) * B.φ w ≤ exp z * (exp (-(t * (1 - ε) * K w)) * B.φ w) := by
    filter_upwards [hd.with_slack _ hp hβ hε h,
      ae_restrict_mem B.standing.compact.measurableSet] with w hw hw'
    by_cases hz : B.φ w = 0
    · simp [hz]
    have he : |t * (f w - K w)| ≤ ε * t * K w + z := hw hz
    rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
    constructor <;> apply mul_le_mul_of_nonneg_right _ (B.prior.nonneg hw') <;>
      rw [exp_le_exp] <;> linarith [(abs_le.mp he).1, (abs_le.mp he).2]
  simp only [population, SingularLearningTheory.laplaceIntegral, mul_one, ← integral_const_mul]
  exact ⟨integral_mono_ae ((hk _).const_mul _) hf (hb.mono fun _ h => h.1),
    integral_mono_ae hf ((hk _).const_mul _) (hb.mono fun _ h => h.2)⟩

omit [MeasurableSpace Ω] in
theorem partition_bounds {x : ℕ × Ω} {D β ε : ℝ} (hv : B.Valid Xs x)
    (hd : B.Deviation Xs x D) (hp : 0 ≤ D) (hβ : 0 < β) (hε : 0 < ε) (h : D * β ≤ ε ^ 2) :
    exp (-ε) * B.population (x.1 * β * (1 + ε)) ≤ B.relative β Xs x ∧
    B.relative β Xs x ≤ exp ε * B.population (x.1 * β * (1 - ε)) := by
  apply B.partition_bounds_with_slack hv hd hp hβ hε
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

theorem population_antitone : Antitone B.population := by
  intro s t h
  have hi := B.integral_exp B.standing.conditionI.continuousOn_K
  simp only [population, SingularLearningTheory.laplaceIntegral, mul_one]
  refine integral_mono_ae (hi t) (hi s) ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right h
    (B.standing.rfv.excessLoss_nonneg w hw)))) (B.prior.nonneg hw)

private theorem population_bounds {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ a > (0 : ℝ), ∃ c > (0 : ℝ), ∀ᶠ t in atTop,
      a ≤ B.population (t * u) / laplaceScale B.lam B.m t ∧
      B.population (t * l) / laplaceScale B.lam B.m t ≤ c := by
  have hp (z : ℝ) (hz : 0 < z) := mul_pos B.amplitude_pos (rpow_pos_of_pos hz (-B.lam))
  refine ⟨_, half_pos (hp u hu), _, add_pos (hp l hl) one_pos, ?_⟩
  exact ((B.population_scaled tendsto_id tendsto_const_nhds hu).eventually_const_le
    (half_lt_self (hp u hu))).and
    ((B.population_scaled tendsto_id tendsto_const_nhds hl).eventually_le_const (lt_add_one _))

omit [MeasurableSpace Ω] in
/-- Normalize at any large scale t comparable to nβ. This includes
both t = n and t = nβ, with simultaneous control of all temperatures. -/
theorem deviation_error_scaled {l u : ℝ} (hl : 0 < l) (hu : 0 < u) :
    ∃ C T : ℝ, ∀ (x : ℕ × Ω) (β D t : ℝ), B.Valid Xs x → B.Deviation Xs x D →
      0 ≤ D → 0 < β → T ≤ t → t * l ≤ x.1 * β → x.1 * β ≤ t * u →
      |B.energy β Xs x - B.approximation β t Xs x| ≤ C + D * β / 2 := by
  obtain ⟨a, ha, c, hc, he⟩ := B.population_bounds (half_pos hl)
    (mul_pos hu (by norm_num : (0:ℝ) < 1 + 1 / 2))
  obtain ⟨T, hT⟩ := eventually_atTop.mp (he.and (eventually_gt_atTop 1))
  refine ⟨max (-log a) (log c), T, fun x β D t hv hd hp hb ht h₁ h₂ => ?_⟩
  obtain ⟨⟨hL, hU⟩, hs⟩ := hT _ ht
  have hy := laplaceScale_pos (lam := B.lam) (theta := B.m) hs
  have hz := B.partition_bounds_with_slack (z := D * β / 2) hv hd hp hb
    (by norm_num : (0 : ℝ) < 1 / 2) (by apply le_of_eq; ring)
  have hlo := (mul_le_mul_of_nonneg_left (((le_div_iff₀ hy).mp hL).trans
    (B.population_antitone (show x.1 * β * (1 + 1 / 2) ≤ t * (u * (1 + 1 / 2))
      by linarith))) (exp_pos _).le).trans hz.1
  have hup := hz.2.trans (mul_le_mul_of_nonneg_left ((B.population_antitone
    (show t * (l / 2) ≤ x.1 * β * (1 - 1 / 2) by linarith)).trans ((div_le_iff₀ hy).mp hU))
    (exp_pos _).le)
  have hr := mul_pos (exp_pos (-(D * β / 2))) (mul_pos ha hy)
  have ht' := hr.trans_le hlo
  have h₁ := log_le_log hr hlo
  have h₂ := log_le_log ht' hup
  rw [log_mul (exp_pos _).ne' (mul_pos ha hy).ne',log_exp,log_mul ha.ne' hy.ne'] at h₁
  rw [log_mul (exp_pos _).ne' (mul_pos hc hy).ne',log_exp,log_mul hc.ne' hy.ne'] at h₂
  rw [energy,freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem _ _ ht',approximation,fit,abs_le]
  unfold relative at h₁ h₂
  constructor <;> linarith [le_max_left (-log a) (log c),le_max_right (-log a) (log c)]

omit [MeasurableSpace Ω] in
/-- The error at the effective sample size nβ. -/
theorem deviation_error_bound :
    ∃ C T : ℝ, ∀ (x : ℕ × Ω) (β D : ℝ), B.Valid Xs x → B.Deviation Xs x D →
      0 ≤ D → 0 < β → T ≤ x.1 * β →
      |B.energy β Xs x - B.approximation β (x.1 * β) Xs x| ≤ C + D * β / 2 := by
  obtain ⟨C, T, h⟩ := B.deviation_error_scaled (Xs := Xs) one_pos one_pos
  exact ⟨C, T, fun x β D hv hd hp hb ht => h x β D _ hv hd hp hb ht
    (mul_one _).le (mul_one _).symm.le⟩

/-- Control along a filter of dates and observations. It includes both
convergence in probability and pathwise statements. When D is tight,
vanishing temperature and diverging effective sample size suffice. -/
structure Tempering (Xs : ℕ → Ω → X) (l : Filter (ℕ × Ω)) (b : ℕ × Ω → ℝ) : Prop where
  valid : ∀ᶠ x in l, B.Valid Xs x
  scale : Tendsto (fun x => x.1 * b x) l atTop
  small : ∃ D : ℕ × Ω → ℝ, (∀ᶠ x in l, 0 ≤ D x ∧ B.Deviation Xs x (D x)) ∧
    Tendsto (fun x => D x * b x) l (𝓝 0)

variable {B} {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ}

theorem tempering (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    B.Tempering Xs (inProbability P) b := by
  obtain ⟨D, ht, hp, hd⟩ := B.deviation_tight hiid
  refine ⟨eventually_of_ae (Eventually.of_forall fun n =>
    (B.ae_valid hiid).mono fun _ hw => hw n), hs, D, ?_, ht.mul_vanishing hb⟩
  exact eventually_of_ae ((eventually_gt_atTop 0).mono fun n hn =>
    hd.mono fun ω hω => ⟨hp _, hω n hn⟩)

namespace Tempering

section
omit [IsProbabilityMeasure q] [MeasurableSpace Ω]

theorem pos (h : B.Tempering Xs l b) : ∀ᶠ x in l, 0 < b x := by
  filter_upwards [h.scale.eventually_gt_atTop 0] with x hx
  exact pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem mul (h : B.Tempering Xs l b) {a : ℝ} (ha : 0 < a) :
    B.Tempering Xs l (fun x => b x * a) := by
  obtain ⟨D, hd, ht⟩ := h.small
  refine ⟨h.valid, ?_, D, hd, ?_⟩
  · simpa only [mul_assoc] using h.scale.atTop_mul_const ha
  · simpa only [zero_mul, mul_assoc] using ht.mul_const a

/-- This slack also bounds the additive log-kernel error. -/
theorem slack (h : B.Tempering Xs l b) :
    ∃ ε : ℕ × Ω → ℝ, Tendsto ε l (𝓝 0) ∧
      ∀ᶠ x in l, 0 < ε x ∧ ∃ D, 0 ≤ D ∧ B.Deviation Xs x D ∧ D * b x ≤ ε x ^ 2 := by
  obtain ⟨D, hd, ht⟩ := h.small
  refine ⟨fun x => √(D x * b x + (x.1 * b x)⁻¹), ?_, ?_⟩
  · simpa only [Function.comp_def, add_zero, sqrt_zero] using
      (ht.add (tendsto_inv_atTop_zero.comp h.scale)).sqrt
  filter_upwards [hd, h.pos, h.scale.eventually_gt_atTop 0] with x hx hb hs
  have hp := hx.1
  refine ⟨by positivity, D x, hp, hx.2, ?_⟩
  rw [sq_sqrt (by positivity)]
  exact le_add_of_nonneg_right (by positivity)

end

omit [MeasurableSpace Ω]

/-- The random partition function has the *same* leading constant
as the population integral, even along random temperature schedules. -/
theorem relative_limit (h : B.Tempering Xs l b) :
    Tendsto (fun x => B.relative (b x) Xs x / laplaceScale B.lam B.m (x.1 * b x))
      l (𝓝 B.amplitude) := by
  obtain ⟨ε, ht, he⟩ := h.slack
  have hp : Tendsto (fun x => 1 + ε x) l (𝓝 1) := by simpa using ht.const_add 1
  have hm : Tendsto (fun x => 1 - ε x) l (𝓝 1) := by simpa using ht.const_sub 1
  have hl := ((Real.continuous_exp.tendsto _).comp ht.neg).mul
    (B.population_scaled h.scale hp one_pos)
  have hu := ((Real.continuous_exp.tendsto _).comp ht).mul (B.population_scaled h.scale hm one_pos)
  simp only [Function.comp_def, neg_zero, exp_zero, one_rpow, one_mul, mul_one] at hl hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [h.valid, he, h.pos, h.scale.eventually_gt_atTop 1] with x hv hx hb hs
    obtain ⟨he', D, hD, hd, hle⟩ := hx
    have hz := B.partition_bounds hv hd hD hb he' hle
    rw [← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (laplaceScale_pos hs).le
    first | exact hz.1 | exact hz.2

theorem positive (h : B.Tempering Xs l b) : ∀ᶠ x in l, 0 < B.relative (b x) Xs x := by
  filter_upwards [h.relative_limit.eventually (lt_mem_nhds B.amplitude_pos),
    h.scale.eventually_gt_atTop 1] with x hx hs
  exact (div_pos_iff_of_pos_right (laplaceScale_pos hs)).mp hx

/-- Ratios at constant multiples of the current temperature lose
both the prior constant and the multiplicity correction. -/
theorem ratio (h : B.Tempering Xs l b) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => B.relative (b x * a) Xs x / B.relative (b x) Xs x)
      l (𝓝 (a ^ (-B.lam))) := by
  have hg := (h.mul ha).relative_limit
  simp only [← mul_assoc] at hg
  have hh := (hg.div h.relative_limit B.amplitude_pos.ne').mul
    (B.scale_ratio h.scale tendsto_const_nhds ha)
  rw [div_self B.amplitude_pos.ne', one_mul] at hh
  refine hh.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1,
    (h.scale.atTop_mul_const ha).eventually_gt_atTop 1] with x hs hs'
  have hp := (laplaceScale_pos (lam := B.lam) (theta := (B.m:ℝ)) hs).ne'
  have hp' := (laplaceScale_pos (lam := B.lam) (theta := (B.m:ℝ)) hs').ne'
  have cancel (u v a c : ℝ) (ha : a ≠ 0) (hc : c ≠ 0) :
      u / a / (v / c) * (a / c) = u / v := by
    by_cases hv : v = 0
    · simp [hv]
    field_simp
  exact cancel _ _ _ _ hp' hp

/-- An order-one deterministic correction at the effective scale.
The potentially much larger empirical reference term is retained
inside the approximation. -/
theorem energy_limit (h : B.Tempering Xs l b) :
    Tendsto (fun x => B.energy (b x) Xs x - B.approximation (b x) (x.1 * b x) Xs x)
      l (𝓝 (-log B.amplitude)) := by
  refine (h.relative_limit.log B.amplitude_pos.ne').neg.congr' ?_
  filter_upwards [h.valid, h.positive, h.scale.eventually_gt_atTop 1] with x hv hp hs
  rw [log_div hp.ne' (laplaceScale_pos hs).ne', energy,
    freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet hv.pos
      B.standing.mem _ _ hp, approximation, relative, fit]
  ring

/-- Free energy per effective observation tracks any limiting
reference fit. This also orders unequal losses under adaptive cooling. -/
theorem energy_scale (h : B.Tempering Xs l b) {r : ℝ}
    (hr : Tendsto (B.fit Xs) l (𝓝 r)) :
    Tendsto (fun x => B.energy (b x) Xs x / (x.1 * b x)) l (𝓝 r) := by
  have hl := Profile.log_div.comp h.scale
  have hh := (Profile.log_div.comp (tendsto_log_atTop.comp h.scale)).mul hl
  have hp := (hl.const_mul (-B.lam)).add (hh.const_mul ((B.m : ℝ) - 1))
  have ht := ((h.energy_limit.div_atTop h.scale).add hr).sub hp
  simp only [mul_zero, add_zero, zero_add, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1] with x hx
  have hs := one_pos.trans hx
  simp only [Function.comp_def, approximation, laplaceScale,
    log_mul (rpow_pos_of_pos hs _).ne' (rpow_pos_of_pos (log_pos hx) _).ne',
    log_rpow hs, log_rpow (log_pos hx), div_mul_div_cancel₀ (log_pos hx).ne']
  have he : b x * (x.1 * B.fit Xs x) / (x.1 * b x) = B.fit Xs x := by
    rw [← mul_assoc, mul_comm (b x), mul_div_cancel_left₀ _ hs.ne']
  rw [sub_div, sub_div, he]
  ring

end Tempering

/-- Sharp free-energy expansion on arbitrary observation spaces
when the inverse temperature tends to zero. The reference remains
empirical, and the effective scale nβ must diverge. -/
theorem tempered_free_energy (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    TendstoInMeasure P (fun n ω => B.energy (b (n, ω)) Xs (n, ω) -
      B.approximation (b (n, ω)) (n * b (n, ω)) Xs (n, ω))
      atTop (fun _ => -log B.amplitude) :=
  (tendsto_inProbability_iff (f := fun x => B.energy (b x) Xs x -
    B.approximation (b x) (x.1 * b x) Xs x)).mp (B.tempering hiid hb hs).energy_limit

/-- On a finite observation space, a single probability-one event
works for all basins and all schedules no larger than the inverse
logarithmic scale asymptotically, even schedules chosen using the
observed trajectory. -/
theorem ae_tempering_all [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (B : Basin q) (b : ℕ × Ω → ℝ) (c : ℝ),
      Tendsto (fun n => b (n, ω) * log n) atTop (𝓝 c) →
      Tendsto (fun n => n * b (n, ω)) atTop atTop →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) b := by
  let := Fintype.ofFinite X
  have h := Frequencies.noise hiid
  filter_upwards [Frequencies.regular hiid, deviation_count hiid, h.log_ratio]
    with ω hu hd he B b c hc ht
  obtain ⟨V, hv⟩ := B.exists_momentBound
  have hw (n : ℕ) : B.Valid Xs (n,ω) := by
    have hh (i : ℕ) := ae_iff_of_countable.mp
      (B.standing.pos.and B.standing.continuousOn) _ (hu.support i)
    exact ⟨fun i _ => (hh i).1, (continuousOn_finsetSum _ fun i _ => (hh i).2).div_const _⟩
  refine ⟨eventually_map.mpr (Eventually.of_forall hw), tendsto_map' ht,
    fun x => V * (weight q * countError q Xs x.1 x.2) / 4, eventually_map.mpr ?_, tendsto_map' ?_⟩
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact ⟨div_nonneg (mul_nonneg hv.pos.le
      (mul_nonneg (weight_nonneg _) (h.nonneg n ω))) (by norm_num), hd B V hv n hn⟩
  have hh := (he.mul hc).const_mul (V * weight q / 4)
  rw [zero_mul, mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  simp only [Function.comp_def]
  field_simp

theorem ae_tempering [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (b : ℕ × Ω → ℝ) (c : ℝ),
      Tendsto (fun n => b (n, ω) * log n) atTop (𝓝 c) →
      Tendsto (fun n => n * b (n, ω)) atTop atTop →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) b :=
  (ae_tempering_all hiid).mono fun _ h => h B

/-- Inverse logarithmic schedule used in Watanabe's WBIC. -/
def invLog (a : ℝ) (x : ℕ × Ω) := a / log x.1

section
omit [MeasurableSpace Ω]

theorem invLog_zero (a : ℝ) (hn : Tendsto Prod.fst l atTop) :
    Tendsto (invLog a) l (𝓝 0) :=
  tendsto_const_nhds.div_atTop (Profile.log_top.comp hn)

theorem invLog_mul (a : ℝ) (hn : Tendsto Prod.fst l atTop) :
    Tendsto (fun x => invLog a x * log x.1) l (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Profile.log_top.comp hn).eventually_gt_atTop 0] with x hx
  exact (div_mul_cancel₀ _ (ne_of_gt hx)).symm

theorem invLog_scale {a : ℝ} (ha : 0 < a) (hn : Tendsto Prod.fst l atTop) :
    Tendsto (fun x => x.1 * invLog a x) l atTop := by
  have h := Profile.log_div.comp (tendsto_natCast_atTop_atTop.comp hn)
  have hp : ∀ᶠ x in l, 0 < log x.1 / (x.1 : ℝ) := by
    filter_upwards [hn.eventually (eventually_gt_atTop 1)] with x hx
    exact div_pos (log_pos (by exact_mod_cast hx)) (by positivity)
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨h, hp⟩)
  refine (ht.atTop_mul_const ha).congr fun x => ?_
  simp only [Function.comp_def, inv_div, invLog]
  ring

end

theorem tempering_invLog (B : Basin q) (hiid : IsIIDSample q Xs P) {a : ℝ} (ha : 0 < a) :
    B.Tempering Xs (inProbability P) (invLog a) :=
  B.tempering hiid (invLog_zero a horizon) (invLog_scale ha horizon)

theorem ae_tempering_invLog [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, 0 < a →
      B.Tempering Xs (Filter.map (fun n => (n, ω)) atTop) (invLog a) := by
  filter_upwards [B.ae_tempering hiid] with ω hw a ha
  have hn : Tendsto Prod.fst (Filter.map (fun n : ℕ => (n, ω)) atTop) atTop :=
    tendsto_map' tendsto_id
  refine hw _ a ?_ (tendsto_map'_iff.mp (invLog_scale ha hn))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n h
  exact (div_mul_cancel₀ a h.ne').symm

section
omit [MeasurableSpace Ω]

/-- Multiplicatively sharp posterior comparisons, uniformly in the
prior odds and in the nonnegative quantity being estimated. -/
theorem tempered_posterior {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
    (h : ∀ i, (D i).Tempering Xs l b) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x in l, PosteriorBounds (exp ε) (energies D (b x) Xs x)
      (fun i => (D i).approximation (b x) (x.1 * b x) Xs x - log (D i).amplitude) := by
  have ht (i : I) := ((h i).energy_limit.add_const (log (D i).amplitude)).abs
  simp only [neg_add_cancel, abs_zero] at ht
  filter_upwards [eventually_all.mpr fun i =>
    (ht i).eventually (gt_mem_nhds (half_pos he))] with x hx
  refine posterior_bounds fun i j => ?_
  simp only [energies]
  have hg (a b c d e f : ℝ) (h₁ : |a - b + c| < ε/2) (h₂ : |d - e + f| < ε/2) :
      |a - d - (b - c - (e - f))| ≤ ε := by
    rw [show a - d - (b - c - (e - f)) = (a - b + c) - (d - e + f) by ring]
    exact (abs_sub _ _).trans (by linarith)
  exact hg _ _ _ _ _ _ (hx i) (hx j)

/-- The effective penalty in the inverse logarithmic window.
Its log-log coefficient depends on λ as well as multiplicity. -/
def logCenter (B : Basin q) (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  b x * (x.1 * B.fit Xs x) + B.lam * log x.1 - (B.lam + B.m - 1) * log (log x.1)

/-- The order-one correction in the WBIC window, even for a
sample-dependent inverse temperature asymptotic to a / log n. -/
theorem logCenter_limit (h : B.Tempering Xs l b) (hn : Tendsto Prod.fst l atTop)
    {a : ℝ} (ha : 0 < a) (hb : Tendsto (fun x => b x * log x.1) l (𝓝 a)) :
    Tendsto (fun x => B.energy (b x) Xs x - B.logCenter b Xs x)
      l (𝓝 (B.lam * log a - log B.amplitude)) := by
  have ht : Tendsto (fun x => log x.1) l atTop := Profile.log_top.comp hn
  have he : ∀ᶠ x in l, log (x.1 * b x) = log x.1 - log (log x.1) + log (b x * log x.1) := by
    filter_upwards [h.pos, ht.eventually_gt_atTop 0,
      hn.eventually (eventually_gt_atTop 0)] with x hp hl hn'
    change 0 < log x.1 at hl
    rw [log_mul (by positivity) hp.ne', log_mul hp.ne' hl.ne']
    ring
  have hr : Tendsto (fun x => log (x.1 * b x) / log x.1) l (𝓝 1) := by
    have hv := ((tendsto_const_nhds (x := (1:ℝ))).sub
      (Profile.logLog_div_log.comp hn)).add ((hb.log ha.ne').div_atTop ht)
    rw [sub_zero, add_zero] at hv
    refine hv.congr' ?_
    filter_upwards [he, ht.eventually_gt_atTop 0] with x hx hl
    simp only [Function.comp_def, hx, add_div, sub_div, div_self (ne_of_gt hl)]
  have hs := h.energy_limit.add (((hb.log ha.ne').const_mul B.lam).sub
    ((hr.log one_ne_zero).const_mul ((B.m : ℝ) - 1)))
  rw [log_one, mul_zero, sub_zero, neg_add_eq_sub] at hs
  refine hs.congr' ?_
  filter_upwards [he, h.scale.eventually_gt_atTop 1,
    ht.eventually_gt_atTop 0] with x hx hs hl
  have hp := one_pos.trans hs
  rw [approximation, logCenter, laplaceScale,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hs) _).ne',
    log_rpow hp, log_rpow (log_pos hs), log_div (log_pos hs).ne' (ne_of_gt hl), hx]
  ring

/-- A critical window for any pair within a finite competition.
The amplitude ratio can select between otherwise identical penalties. -/
theorem logCenter_odds {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
    {i j : I} (hi : (D i).Tempering Xs l b) (hj : (D j).Tempering Xs l b)
    (hn : Tendsto Prod.fst l atTop)
    {a : ℝ} (ha : 0 < a) (hb : Tendsto (fun x => b x * log x.1) l (𝓝 a))
    (v : ℕ × Ω → I → ℝ) {z : ℝ}
    (hz : Tendsto (fun x => (D j).logCenter b Xs x + v x j -
      ((D i).logCenter b Xs x + v x i)) l (𝓝 z)) :
    Tendsto (fun x => posterior (energies D (b x) Xs x + v x) i /
      posterior (energies D (b x) Xs x + v x) j) l
        (𝓝 (exp z * (D i).amplitude / (D j).amplitude * a ^ ((D j).lam - (D i).lam))) := by
  have hr := (hz.add ((logCenter_limit hj hn ha hb).sub (logCenter_limit hi hn ha hb))).rexp
  rw [show z + ((D j).lam * log a - log (D j).amplitude -
    ((D i).lam * log a - log (D i).amplitude)) = z + log (D i).amplitude -
      log (D j).amplitude + log a * ((D j).lam - (D i).lam) by ring, exp_add,
    exp_sub, exp_add, exp_log (D i).amplitude_pos, exp_log (D j).amplitude_pos,
    ← rpow_def_of_pos ha] at hr
  refine hr.congr fun x => ?_
  rw [odds, Pi.add_apply, Pi.add_apply, energies, energies]
  congr 1
  ring

end

end Basin

end Rati.SLT.Phase
