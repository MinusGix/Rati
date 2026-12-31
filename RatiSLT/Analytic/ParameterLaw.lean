/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PosteriorKernel
import RatiSLT.Analytic.WeakLaws

/-!
# The empirical posterior as a random measure

The normalized empirical measure converges in distribution to the
projection of the tilted essential face. The same field is used
jointly with any side statistic, including an adaptive temperature.
The zero temperature-parameter endpoint is deterministic as soon
as effective time diverges. We identify the exact support of every
tilt by the local RLCT and multiplicity, without reference to charts.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped NNReal ENNReal
attribute [local instance] WeakLaws.weakMetric WeakLaws.secondCountable WeakLaws.borelSpace

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  (B : Basin q) {Xs : ℕ → Ω → X} {x : ℕ × Ω}

open scoped Classical in
/-- Probability-valued version of the [Wat09] posterior. The fallback
at an invalid sample is irrelevant on a common full-measure set at
every horizon and for every temperature. -/
def parameterLaw (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :
    ProbabilityMeasure (Fin B.d → ℝ) :=
  if h : B.Valid Xs x then
    ⟨posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2, h.probability β⟩
  else ⟨Measure.dirac B.w₀, inferInstance⟩

theorem parameterLaw_eq (hv : B.Valid Xs x) (β : ℝ) :
    (B.parameterLaw Xs x β : Measure (Fin B.d → ℝ)) =
      posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 := by
  erw [parameterLaw, dite_eq_left hv]
  rfl

/-- Test the normalized empirical parameter law by a raw posterior
cost. Both sides use the same data. -/
theorem parameterLaw_test (hv : B.Valid Xs x) (β : ℝ) (g : (Fin B.d → ℝ) → ℝ) :
    ∫ w, g w ∂(B.parameterLaw Xs x β : Measure (Fin B.d → ℝ)) =
      temperedCost B.p B.W B.φ g β Xs x.1 x.2 := by
  have he := evidence_eq_exp_mul_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem
  rw [B.parameterLaw_eq hv, Atlas.integral_ratio, temperedCost, he, he,
    mul_div_mul_left _ _ (exp_pos _).ne']
  rfl

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure q] {b : ℕ × Ω → ℝ} {β : ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
private theorem raw_measurable (hx : ∀ i, Measurable (Xs i))
    (n : ℕ) {c : Ω → ℝ} (hc : Measurable c) :
    Measurable (fun ω => posteriorMeasure B.p B.w₀ B.W B.φ (c ω) Xs n ω) := by
  let μ := priorMeasure B.φ B.W
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  let f := fun ω w => exp (-(n * c ω * empiricalExcessLoss B.p B.w₀ Xs n ω w))
  have hm : Measurable (uncurry f) :=
    (((hc.comp measurable_fst).const_mul (n:ℝ)).mul (measurable_uncurry_empiricalLoss
      (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀) hx n)).neg.exp
  have he (ω : Ω) : normalizedEvidence B.p B.w₀ B.W B.φ (c ω) Xs n ω = ∫ w, f ω w ∂μ :=
    (BayesGibbs.integral_exp_restricted_prior B.standing.compact.measurableSet
      (fun _ => B.prior.nonneg) B.prior_integrable _).symm
  refine Measure.measurable_of_measurable_coe _ fun s hs => ?_
  simp only [posteriorMeasure, he, smul_apply, smul_eq_mul, withDensity_apply _ hs]
  exact (hm.stronglyMeasurable.integral_prod_right.measurable.ennreal_ofReal.inv).mul
    (Measurable.lintegral_prod_right hm.ennreal_ofReal)

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
/-- Measurability in the weak topology at a data-dependent temperature. -/
theorem parameterLaw_measurable (hiid : IsIIDSample q Xs P) (n : ℕ)
    {c : Ω → ℝ} (hc : AEMeasurable c P) :
    AEMeasurable (fun ω => B.parameterLaw Xs (n, ω) (c ω)) P := by
  have hm : AEMeasurable (fun ω => (B.parameterLaw Xs (n, ω) (c ω) :
      Measure (Fin B.d → ℝ))) P := by
    refine (B.raw_measurable (fun i => (hiid.measurePreserving i).measurable) n
      hc.measurable_mk).aemeasurable.congr ?_
    filter_upwards [B.ae_valid hiid, hc.ae_eq_mk] with ω hv he
    rw [B.parameterLaw_eq (hv n), he]
  exact hm.subtype_mk (s := {μ | IsProbabilityMeasure μ})
    (hfs := fun ω => (B.parameterLaw Xs (n, ω) (c ω)).property)

namespace Atlas

variable {B} (A : B.Atlas)

/-- Effective time can be random. The good event handles all
temperatures in the window simultaneously. -/
theorem prokhorov_rate (hiid : IsIIDSample q Xs P) (U : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C > (0 : ℝ), ∃ R > (1 : ℝ), ∀ᶠ n : ℕ in atTop,
      P.real {ω | ¬∀ u : ℝ, 0 < u → u ≤ U → R ≤ n * u →
        levyProkhorovDist (B.parameterLaw Xs (n, ω) u : Measure (Fin B.d → ℝ))
          (A.kernel (√u • A.field Xs (n, ω)) : Measure (Fin B.d → ℝ)) ≤
            √(C / log (n * u))} ≤ ε := by
  obtain ⟨M,hm,D,hd,h⟩ := A.control hiid hε
  obtain ⟨C,hc,hC⟩ := A.kernel_rate (Xs := Xs) hm hd U 1 1
  obtain ⟨R,hR⟩ := eventually_atTop.1
    ((hC.and (tendsto_log_atTop.eventually_ge_atTop (C+1))).and (eventually_gt_atTop 1))
  have hr : 1 < R := (hR R le_rfl).2
  refine ⟨C+1, by positivity, R, hr, ?_⟩
  filter_upwards [h] with n hn
  refine (measureReal_mono ?_).trans hn
  intro ω hw hv
  apply hw
  intro u hp hu ht
  obtain ⟨⟨he,hl⟩,ht'⟩ := hR _ ht
  have hlt := log_pos ht'
  have hs : 0 < (C+1)/log (n*u) := by positivity
  refine WeakLaws.prokhorov_le (sqrt_pos.mpr hs)
    (sqrt_le_one.mpr ((div_le_one hlt).mpr hl)) fun g hg hg' => ?_
  rw [B.parameterLaw_eq hv.valid, sq_sqrt hs.le]
  exact (he (n, ω) u _ rfl hp hu hv g (fun w _ => hg w) hg'.lipschitzOnWith).trans
    (div_le_div_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hlt.le)

/-- Random-temperature posterior approximation. Neither a deterministic
bound nor measurability of the temperature is needed for this step. -/
theorem parameter_error (hiid : IsIIDSample q Xs P) (hb : Tight P b)
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    Tendsto (fun x => dist (A.kernel (√(b x) • A.field Xs x))
      (B.parameterLaw Xs x (b x))) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun δ hδ => eventually_inProbability.mpr fun ε hε => ?_
  obtain ⟨U, hU⟩ := hb _ (half_pos hε)
  obtain ⟨C, hc, R, hr, hR⟩ := A.prokhorov_rate hiid U (half_pos (half_pos hε))
  have he : Tendsto (fun x => √(C / log (x.1 * b x))) (inProbability P) (𝓝 0) := by
    simpa only [sqrt_zero, comp_apply] using (tendsto_const_nhds (x := C) |>.div_atTop
      (tendsto_log_atTop.comp ht)).sqrt
  have ha := eventually_inProbability.mp
    ((ht.eventually_ge_atTop R).and (he.eventually (gt_mem_nhds hδ))) _ (half_pos (half_pos hε))
  filter_upwards [hU, hR, ha] with n hu hqr hf
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hu ((measureReal_union_le _ _).trans (add_le_add hqr hf))).trans_eq
      (by rw [add_halves, add_halves])))
  intro ω hx
  by_contra h
  have hn := not_or.mp h
  have hn' := not_or.mp hn.2
  obtain ⟨h₁,h₂⟩ := not_not.mp hn'.2
  have hp : 0 < b (n, ω) := pos_of_mul_pos_right (zero_lt_one.trans (hr.trans_le h₁))
    (Nat.cast_nonneg _)
  apply hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  exact lt_of_le_of_lt (not_not.mp hn'.1 _ hp
    ((le_abs_self _).trans (not_lt.mp hn.1)) h₁) h₂

/-- Replacing a random temperature converging in probability by its
limit in the field kernel. This works at β = 0 as well. -/
theorem parameter_fixed (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 β))
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    Tendsto (fun x => dist (A.kernel (√β • A.field Xs x)) (B.parameterLaw Xs x (b x)))
      (inProbability P) (𝓝 0) := by
  have hv : Tight P b := Tight.bounded (hb.abs.eventually_le_const (lt_add_one _))
  have he := A.parameter_error hiid hv ht
  obtain ⟨μ, hμ, h⟩ := A.field_weak hiid
  refine tendsto_def.mpr fun s hs => Thermal.transfer h fun z l hl hz => ?_
  have hz' : Tendsto (A.field Xs) l (𝓝 z) := hz
  have h₁ := A.continuous_kernel.continuousAt.tendsto.comp
    ((hb.mono_left hl).sqrt.smul hz')
  have h₂ := A.continuous_kernel.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x := √β)).smul hz')
  have h₃ := h₂.dist h₁
  rw [dist_self] at h₃
  have h₄ := h₃.add (he.mono_left hl)
  rw [zero_add] at h₄
  exact (squeeze_zero (fun _ => dist_nonneg) (fun _ => dist_triangle _ _ _) h₄).eventually hs

/-- Joint random-measure version. The first coordinate can include
any additional correlated statistic. The temperature can have a
random weak limit, including an atom at zero. -/
theorem parameter_joint {Y E : Type*} [MeasurableSpace Y] [MetricSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Q : Measure Y} [IsProbabilityMeasure Q] {F : ℕ → Ω → E}
    {Z : Y → E × ℝ × A.R.ChartFunctions}
    (hiid : IsIIDSample q Xs P) (hb : Tight P b)
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop)
    (h : TendstoInDistribution (fun n ω => (F n ω, b (n, ω), A.field Xs (n, ω)))
      atTop Z (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (F n ω, B.parameterLaw Xs (n, ω) (b (n, ω))))
      atTop (fun y => ((Z y).1, A.kernel (√(Z y).2.1 • (Z y).2.2))) (fun _ => P) Q := by
  let f (v : E × ℝ × A.R.ChartFunctions) := (v.1, A.kernel (√v.2.1 • v.2.2))
  have hf : Continuous f := continuous_fst.prodMk (A.continuous_kernel.comp
    (continuous_snd.fst.sqrt.smul continuous_snd.snd))
  refine WeakLaws.close_law (h.continuous_comp hf) (fun n =>
    (h.forall_aemeasurable n).fst.prodMk (B.parameterLaw_measurable hiid n
      (h.forall_aemeasurable n).snd.fst)) ?_
  simpa only [comp_apply, f, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    using! A.parameter_error hiid hb ht

/-- The posterior itself converges in law for every converging
temperature with diverging effective time. The law of the field
is common to all such schedules. -/
theorem parameter_limit (hiid : IsIIDSample q Xs P) :
    ∃ (μ : Measure A.R.ChartFunctions) (_ : IsProbabilityMeasure μ),
      TendstoInDistribution (fun n ω => A.field Xs (n, ω)) atTop id (fun _ => P) μ ∧
      ∀ (b : ℕ × Ω → ℝ) (β : ℝ), (∀ n, AEMeasurable (fun ω => b (n, ω)) P) →
        Tendsto b (inProbability P) (𝓝 β) →
        Tendsto (fun x => x.1 * b x) (inProbability P) atTop →
        TendstoInDistribution (fun n ω => B.parameterLaw Xs (n, ω) (b (n, ω))) atTop
          (fun z => A.kernel (√β • z)) (fun _ => P) μ := by
  obtain ⟨μ, hμ, h⟩ := A.field_weak hiid
  refine ⟨μ, hμ, h, fun b β hm hb ht => ?_⟩
  have hc : Continuous (fun z => A.kernel (√β • z)) :=
    A.continuous_kernel.comp
      ((continuous_const (y := √β)).smul (continuous_id (X := A.R.ChartFunctions)))
  exact WeakLaws.close_law (h.continuous_comp hc)
    (fun n => B.parameterLaw_measurable hiid n (hm n)) (A.parameter_fixed hiid hb ht)

/-- Cooling removes all the leading field randomness. This is weak
convergence in probability to a deterministic location law. -/
theorem parameter_cooling (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    Tendsto (fun x => B.parameterLaw Xs x (b x)) (inProbability P) (𝓝 (A.kernel 0)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simpa only [sqrt_zero, zero_smul, dist_comm (A.kernel 0)] using A.parameter_fixed hiid hb ht

/-- In particular the zero-field probability is independent of
the choice of resolution atlas. -/
theorem kernel_zero_unique (A' : B.Atlas) : A.kernel 0 = A'.kernel 0 := by
  have h := Stream.iid q
  exact tendsto_nhds_unique
    (A.parameter_cooling h (invLog_zero 1 horizon) (invLog_scale one_pos horizon))
    (A'.parameter_cooling h (invLog_zero 1 horizon) (invLog_scale one_pos horizon))

private theorem kernel_zero_iff (g : BoundedContinuousFunction (Fin B.d → ℝ) ℝ)
    (hg : ∀ w, 0 ≤ g w) :
    (∫ w, g w ∂(A.kernel 0 : Measure (Fin B.d → ℝ))) = 0 ↔
      ∀ w ∈ (Modification.original B).peak, g w = 0 := by
  have hiid := Stream.iid q
  let b : ℕ × (ℕ → X) → ℝ := invLog 1
  have hb : Tendsto b (inProbability (Stream.law q)) (𝓝 0) := invLog_zero 1 horizon
  have ht : Tendsto (fun x => x.1 * b x) (inProbability (Stream.law q)) atTop :=
    invLog_scale one_pos horizon
  have hw := Modification.Window.effective (Tight.of_tendsto_zero hb)
    ((ht.eventually_ge_atTop 2).mono fun x hx =>
      ⟨pos_of_mul_pos_right (zero_lt_two.trans_le hx) (Nat.cast_nonneg _), hx⟩)
  rw [← (Modification.original B).test_zero_iff (Modification.classified B) hiid hw ht
    g.continuous.continuousOn (fun w _ => hg w)]
  have he : Tendsto ((Modification.original B).test g b (fun i (ω : ℕ → X) => ω i))
      (inProbability (Stream.law q)) (𝓝 (∫ w, g w ∂(A.kernel 0 : Measure (Fin B.d → ℝ)))) := by
    refine (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
      (A.parameter_cooling hiid hb ht) g).congr' ?_
    refine eventually_of_ae (.of_forall fun n => ?_)
    filter_upwards [B.ae_valid hiid] with ω hv
    exact B.parameterLaw_test (hv n) _ g
  exact ⟨fun h => h ▸ he, tendsto_nhds_unique he⟩

private theorem support_test {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] {μ : Measure E} [IsProbabilityMeasure μ]
    {S : Set E} (hc : IsClosed S) (hs : S.Nonempty)
    (h : ∀ g : BoundedContinuousFunction E ℝ, (∀ x, 0 ≤ g x) →
      ((∫ x, g x ∂μ) = 0 ↔ ∀ x ∈ S, g x = 0)) : μ.support = S := by
  have H (T : Set E) (ht : IsClosed T) (hne : T.Nonempty) :
      μ.support ⊆ T ↔ S ⊆ T := by
    let f := fun x => min 1 (Metric.infDist x T)
    have hf (x) : 0 ≤ f x := le_min zero_le_one Metric.infDist_nonneg
    let g := BoundedContinuousFunction.ofNormedAddCommGroup f
      (continuous_const.min (Metric.lipschitz_infDist_pt T).continuous) 1 fun x =>
        (norm_eq_abs _).trans_le ((abs_of_nonneg (hf x)).trans_le (min_le_left _ _))
    have hz (x) : g x = 0 ↔ x ∈ T := by
      change min 1 (Metric.infDist x T) = 0 ↔ _
      rw [ht.mem_iff_infDist_zero hne]
      exact ⟨fun he => (min_choice 1 (Metric.infDist x T)).resolve_left
        (fun he' => one_ne_zero (he'.symm.trans he)) |>.symm.trans he,
        fun he => by simp [he]⟩
    have he : S ⊆ T ↔ ∀ x ∈ S, g x = 0 :=
      ⟨fun h x hx => (hz x).mpr (h hx), fun h x hx => (hz x).mp (h x hx)⟩
    rw [he, ← h g hf,
      integral_eq_zero_iff_of_nonneg (show 0 ≤ ⇑g from hf) (g.integrable μ)]
    · constructor
      · intro h'
        filter_upwards [Measure.support_mem_ae (μ := μ)] with x hx
        exact (hz x).mpr (h' hx)
      · intro h'
        refine Measure.support_subset_of_isClosed ht ?_
        filter_upwards [h'] with x hx
        exact (hz x).mp hx
  exact Subset.antisymm ((H S hc hs).mpr Subset.rfl)
    ((H μ.support Measure.isClosed_support
      (Measure.nonempty_support (IsProbabilityMeasure.ne_zero μ))).mp Subset.rfl)

/-- **Exact support.** Every field gives positive mass to every
neighborhood of each supported optimum having the global pair
(λ,m). These and only these points are in the support. -/
theorem kernel_support (z : A.R.ChartFunctions) :
    (A.kernel z : Measure (Fin B.d → ℝ)).support = (Modification.original B).peak := by
  obtain ⟨hc,hs,-⟩ := (Modification.original B).peak_geometry (Modification.classified B)
  have he := support_test hc.isClosed hs A.kernel_zero_iff
  exact (Subset.antisymm (A.kernel_ac z 0).support_mono
    (A.kernel_ac 0 z).support_mono).trans he

end Atlas

section Joint
variable {I : Type*} [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

/-- A product of parameter laws. This does not assert independence
between the random laws or between the chart fluctuations. -/
abbrev Locations (D : I → Basin q) :=
  (i : I) → ProbabilityMeasure (Fin (D i).d → ℝ)

def locations (D : I → Basin q) (b : I → ℕ × Ω → ℝ) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) : Locations D :=
  fun i => (D i).parameterLaw Xs (n, ω) (b i (n, ω))

def kernels (A : ∀ i, (D i).Atlas) (β : I → ℝ) (z : ChartSpace A) : Locations D :=
  fun i => (A i).kernel (√(β i) • z i)

omit [IsProbabilityMeasure q] [Fintype I] in
theorem continuous_kernels (A : ∀ i, (D i).Atlas) (β : I → ℝ) :
    Continuous (kernels A β) :=
  continuous_pi fun i => (A i).continuous_kernel.comp
    ((continuous_const (y := √(β i))).smul (continuous_apply i))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Fintype I] in
theorem measurable_locations [Countable I] (hiid : IsIIDSample q Xs P) {b : I → ℕ × Ω → ℝ}
    (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P) (n : ℕ) :
    AEMeasurable (locations D b Xs n) P :=
  aemeasurable_pi_iff.mpr fun i => (D i).parameterLaw_measurable hiid n (hm i n)

theorem locations_error (A : ∀ i, (D i).Atlas) (hiid : IsIIDSample q Xs P)
    {b : I → ℕ × Ω → ℝ} {β : I → ℝ}
    (hb : ∀ i, Tendsto (b i) (inProbability P) (𝓝 (β i)))
    (ht : ∀ i, Tendsto (fun x => x.1 * b i x) (inProbability P) atTop) :
    Tendsto (fun x => dist (kernels A β (fields A Xs x.1 x.2))
        (locations D b Xs x.1 x.2)) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [eventually_all.mpr fun i =>
    ((A i).parameter_fixed hiid (hb i) (ht i)).eventually (gt_mem_nhds he)] with x hx
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_pi_lt_iff he]
  exact hx

omit [Fintype I] in
local instance chartLocationsBorel [Countable I] : BorelSpace (ChartSpace A × Locations D) := by
  have : SecondCountableTopology (Locations D) := inferInstance
  exact Prod.borelSpace

/-- One Gaussian chart law for the entire vector of empirical
posteriors, with different dimensions and adaptive temperatures.
Repeated basins at multiple temperatures use the very same sample. -/
theorem ChartLaw.parameters (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
    {b : I → ℕ × Ω → ℝ} {β : I → ℝ}
    (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P)
    (hb : ∀ i, Tendsto (b i) (inProbability P) (𝓝 (β i)))
    (ht : ∀ i, Tendsto (fun x => x.1 * b i x) (inProbability P) atTop) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω, locations D b Xs n ω))
      atTop (fun z => (z, kernels A β z)) (fun _ => P) μ := by
  refine WeakLaws.close_law (h.limit.continuous_comp
    (continuous_id.prodMk (continuous_kernels A β)))
    (fun n => (h.limit.forall_aemeasurable n).prodMk
      (measurable_locations hiid hm n)) ?_
  simpa only [comp_apply, id_eq, Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
    using! locations_error A hiid hb ht

end Joint

end Rati.SLT.Phase.Basin
