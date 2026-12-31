/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.QuadraticOrder
import RatiSLT.Phase.Contact

/-!
# Sufficient observations and competing singularities

A parameter-independent refinement can change the reference likelihood
while retaining *all* local empirical excess losses after projection.
We transport the standing assumptions, including Banach-valued analyticity,
and both influence kernels along a measure-preserving observation map.

This permits several experiments with different sufficient statistics
on the same observations. Even a perfect match of their individual
population diagrams and the marginal laws of all empirical corrections
does not settle the ranking. The coupling of the statistics matters.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology Set Function MeasureTheory ProbabilityTheory Real SingularLearningTheory

variable {X Y Ω : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Ω]
  {q : Measure X} {ν : Measure Y} {P : Measure Ω} {Ys : ℕ → Ω → Y}

/-- A statistic with the given marginal, and a parameter-independent
density factor positive on the sampling law. For density models the
factor is the conditional density on each fibre. -/
structure Refinement (q : Measure X) (ν : Measure Y) where
  read : Y → X
  law : MeasurePreserving read ν q
  weight : Y → ℝ
  measurable : Measurable weight
  pos : ∀ᵐ y ∂ν, 0 < weight y

namespace Refinement

variable (R : Refinement q ν) (B : Basin q)

theorem iid (hiid : IsIIDSample ν Ys P) :
    IsIIDSample q (fun i => R.read ∘ Ys i) P :=
  ⟨fun i => R.law.comp (hiid.measurePreserving i),
    hiid.indep.comp (fun _ => R.read) (fun _ => R.law.measurable)⟩

theorem integral {f : X → ℝ} (hm : Measurable f) :
    ∫ y, f (R.read y) ∂ν = ∫ x, f x ∂q := by
  exact (integral_map R.law.measurable.aemeasurable hm.aestronglyMeasurable).symm.trans
    (congrArg (fun μ => ∫ x, f x ∂μ) R.law.map_eq)

def density (w : Fin B.d → ℝ) (y : Y) := R.weight y * B.p w (R.read y)

theorem measurable_density : Measurable (uncurry (R.density B)) :=
  (R.measurable.comp measurable_snd).mul
    (B.standing.measurable.comp (measurable_fst.prodMk (R.law.measurable.comp measurable_snd)))

theorem ratio {y : Y} (hy : 0 < R.weight y) :
    logDensityRatio (R.density B) B.w₀ y = logDensityRatio B.p B.w₀ (R.read y) := by
  funext w
  rw [logDensityRatio, density, density, mul_div_mul_left _ _ hy.ne']
  rfl

theorem excess :
    excessLoss ν (R.density B) B.w₀ = excessLoss q B.p B.w₀ := by
  funext w
  refine (integral_congr_ae (R.pos.mono fun y hy => congrFun (R.ratio B hy) w)).trans ?_
  exact R.integral ((measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
    (measurable_id.prodMk (measurable_const (a := w))))

theorem rfv : RelativelyFiniteVariance ν (R.density B) B.w₀ B.W := by
  obtain ⟨C, hc, he⟩ := B.standing.rfv
  refine ⟨C, hc, fun w hw => ?_⟩
  obtain ⟨hm, hl⟩ := he w hw
  have hu : (fun y => logDensityRatio (R.density B) B.w₀ y w) =ᵐ[ν]
      fun y => logDensityRatio B.p B.w₀ (R.read y) w :=
    R.pos.mono fun y hy => congrFun (R.ratio B hy) w
  refine ⟨(hm.comp_measurePreserving R.law).ae_eq hu.symm, ?_⟩
  have hf : Measurable fun x => logDensityRatio B.p B.w₀ x w :=
    (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
      (measurable_id.prodMk measurable_const)
  have hh : (∫ y, logDensityRatio (R.density B) B.w₀ y w ^ 2 ∂ν) =
      ∫ x, logDensityRatio B.p B.w₀ x w ^ 2 ∂q :=
    (integral_congr_ae (hu.pow_const 2)).trans (R.integral (hf.pow_const 2))
  rw [R.excess, hh]
  exact hl

theorem condition :
    FundamentalConditionI 2 ν (logDensityRatio (R.density B) B.w₀)
      (excessLoss ν (R.density B) B.w₀) B.W := by
  obtain ⟨U, ho, hu, F, ha, he⟩ := B.standing.conditionI.ls_analytic
  let L : Lp ℝ 2 q →L[ℝ] Lp ℝ 2 ν :=
    (Lp.compMeasurePreservingₗᵢ ℝ R.read R.law).toContinuousLinearMap
  refine ⟨le_rfl, fun w => rfl, U, ho, hu, L ∘ F, fun w hw =>
    (L.analyticAt _).comp (ha w hw), fun w hw => ?_⟩
  refine (Lp.coeFn_compMeasurePreserving (F w) R.law).trans ?_
  filter_upwards [R.law.quasiMeasurePreserving.ae (he w hw), R.pos] with y hy hp
  exact hy.trans (congrFun (R.ratio B hp) w).symm

theorem standing : StandingAssumptions 2 ν (R.density B) B.W B.w₀ where
  measurable := R.measurable_density B
  compact := B.standing.compact
  mem := B.standing.mem
  rfv := R.rfv B
  conditionI := R.condition B
  pos := by
    filter_upwards [R.law.quasiMeasurePreserving.ae B.standing.pos, R.pos] with y hy hp w hw
    exact mul_pos hp (hy w hw)
  continuousOn := by
    filter_upwards [R.law.quasiMeasurePreserving.ae B.standing.continuousOn, R.pos] with y hy hp
    rwa [R.ratio B hp]

/-- The same analytic geometry and prior, on the refined observations. -/
def basin : Basin ν where
  d := B.d
  p := R.density B
  W := B.W
  w₀ := B.w₀
  φ := B.φ
  lam := B.lam
  m := B.m
  standing := R.standing B
  prior := B.prior
  zeroSet := by rw [R.excess]; exact B.zeroSet
  exponents := by rw [R.excess]; exact B.exponents

theorem population (t : ℝ) : (R.basin B).population t = B.population t := by
  simp only [Basin.population, basin, R.excess]

theorem amplitude [IsProbabilityMeasure q] [IsProbabilityMeasure ν] :
    (R.basin B).amplitude = B.amplitude := by
  have ht := (R.basin B).amplitude_limit
  simp only [R.population] at ht
  exact tendsto_nhds_unique ht B.amplitude_limit

theorem empirical (hiid : IsIIDSample ν Ys P) :
    ∀ᵐ ω ∂P, ∀ (n : ℕ) (w : Fin B.d → ℝ),
      empiricalExcessLoss (R.density B) B.w₀ Ys n ω w =
        empiricalExcessLoss B.p B.w₀ (fun i => R.read ∘ Ys i) n ω w := by
  have he : ∀ᵐ ω ∂P, ∀ i, 0 < R.weight (Ys i ω) :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae R.pos
  filter_upwards [he] with ω hω n w
  simp only [empiricalExcessLoss, fun i => R.ratio B (hω i), Function.comp_apply]

theorem relative (hiid : IsIIDSample ν Ys P) :
    ∀ᵐ ω ∂P, ∀ n β, (R.basin B).relative β Ys (n, ω) =
      B.relative β (fun i => R.read ∘ Ys i) (n, ω) := by
  filter_upwards [R.empirical B hiid] with ω hω n β
  simp only [Basin.relative, normalizedEvidence, basin, hω]
  rfl

theorem truncated (g : (Fin B.d → ℝ) → ℝ) (ε : ℝ) :
    (R.basin B).truncated g ε = B.truncated g ε := by
  simp only [Basin.truncated, basin, R.excess]
  rfl

theorem sublevel (g : (Fin B.d → ℝ) → ℝ) (ε : ℝ) :
    (R.basin B).sublevelMean g ε = B.sublevelMean g ε := by
  unfold sublevelMean
  exact congrArg₂ (· / ·) (R.truncated B g ε) (R.truncated B 1 ε)

theorem centered {y : Y} (hy : 0 < R.weight y) (w : Fin B.d → ℝ) :
    (R.basin B).centeredLog y w = B.centeredLog (R.read y) w := by
  simp only [centeredLog, basin, R.excess, R.ratio B hy]

theorem level {y : Y} (hy : 0 < R.weight y) (ε : ℝ) :
    (R.basin B).levelScore ε y = B.levelScore ε (R.read y) := by
  have he : (R.basin B).centeredLog y = B.centeredLog (R.read y) := funext (R.centered B hy)
  rw [levelScore, he, R.sublevel]
  rfl

theorem pair_level {u v : Y} (hu : 0 < R.weight u) (hv : 0 < R.weight v) (ε : ℝ) :
    (R.basin B).levelPair ε (u, v) = B.levelPair ε (R.read u, R.read v) := by
  have he (y) (hy : 0 < R.weight y) :
      (R.basin B).centeredLog y = B.centeredLog (R.read y) := funext (R.centered B hy)
  simp only [levelPair, he _ hu, he _ hv, R.level B hu, R.level B hv]
  erw [R.sublevel B (B.centeredLog (R.read u) * B.centeredLog (R.read v)) ε]
  rfl

variable [IsProbabilityMeasure q] [IsProbabilityMeasure ν] {B}

theorem influence (A : B.Atlas) (F : (R.basin B).Atlas) :
    F.influence =ᵐ[ν] A.influence ∘ R.read := by
  filter_upwards [R.pos, F.level_limit, R.law.quasiMeasurePreserving.ae A.level_limit]
    with y hy hf ha
  exact tendsto_nhds_unique (hf.congr (R.level B hy)) ha

/-- The intrinsic pair kernel transforms by the two observation
maps, independently of both chosen resolutions. -/
theorem pair (A : B.Atlas) (F : (R.basin B).Atlas) :
    uncurry F.pair.val =ᵐ[ν.prod ν] uncurry A.pair.val ∘ Prod.map R.read R.read := by
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae R.pos,
    Measure.quasiMeasurePreserving_snd.ae R.pos, F.pair_limit,
    (R.law.prod R.law).quasiMeasurePreserving.ae A.pair_limit] with y hu hv hf ha
  exact tendsto_nhds_unique (hf.congr (R.pair_level B hu hv)) ha

end Refinement

variable {B C : Basin q} {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ}
  [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Same fit and same entire population excess integral. -/
structure PopulationTie (B C : Basin q) : Prop where
  common : B.reference =ᵐ[q] C.reference
  population : ∀ t, B.population t = C.population t

def scaledGap (B C : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (C.energy (b x) Xs x - B.energy (b x) Xs x) / b x

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_scaledGap (B C : Basin q) (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hm : AEMeasurable (fun ω => b (n, ω)) P) :
    AEMeasurable (fun ω => B.scaledGap C Xs b (n, ω)) P := by
  have h (B : Basin q) := adaptive_energy_measurable B.standing.measurable
    (B.prior.continuousOn.integrableOn_compact B.standing.compact) hiid hm n
  exact ((h C).sub (h B)).div hm

namespace PopulationTie
variable (h : B.PopulationTie C) (A : B.Atlas) (F : C.Atlas)

include h

omit [IsProbabilityMeasure P] in
theorem gap (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n, ∀ b, B.scaledGap C Xs b (n, ω) =
      B.centeredOdds C Xs b (n, ω) / b (n, ω) := by
  have hs : ∀ᵐ ω ∂P, ∀ i, B.reference (Xs i ω) = C.reference (Xs i ω) :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae h.common
  filter_upwards [hs, B.ae_valid hiid, C.ae_valid hiid] with ω hw hl hr n b
  have hf : B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
    congrArg (fun z : ℝ => -z / n) (Finset.sum_congr (s₁ := Finset.range n) rfl fun i _ => hw i)
  rw [scaledGap, centeredOdds, (hl n).energy_identity, (hr n).energy_identity,
    log_div ((hl n).positive _).ne' (B.population_pos _).ne',
    log_div ((hr n).positive _).ne' (C.population_pos _).ne', h.population, hf]
  ring

theorem expansion (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) (he : A.influence =ᵐ[q] F.influence) :
    Tendsto (fun x => B.scaledGap C Xs b x -
      (A.quadraticScore Xs x - F.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  refine (A.centeredOdds_limit F hiid hb).congr' ?_
  filter_upwards [A.same_scores F hiid he, eventually_of_ae
    (p := fun x => B.scaledGap C Xs b x = B.centeredOdds C Xs b x / b x)
    (.of_forall fun n => (h.gap hiid).mono fun _ hω => hω n b)] with x hx hh
  rw [hh, hx, sub_self, mul_zero, zero_div, zero_add]

/-- With matching linear terms and distinct pair kernels the fixed-prior
log odds divided by the power have a law with a density. No deterministic
recentering by fitted free energies is needed. -/
theorem gap_density (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (he : A.influence =ᵐ[q] F.influence)
    (hne : ¬ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), μ ≪ volume ∧
      TendstoInDistribution (fun n ω => B.scaledGap C Xs b (n, ω)) atTop id (fun _ => P) μ := by
  let D : Bool → Basin q := Bool.rec B C
  let R : ∀ i, (D i).Atlas := Bool.rec (motive := fun i => (D i).Atlas) A F
  obtain ⟨Q, hQ, H⟩ := chart_law R hiid
  let L := ChartLaw.comparison R false true
  let Z (z : ChartSpace R) := L z z
  have hc : Continuous Z := ChartLaw.quadratic_continuous _
  have hd : Q.map Z ≪ volume :=
    (H.density_iff_kernel hiid L (ChartLaw.comparison_symm R false true)).mpr
      (fun h₀ => hne ((ChartLaw.comparison_zero R false true).mp h₀))
  have ht : TendstoInDistribution (fun n ω => B.scaledGap C Xs b (n, ω))
      atTop Z (fun _ => P) Q := by
    have hv : TendstoInDistribution (fun n ω => Z (fields R Xs n ω)) atTop Z (fun _ => P) Q :=
      H.limit.continuous_comp (g := Z) hc
    refine tendstoInDistribution_of_tendstoInMeasure_sub _ Z hv
      ((tendsto_inProbability_iff
        (f := fun x => B.scaledGap C Xs b x - Z (fields R Xs x.1 x.2)) (a := 0)).mp ?_)
      (fun n => B.measurable_scaledGap C hiid (hm n))
    simp only [Z, L, ChartLaw.comparison_eq]
    exact h.expansion A F hiid hb he
  have hp : IsProbabilityMeasure (Q.map Z) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr hQ
  exact ⟨_, hp, hd, ht.forall_aemeasurable, aemeasurable_id, by
    simpa only [Measure.map_id] using ht.tendsto⟩

end PopulationTie

/-! ## Two independent copies of the same sufficient statistic -/

namespace Copies
variable (B : Basin q)

/-- Only the first coordinate carries a parameter. The other has
the reference density. -/
def left : Refinement q (q.prod q) where
  read := Prod.fst
  law := measurePreserving_fst
  weight z := B.p B.w₀ z.2
  measurable := B.standing.measurable.comp (measurable_const.prodMk measurable_snd)
  pos := Measure.quasiMeasurePreserving_snd.ae
    (B.standing.pos.mono fun _ hx => hx B.w₀ B.standing.mem)

/-- Exchange the roles of the two coordinates. -/
def right : Refinement q (q.prod q) where
  read := Prod.snd
  law := measurePreserving_snd
  weight z := B.p B.w₀ z.1
  measurable := B.standing.measurable.comp (measurable_const.prodMk measurable_fst)
  pos := Measure.quasiMeasurePreserving_fst.ae
    (B.standing.pos.mono fun _ hx => hx B.w₀ B.standing.mem)

abbrev first := (left B).basin B
abbrev second := (right B).basin B

theorem tied : (first B).PopulationTie (second B) := by
  refine ⟨.of_forall fun x => congrArg log (mul_comm _ _), fun t => ?_⟩
  exact ((left B).population B t).trans ((right B).population B t).symm

omit [IsProbabilityMeasure q] [MeasurableSpace X] in
private theorem product_mass [Fintype X] {f g : X → ℝ}
    (hf : ∑ x, f x = 1) (hg : ∑ x, g x = 1) :
    ∑ z : X × X, g z.2 * f z.1 = 1 := by
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.sum_mul, hg, one_mul, hf]

/-- If the starting density is a probability mass function on each
parameter, so are both refinements under counting measure. -/
theorem statistical [Fintype X]
    (h : ∀ w ∈ B.W, (∀ x, 0 ≤ B.p w x) ∧ ∑ x, B.p w x = 1) (w) (hw : w ∈ B.W) :
    ((∀ x, 0 ≤ (first B).p w x) ∧ ∑ x, (first B).p w x = 1) ∧
    ((∀ x, 0 ≤ (second B).p w x) ∧ ∑ x, (second B).p w x = 1) := by
  obtain ⟨hp, hm⟩ := h w hw
  obtain ⟨hp₀, hm₀⟩ := h _ B.standing.mem
  refine ⟨⟨fun x => mul_nonneg (hp₀ x.2) (hp x.1), product_mass hm hm₀⟩,
    fun x => mul_nonneg (hp₀ x.1) (hp x.2), ?_⟩
  change ∑ z : X × X, B.p B.w₀ z.1 * B.p w z.2 = 1
  simp_rw [mul_comm (B.p B.w₀ _)]
  exact product_mass hm₀ hm

variable {B}

/-- Independence of the two coordinate pairs forces any common
centered kernel to be identically zero. -/
theorem diagonal_iff (K : PairKernel q) :
    uncurry K.val ∘ Prod.map (@Prod.fst X X) (@Prod.fst X X)
      =ᵐ[(q.prod q).prod (q.prod q)] uncurry K.val ∘ Prod.map Prod.snd Prod.snd ↔
    uncurry K.val =ᵐ[q.prod q] 0 := by
  constructor
  · intro he
    apply (Measure.ae_prod_iff_ae_ae (p := fun z => K.val z.1 z.2 = 0)
      (measurableSet_eq_fun K.measurable measurable_const)).mpr
    have hh := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod he)
    filter_upwards [hh] with x hx
    obtain ⟨y, hy⟩ := hx.exists
    filter_upwards [Measure.ae_ae_of_ae_prod hy] with z hz
    have ht : (∫ _ : X, K.val x z ∂q) = ∫ w, K.val y w ∂q := integral_congr_ae hz
    simpa only [integral_const, probReal_univ, one_smul, K.centered] using ht
  intro he
  have h₁ : MeasurePreserving (@Prod.fst X X) (q.prod q) q := measurePreserving_fst
  have h₂ : MeasurePreserving (@Prod.snd X X) (q.prod q) q := measurePreserving_snd
  filter_upwards [(h₁.prod h₁).quasiMeasurePreserving.ae he,
    (h₂.prod h₂).quasiMeasurePreserving.ae he] with p hp hq
  exact hp.trans hq.symm

theorem kernel_iff (A : B.Atlas) (F : (first B).Atlas) (G : (second B).Atlas) :
    uncurry F.pair.val =ᵐ[(q.prod q).prod (q.prod q)] uncurry G.pair.val ↔
      uncurry A.pair.val =ᵐ[q.prod q] 0 := by
  have he := (left B).pair A F
  have hf := (right B).pair A G
  rw [← diagonal_iff]
  exact ⟨fun h => he.symm.trans (h.trans hf), fun h => he.trans (h.trans hf.symm)⟩

theorem linear_zero (A : B.Atlas) (F : (first B).Atlas) (G : (second B).Atlas)
    (he : A.influence =ᵐ[q] 0) : F.influence =ᵐ[q.prod q] G.influence := by
  filter_upwards [(left B).influence A F, (right B).influence A G,
    (left B).law.quasiMeasurePreserving.ae he,
    (right B).law.quasiMeasurePreserving.ae he] with p hf hg hu hv
  exact (hf.trans hu).trans (hg.trans hv).symm

/-- No change to the parameter space, prior, pole data, reference,
or even the population Laplace integrals. Independent sufficient
statistics still give a nonzero, absolutely continuous limit. -/
theorem density (A : B.Atlas) (he : A.influence =ᵐ[q] 0)
    (hne : ¬ uncurry A.pair.val =ᵐ[q.prod q] 0)
    {Z : ℕ → Ω → X × X} (hiid : IsIIDSample (q.prod q) Z P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), μ ≪ volume ∧
      TendstoInDistribution (fun n ω => (first B).scaledGap (second B) Z b (n, ω)) atTop
        id (fun _ => P) μ := by
  obtain ⟨F⟩ := (first B).has_atlas
  obtain ⟨G⟩ := (second B).has_atlas
  exact (tied B).gap_density F G hiid hb hm (linear_zero A F G he)
    (mt (kernel_iff A F G).mp hne)

private theorem same_law {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {f : Ω' → Ω} (hf : MeasurePreserving f P' P)
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ht : TendstoInDistribution Y atTop id (fun _ => P) μ) :
    TendstoInDistribution (fun n => Y n ∘ f) atTop id (fun _ => P') μ := by
  have hm (n : ℕ) : AEMeasurable (Y n) (P'.map f) := by
    rw [hf.map_eq]
    exact ht.forall_aemeasurable n
  refine ⟨fun n => (hm n).comp_aemeasurable hf.measurable.aemeasurable,
    aemeasurable_id, ?_⟩
  refine ht.tendsto.congr fun n => Subtype.ext ?_
  exact (congrArg (Measure.map (Y n)) hf.map_eq.symm).trans
    (AEMeasurable.map_map_of_aemeasurable (hm n) hf.measurable.aemeasurable)

private theorem symmetric {T : Ω → Ω} (hT : MeasurePreserving T P P)
    {Y : ℕ → Ω → ℝ} {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (ht : TendstoInDistribution Y atTop id (fun _ => P) μ)
    (hY : ∀ n ω, Y n (T ω) = -Y n ω) : μ.map (fun x => -x) = μ := by
  have hv := (same_law hT ht).congr (Y := fun n => Neg.neg ∘ Y n)
    (fun n => .of_forall (hY n)) EventuallyEq.rfl
  exact (tendstoInDistribution_unique _ (ht.continuous_comp continuous_neg) hv).trans Measure.map_id

/-- A common symmetric limit for the two models. Adaptation need
not respect the exchange of the coordinates, because the leading
quadratic comparison no longer depends on the chosen power. -/
theorem symmetric_law (A : B.Atlas) (he : A.influence =ᵐ[q] 0)
    (hne : ¬ uncurry A.pair.val =ᵐ[q.prod q] 0)
    {Z : ℕ → Ω → X × X} (hiid : IsIIDSample (q.prod q) Z P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ), μ ≪ volume ∧ μ.map (fun x => -x) = μ ∧
      TendstoInDistribution (fun n ω => (first B).scaledGap (second B) Z b (n, ω)) atTop
        id (fun _ => P) μ := by
  let H := Stream.iid (q.prod q)
  obtain ⟨μ, hμ, hd, ht⟩ := density A he hne H (b := invLog 1)
    (.of_wbic (WBICWindow.logarithmic horizon one_pos))
    (fun n => aemeasurable_const (b := 1 / log n))
  let T (ω : ℕ → X × X) (i : ℕ) := (ω i).swap
  have hT : MeasurePreserving T (Stream.law (q.prod q)) (Stream.law (q.prod q)) := by
    have hs : IsIIDSample (q.prod q) (fun i => Prod.swap ∘ Stream.obs i)
        (Stream.law (q.prod q)) :=
      ⟨fun i => Measure.measurePreserving_swap.comp (H.measurePreserving i),
        H.indep.comp (fun _ => Prod.swap) (fun _ => measurable_swap)⟩
    exact Stream.preserving hs
  refine ⟨μ, hμ, hd, symmetric hT ht ?_, ?_⟩
  · intro n ω
    have h₁ (a : ℝ) : (first B).energy a Stream.obs (n, T ω) =
        (second B).energy a Stream.obs (n, ω) := rfl
    have h₂ (a : ℝ) : (second B).energy a Stream.obs (n, T ω) =
        (first B).energy a Stream.obs (n, ω) := rfl
    rw [scaledGap, scaledGap, h₁, h₂, invLog, invLog, ← neg_sub, neg_div]
  have hf : TendstoInDistribution
      (fun n ω => (first B).scaledGap (second B) Z (invLog 1) (n, ω)) atTop
      id (fun _ => P) μ := same_law (Stream.preserving hiid) ht
  obtain ⟨F⟩ := (first B).has_atlas
  obtain ⟨G⟩ := (second B).has_atlas
  have hu := (tied B).expansion F G hiid hb (linear_zero A F G he)
  have hv := (tied B).expansion F G hiid (b := invLog 1)
    (.of_wbic (WBICWindow.logarithmic horizon one_pos)) (linear_zero A F G he)
  have hx := hu.sub hv
  simp only [sub_self, sub_sub_sub_cancel_right] at hx
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hf
    (tendsto_inProbability_iff.mp hx)
    (fun n => (first B).measurable_scaledGap (second B) hiid (hm n))

/-- A nontrivial quadratic response suffices for each independent
copy to win half the time, even after choosing the temperature from
the observations. There is no nonzero linear influence. -/
theorem wins_half (A : B.Atlas) (he : A.influence =ᵐ[q] 0)
    (hne : ¬ uncurry A.pair.val =ᵐ[q.prod q] 0)
    {Z : ℕ → Ω → X × X} (hiid : IsIIDSample (q.prod q) Z P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    Tendsto (fun n => P.real {ω | (first B).energy (b (n, ω)) Z (n, ω) <
      (second B).energy (b (n, ω)) Z (n, ω)}) atTop (𝓝 (1 / 2)) := by
  obtain ⟨μ, hμ, hd, hs, ht⟩ := symmetric_law A he hne hiid hb hm
  have h₀ : μ {0} = 0 := hd (measure_singleton _)
  rw [← symmetric_half hs h₀]
  refine Contact.probability_transfer ?_ (probability_win h₀ ht)
  filter_upwards [hb.pos] with x hx
  simp only [scaledGap, Prod.mk.eta, lt_div_iff₀ hx, zero_mul, sub_pos]

end Copies
end Rati.SLT.Phase.Basin
