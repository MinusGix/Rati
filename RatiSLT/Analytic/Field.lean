/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tempering

/-!
# Coupled order-one terms in singular free energies

A separate application of the free energy theorem in each basin need
not give the joint law. Resolve each basin, take the disjoint union
of **all** resolved cubes together with points for reference contrasts,
then apply the vendored empirical process CLT once. The covariance
between every two evaluations is fixed by the common observation law.

The local stochastic integral estimate holds for every continuous
version of the chart process. This lets us reuse the one-basin
estimates while identifying all their remainders on the same field.
The observation space can be arbitrary.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} {P : Measure Ω} [IsProbabilityMeasure P] {Xs : ℕ → Ω → X}

/-- A compact piece of an empirical process with local summable expansions. -/
structure LocalField (q : Measure X) where
  U : Type
  [metric : MetricSpace U]
  [compact : CompactSpace U]
  f : X → U → ℝ
  measurable : ∀ u, Measurable fun x => f x u
  continuous : ∀ᵐ x ∂q, Continuous (f x)
  mem : ∀ u, MemLp (fun x => f x u) 2 q
  mean : Continuous fun u => ∫ x, f x u ∂q
  loc : ∀ u, ∃ B, IsOpen B ∧ u ∈ B ∧ Nonempty (L2Expansion q f B)

attribute [instance] LocalField.metric LocalField.compact

namespace LocalField

/-- Include any square-integrable statistic in the field. -/
def point (g : X → ℝ) (hm : Measurable g) (h₂ : MemLp g 2 q) : LocalField q where
  U := Unit
  f x _ := g x
  measurable _ := hm
  continuous := Eventually.of_forall fun _ => continuous_const
  mem _ := h₂
  mean := continuous_const
  loc u := ⟨univ, isOpen_univ, mem_univ u, ⟨{
    ι := Unit
    b := fun _ => g
    b_measurable := fun _ => hm
    b_memLp := fun _ => h₂
    m := fun _ _ => 1
    c := fun _ => 1
    lip := fun _ => 0
    c_nonneg := fun _ => one_pos.le
    lip_nonneg := fun _ => le_rfl
    abs_m_le := by simp
    abs_m_sub_le := by simp
    summable_c := (hasSum_fintype _).summable
    summable_lip := (hasSum_fintype _).summable
    summable_abs := Eventually.of_forall fun _ => (hasSum_fintype _).summable
    expansion := fun _ _ => Eventually.of_forall fun x => by
      simp
  }⟩⟩

variable (A : I → LocalField q)

abbrev Domain := (i : I) × (A i).U

def observations (x : X) (u : Domain A) := (A u.1).f x u.2

def restrict (i : I) (z : C(Domain A, ℝ)) : C((A i).U, ℝ) :=
  z.comp (ContinuousMap.sigmaMk (X := fun j => (A j).U) i)

theorem continuous_restrict (i : I) : Continuous (restrict A i) :=
  ContinuousMap.continuous_precomp _

/-- Watanabe's process CLT on a finite disjoint union of compact fields.
Local expansions transport isometrically along the inclusions. -/
theorem process [Finite I] [IsProbabilityMeasure q] (hiid : IsIIDSample q Xs P) :
    ∃ (Q : Measure C(Domain A, ℝ)) (_ : IsProbabilityMeasure Q),
      Nonempty (EmpiricalProcessLimit q (observations A) Xs P Q) := by
  let : MetricSpace (Domain A) := Metric.Sigma.metricSpace
  refine exists_empiricalProcessLimit_of_l2Expansion (f := observations A)
    (fun u => (A u.1).measurable u.2) ?_ (fun u => (A u.1).mem u.2)
    (continuous_sigma fun i => (A i).mean) ?_ (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep
  · filter_upwards [ae_all_iff.mpr fun i => (A i).continuous] with x hx
    exact continuous_sigma hx
  · rintro ⟨i,u⟩
    obtain ⟨B,ho,hu,⟨E⟩⟩ := (A i).loc u
    refine ⟨Sigma.mk i '' B, isOpenMap_sigmaMk _ ho, ⟨u,hu,rfl⟩, ⟨?_⟩⟩
    refine E.image (fun v => (⟨i,v⟩ : Domain A)) ?_ _ (fun _ _ _ => rfl)
    intro a _ b _
    change Metric.Sigma.dist _ _ = _
    simp [Metric.Sigma.dist]

end LocalField

/-- Approximation of a statistic by a fixed continuous functional of a
local empirical process, valid for every continuous modification. -/
structure Response (q : Measure X) (Xs : ℕ → Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : ℕ → Ω → ℝ) where
  block : LocalField q
  out : C(block.U, ℝ) → ℝ
  continuous_out : Continuous out
  measurable : ∀ n, AEMeasurable (Y n) P
  error : ∀ U : ℕ → Ω → C(block.U, ℝ),
    (∀ n, ∀ᵐ ω ∂P, ∀ u, U n ω u = empiricalProcess q block.f Xs n ω u) →
    Tendsto (fun x : ℕ × Ω => Y x.1 x.2 - out (U x.1 x.2)) (inProbability P) (𝓝 0)

namespace Response

/-- Scalar CLTs appear as evaluations. -/
def scalar (hiid : IsIIDSample q Xs P) (g : X → ℝ) (hm : Measurable g)
    (h₂ : MemLp g 2 q) : Response q Xs P (statistic q Xs g) where
  block := .point g hm h₂
  out z := z ()
  continuous_out := continuous_eval_const _
  measurable n := (measurable_const.mul (Finset.measurable_fun_sum _ fun k _ =>
    (hm.comp (hiid.measurePreserving k).measurable).sub measurable_const)).aemeasurable
  error U hU := by
    refine tendsto_const_nhds.congr' (eventually_of_ae (Eventually.of_forall fun n => ?_))
    filter_upwards [hU n] with ω h
    exact (sub_eq_zero.mpr (h ()).symm).symm

open LocalField
variable {Y : I → ℕ → Ω → ℝ} (R : ∀ i, Response q Xs P (Y i))

def evaluate (z : C(Domain (fun i => (R i).block), ℝ)) (i : I) :=
  (R i).out (restrict (fun j => (R j).block) i z)

theorem continuous_evaluate : Continuous (evaluate R) :=
  continuous_pi fun i => (R i).continuous_out.comp (continuous_restrict _ _)

/-- Joint convergence retaining the whole input field alongside
the observed responses. Additional continuous functionals of that
field can be taken even after a random selection among responses. -/
theorem joint_input [Finite I] [IsProbabilityMeasure q] (hiid : IsIIDSample q Xs P) :
    ∃ (Q : Measure C(Domain (fun i => (R i).block), ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (observations (fun i => (R i).block)) Xs P Q),
        TendstoInDistribution (fun n ω => ((fun i => Y i n ω), E.Ψ n ω)) atTop
          (fun ω => (evaluate R (E.Ψlim ω), E.Ψlim ω)) (fun _ => P) Q := by
  let := Fintype.ofFinite I
  let A i := (R i).block
  obtain ⟨Q,hQ,⟨E⟩⟩ := process A hiid
  refine ⟨Q,hQ,E,tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (E.tendsto.continuous_comp ((continuous_evaluate R).prodMk continuous_id)) ?_
    (fun n => (AEMeasurable.of_eval fun i => (R i).measurable n).prodMk
      (E.tendsto.forall_aemeasurable n))⟩
  let err (x : ℕ × Ω) := (fun i => Y i x.1 x.2) - evaluate R (E.Ψ x.1 x.2)
  have he : Tendsto err (inProbability P) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    refine (R i).error (fun n ω => restrict A i (E.Ψ n ω)) ?_
    intro n
    filter_upwards [E.Ψ_ae_eq n] with ω h u
    exact h ⟨i,u⟩
  let e := fun x => (err x, (0 : C(Domain A, ℝ)))
  have hp : Tendsto e (inProbability P) (𝓝 0) := he.prodMk_nhds tendsto_const_nhds
  convert! (tendsto_inProbability_iff (f := e) (a := 0)).mp hp with n ω
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, Prod.mk_sub_mk, sub_self, e, err]

/-- Joint convergence with an explicit common Gaussian field, including
all mixed covariances. No independence between the responses is required. -/
theorem joint [Finite I] [IsProbabilityMeasure q] (hiid : IsIIDSample q Xs P) :
    ∃ (Q : Measure C(Domain (fun i => (R i).block), ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (observations (fun i => (R i).block)) Xs P Q),
        TendstoInDistribution (fun n ω i => Y i n ω) atTop
          (evaluate R ∘ E.Ψlim) (fun _ => P) Q := by
  obtain ⟨Q,hQ,E,h⟩ := joint_input R hiid
  exact ⟨Q,hQ,E,h.continuous_comp continuous_fst⟩

/-- Multivariate CLT on arbitrary observation spaces in a form with
a canonical target space and explicit covariance, including singular
laws. The finite family need not be independent. -/
theorem vector [Finite I] [IsProbabilityMeasure q] (hiid : IsIIDSample q Xs P)
    {g : I → X → ℝ} (hm : ∀ i, Measurable (g i)) (h₂ : ∀ i, MemLp (g i) 2 q) :
    ∃ (μ : Measure (I → ℝ)) (_ : IsProbabilityMeasure μ), IsGaussian μ ∧
      (∀ i, ∫ z, z i ∂μ = 0) ∧
      (∀ i j, cov[fun z => z i, fun z => z j; μ] = cov[g i, g j; q]) ∧
      TendstoInDistribution (fun n ω i => statistic q Xs (g i) n ω) atTop id (fun _ => P) μ := by
  let := Fintype.ofFinite I
  let S i := scalar hiid (g i) (hm i) (h₂ i)
  obtain ⟨Q, hQ, E, ht⟩ := joint S hiid
  let atIndex (i : I) : Domain (fun i => (S i).block) := ⟨i, ()⟩
  let Z := evaluate S ∘ E.Ψlim
  have hz : AEMeasurable Z Q := ht.aemeasurable_limit
  have hp : IsProbabilityMeasure (Q.map Z) := (Measure.isProbabilityMeasure_map_iff hz).mpr hQ
  refine ⟨Q.map Z, hp, ?_, ?_, ?_, ht.forall_aemeasurable, aemeasurable_id, ?_⟩
  · let e := Fintype.equivFin I
    let L := (ContinuousLinearEquiv.piCongrLeft ℝ (fun _ => ℝ) e.symm).symm
    apply (isGaussian_map_equiv_iff L).mp
    rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hz]
    exact E.gaussian _ (atIndex ∘ e.symm)
  · intro i
    rw [integral_map hz (measurable_pi_apply i).aestronglyMeasurable]
    exact E.mean_zero (atIndex i)
  · intro i j
    rw [covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable hz]
    exact E.cov (atIndex i) (atIndex j)
  · simpa only [Measure.map_id] using ht.tendsto

end Response

/-- Tightness is preserved by exponentiation. -/
theorem Tight.exponential {r : ℕ × Ω → ℝ} (h : Tight P r) :
    Tight P (fun x => exp (r x)) := by
  intro ε hε
  obtain ⟨K,hK⟩ := h ε hε
  refine ⟨exp K,?_⟩
  filter_upwards [hK] with n hn
  refine le_trans (measureReal_mono ?_) hn
  intro ω hω
  change exp K < |exp (r (n, ω))| at hω
  rw [abs_of_pos (exp_pos _),exp_lt_exp] at hω
  exact hω.trans_le (le_abs_self _)

/-- For a tight log cost, an additive error on the evidence scale
transfers to the log scale without a deterministic lower bound. -/
theorem Tight.log_approx {r y : ℕ × Ω → ℝ} (h : Tight P r)
    (hy : ∀ x, 0 < y x)
    (he : Tendsto (fun x => exp (-r x) - y x) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => r x - -log (y x)) (inProbability P) (𝓝 0) := by
  have ht : Tendsto (fun x => exp (r x) * y x) (inProbability P) (𝓝 1) := by
    have hz := tendsto_const_nhds (x := (1 : ℝ)) |>.sub (h.exponential.mul_vanishing he)
    rw [sub_zero] at hz
    refine hz.congr fun x => ?_
    simp [mul_sub, ← exp_add]
  simpa only [log_one] using (ht.log one_ne_zero).congr (f₂ := fun x => r x - -log (y x))
    (fun x => by rw [log_mul (exp_pos _).ne' (hy x).ne',log_exp,sub_neg_eq_add])

namespace Basin.Atlas

variable {B : Basin q} (A : B.Atlas) {β : ℝ}

/-- The compact field on all resolved cubes of this basin. -/
def charts : LocalField q where
  U := (α : A.R.ι) × cube B.d (A.R.b α)
  metric := Metric.Sigma.metricSpace
  f x u := A.L.a u.1 x u.2
  measurable u := (continuous_eval_const u.2).measurable.comp (A.L.a_measurable u.1)
  continuous := Eventually.of_forall fun x => continuous_sigma fun α => (A.L.a α x).continuous
  mem u := A.L.memLp u.1 u.2
  mean := by
    refine continuous_sigma fun α => ?_
    change Continuous fun u : cube B.d (A.R.b α) => ∫ x, A.L.a α x u ∂q
    simp_rw [A.L.mean]
    exact continuous_finsetProd _ fun j _ =>
      ((continuous_apply j).comp continuous_subtype_val).pow _
  loc := by
    let : MetricSpace ((a : A.R.ι) × cube B.d (A.R.b a)) := Metric.Sigma.metricSpace
    rintro ⟨α,u⟩
    obtain ⟨S,ho,hu,E,-⟩ := A.L.loc α u
    refine ⟨Sigma.mk α '' S,isOpenMap_sigmaMk _ ho,⟨u,hu,rfl⟩,⟨?_⟩⟩
    exact E.image (fun v => (⟨α,v⟩ : (a : A.R.ι) × cube B.d (A.R.b a)))
      (fun v _ w _ => A.R.toResolutionAtlas.sigma_dist_same α v w) _ (fun _ _ _ => rfl)

/-- The chart process uses the negative empirical fluctuation of the
resolved log density ratio. -/
def integralLimit (β : ℝ) (z : C(A.charts.U, ℝ)) : ℝ :=
  A.R.limitFunctional β (-(A.R.toChartFunctions z))

theorem integralLimit_pos (hβ : 0 < β) (z : C(A.charts.U, ℝ)) : 0 < A.integralLimit β z :=
  A.R.limitFunctional_pos hβ _

theorem continuous_integralLimit (hβ : 0 < β) : Continuous (A.integralLimit β) :=
  (A.R.toResolutionAtlas.continuous_limitFunctional hβ).comp
    A.R.toResolutionAtlas.continuous_toChartFunctions.neg

variable [IsProbabilityMeasure q]

theorem exponents : A.R.rlct = B.lam ∧ A.R.mult = B.m :=
  (A.R.isSingularityType_of_continuousOn B.standing.compact
    B.standing.conditionI.continuousOn_K (fun _ => B.prior.nonneg)
    B.prior.continuousOn).unique B.singularityType

/-- Wat09 stochastic integral approximation for the actual centered
local free energy, with *any* version of the empirical chart process. -/
theorem evidence_error (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (U : ℕ → Ω → C(A.charts.U, ℝ))
    (hU : ∀ n, ∀ᵐ ω ∂P, ∀ u, U n ω u = empiricalProcess q A.charts.f Xs n ω u) :
    Tendsto (fun x : ℕ × Ω => exp (-B.residual β Xs x) - A.integralLimit β (U x.1 x.2))
      (inProbability P) (𝓝 0) := by
  let R := A.R.toResolutionAtlas
  have h := B.standing
  have hI := h.conditionI
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P₁,hP₁,⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  obtain ⟨P₂,hP₂,⟨T⟩⟩ := hI.exists_tail_empiricalProcessLimit h.compact
    (fun w => (measurable_uncurry_logDensityRatio h.measurable B.w₀).comp
      (measurable_id.prodMk measurable_const)) h.continuousOn R.δ_pos hm hl hiid.indep
  let H := A.L.toResolvedLikelihood.empiricalProcessInput β P (P₁.prod P₂) hm hl
    (measurable_uncurry_logDensityRatio h.measurable B.w₀) (fun _ => rfl)
    (hI.isCompact_tail h.compact R.δ) E.prodFst
    (A.L.primaryLipschitzTight hm hl hiid.indep E.Ψ_ae_eq) T.prodSnd
  have hi : IntegrableOn B.φ B.W := B.prior.continuousOn.integrableOn_compact h.compact
  have he := H.tendstoInMeasure_normalizedEvidence_sub_limitFunctional h.compact.measurableSet
    (fun _ => B.prior.nonneg) hi hβ (fun α _ => R.exists_lipschitzOnWith_weight α)
  let err (x : ℕ × Ω) := (x.1 : ℝ) ^ R.rlct / log x.1 ^ (R.mult - 1) *
    H.normalizedEvidence x.1 x.2 - R.limitFunctional β (H.Ξ x.1 x.2)
  refine ((tendsto_inProbability_iff (f := err) (a := 0)).mpr he).congr' (eventually_of_ae ?_)
  filter_upwards [eventually_ge_atTop 2] with n hn
  filter_upwards [A.R.normalizedEvidence_pos H h.compact.measurableSet
    (fun _ => B.prior.nonneg) hi hβ hn, B.ae_valid hiid, hU n, E.Ψ_ae_eq n] with ω hz hv hu hE
  have hu' : U n ω = E.Ψ n ω := ContinuousMap.ext fun u => (hu u).trans (hE u).symm
  have hr : B.residual β Xs (n, ω) = H.Rn n ω := by
    have hf := B.energy_eq β Xs (n, ω)
    rw [energy,freeEnergy_eq_add_neg_log_normalizedEvidence h.compact.measurableSet
      (hv n).pos h.mem _ _ hz] at hf
    change (n : ℝ) * β * B.fit Xs (n, ω) + H.normalizedFreeEnergy n ω =
      β * (n * B.fit Xs (n, ω)) + B.penalty n + B.residual β Xs (n, ω) at hf
    rw [H.normalizedFreeEnergy_eq hn hz,Nat.cast_pred R.mult_pos,penalty,
      A.exponents.1,A.exponents.2] at hf
    linarith
  have hn' : 1 < (n : ℝ) := by exact_mod_cast hn
  have hpos := mul_pos (div_pos (rpow_pos_of_pos (zero_lt_one.trans hn') R.rlct)
    (pow_pos (log_pos hn') (R.mult - 1))) hz
  rw [hu',hr,ResolutionAtlas.EmpiricalProcessInput.Rn,neg_neg,exp_log hpos]
  rfl

/-- The free energy residual is a continuous response to the resolved field. -/
def response (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    Response q Xs P (fun n ω => B.residual β Xs (n, ω)) where
  block := A.charts
  out z := -log (A.integralLimit β z)
  continuous_out := ((A.continuous_integralLimit hβ).log
    (fun z => (A.integralLimit_pos hβ z).ne')).neg
  measurable := B.measurable_residual hiid β
  error U hU := (B.residual_tight hβ hiid).log_approx
    (fun _ => A.integralLimit_pos hβ _) (A.evidence_error hiid hβ U hU)

/-- Plug-in temperatures can use the same data, with no rate assumption. -/
def adaptive (hiid : IsIIDSample q Xs P) (hβ : 0 < β) {b : ℕ × Ω → ℝ}
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) :
    Response q Xs P (fun n ω => B.residual (b (n, ω)) Xs (n, ω)) where
  block := A.charts
  out := (A.response hiid hβ).out
  continuous_out := (A.response hiid hβ).continuous_out
  measurable n := by
    have hf := adaptive_energy_measurable B.standing.measurable
      (B.prior.continuousOn.integrableOn_compact B.standing.compact) hiid (hm n) n
    have hp := (hm n).mul (aemeasurable_const (b := (n : ℝ)) |>.mul
      (B.measurable_fit hiid n).aemeasurable)
    apply ((hf.sub hp).sub (aemeasurable_const (b := B.penalty n))).congr
    exact ae_of_all _ fun ω => by
      change B.energy _ Xs (n, ω) - _ - _ = _
      rw [B.energy_eq]
      simp only [Pi.mul_apply]
      ring
  error U hU := by
    have h := (B.concaveRemainder hiid).eval_sub hβ hb
    have ht := h.add ((A.response hiid hβ).error U hU)
    rw [zero_add] at ht
    exact ht.congr fun x => sub_add_sub_cancel _ _ _

end Basin.Atlas

namespace Basin

variable {J : Type*} [IsProbabilityMeasure q] (D : I → Basin q)
  (g : J → X → ℝ) (b : I → ℕ × Ω → ℝ)

/-- Reference statistics and order-one residuals on the same sample. -/
def fluctuations (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : J ⊕ I → ℝ :=
  Sum.elim (fun j => Response.statistic q Xs (g j) n ω)
    (fun i => (D i).residual (b i (n, ω)) Xs (n, ω))

variable (A : ∀ i, (D i).Atlas) (hiid : IsIIDSample q Xs P)
  (hg : ∀ j, Measurable (g j)) (h₂ : ∀ j, MemLp (g j) 2 q)
  {β : I → ℝ} (hβ : ∀ i, 0 < β i) (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P)
  (hb : ∀ i, Tendsto (b i) (inProbability P) (𝓝 (β i)))

/-- Point evaluations for the scalar statistics and negative log local
stochastic integrals for the resolved basins. -/
def responses : ∀ k : J ⊕ I, Response q Xs P (fun n ω => fluctuations D g b Xs n ω k)
  | .inl j => Response.scalar hiid (g j) (hg j) (h₂ j)
  | .inr i => (A i).adaptive hiid (hβ i) (hm i) (hb i)

/-- Joint order-one asymptotics with explicit common field. The family
can include multiple temperatures for one basin, heterogeneous parameter
dimensions, or arbitrary square-integrable statistics of interest. -/
theorem coupled [Finite I] [Finite J] :
    let R := responses D g b A hiid hg h₂ hβ hm hb
    let F := fun k => (R k).block
    ∃ (Q : Measure C(LocalField.Domain F, ℝ)) (_ : IsProbabilityMeasure Q)
      (E : EmpiricalProcessLimit q (LocalField.observations F) Xs P Q),
        TendstoInDistribution (fluctuations D g b Xs) atTop
          (Response.evaluate R ∘ E.Ψlim) (fun _ => P) Q := by
  exact Response.joint (responses D g b A hiid hg h₂ hβ hm hb) hiid

end Basin

end Rati.SLT.Phase
