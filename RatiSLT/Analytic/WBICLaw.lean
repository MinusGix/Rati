/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.QuadraticSwitch
import RatiSLT.Analytic.Rotation

/-!
# Joint limiting experiment for the corrections to WBIC

Resolve a finite family of basins simultaneously on the same data.
The Gaussian lives on the product of the resolved chart spaces.
Linear and quadratic forms on this field give the leading WBIC
fluctuations, while the very same field drives the terminal Wat09
free energy. This coupling matters even for one basin when calibrating
the temperature to the empirical marginal likelihood.

The directions of variation of the joint Gaussian depend only on
linear identities between the one-observation innovations. No full
support assumption on any of the charts is required.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}
  {B C : Basin q}

namespace Atlas
variable (A : B.Atlas)

omit [MeasurableSpace Ω] in
theorem lift_field {U : C((α : A.R.ι) × cube B.d (A.R.b α), ℝ)}
    {n : ℕ} {ω : Ω} (h : ∀ u, U u = empiricalProcess q
      (fun x (p : (α : A.R.ι) × cube B.d (A.R.b α)) => A.L.a p.1 x p.2) Xs n ω u) :
    A.field Xs (n, ω) = -(A.R.toChartFunctions U) := by
  funext α
  ext u
  change A.field Xs (n, ω) α u = -(U ⟨α, u⟩)
  rw [h]
  simp only [field, ResolutionAtlas.ResolvedLikelihood.chartProcess, ContinuousMap.smul_apply,
    ContinuousMap.sum_apply, ContinuousMap.sub_apply, ResolutionAtlas.chartMonomial,
    ContinuousMap.coe_mk, smul_eq_mul,
    empiricalProcess, neg_mul, A.L.mean]

/-- Terminal response to the signed field used for the WBIC corrections. -/
def terminal (β : ℝ) (z : A.R.ChartFunctions) := -log (A.R.limitFunctional β z)

theorem terminal_continuous {β : ℝ} (hp : 0 < β) : Continuous (A.terminal β) :=
  ((A.R.toResolutionAtlas.continuous_limitFunctional hp).log
    (fun z => (A.R.limitFunctional_pos hp z).ne')).neg

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

theorem terminal_error (hiid : IsIIDSample q Xs P)
    {β : ℝ} (hp : 0 < β) {b : ℕ × Ω → ℝ} (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 β)) :
    Tendsto (fun x => B.residual (b x) Xs x - A.terminal β (A.field Xs x))
      (inProbability P) (𝓝 0) := by
  have hv (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨Q, hQ, ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hv hl hiid.indep
  refine ((A.adaptive hiid hp hm hb).error E.Ψ E.Ψ_ae_eq).congr'
    (eventually_of_ae (Eventually.of_forall fun n => ?_))
  filter_upwards [E.Ψ_ae_eq n] with ω hω
  rw [A.lift_field hω]
  rfl

end Atlas

section Joint
variable [Fintype I] {D : I → Basin q} (A : ∀ i, (D i).Atlas)

/-- The product permits different dimension, loss, RLCT and multiplicity in each basin. -/
abbrev ChartSpace := (i : I) → (A i).R.ChartFunctions

def innovations (x : X) : ChartSpace A := fun i => (A i).innovation x

def fields (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ChartSpace A :=
  fun i => (A i).field Xs (n, ω)

omit [Fintype I] in
theorem innovations_measurable : Measurable (innovations A) :=
  measurable_pi_iff.mpr fun i => (A i).measurable_innovation

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

theorem innovations_second : MemLp (innovations A) 2 q := by
  have h : MemLp (fun x => ∑ i, ‖(A i).innovation x‖) 2 q :=
    memLp_finsetSum Finset.univ (fun i _ => (A i).memLp_innovation.norm)
  refine h.of_le (innovations_measurable A).aestronglyMeasurable (.of_forall fun x => ?_)
  rw [norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)]
  exact (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => norm_nonneg _)).mpr fun i =>
    Finset.single_le_sum (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem innovations_center : ∫ x, innovations A x ∂q = 0 := by
  funext i
  rw [eval_integral (integrable_pi_iff.mp ((innovations_second A).integrable (by norm_num)))]
  exact (A i).mean_innovation

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] [Fintype I] in
theorem fields_eq (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    fields A Xs n ω = (√n)⁻¹ • ∑ i ∈ Finset.range n, innovations A (Xs i ω) := by
  funext j
  simp only [fields, Pi.smul_apply, Finset.sum_apply, Atlas.field_eq, innovations]

/-- One field for all temperatures, all basins, and all orders of the response. -/
structure ChartLaw (Xs : ℕ → Ω → X) (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure (ChartSpace A)) [IsProbabilityMeasure μ] : Prop where
  matching : Rotation.Matching q (innovations A) μ
  limit : TendstoInDistribution (fields A Xs) atTop id (fun _ => P) μ

theorem chart_law (hiid : IsIIDSample q Xs P) :
    ∃ (μ : Measure (ChartSpace A)) (_ : IsProbabilityMeasure μ), ChartLaw A Xs P μ := by
  let F i := (A i).charts
  obtain ⟨Q, hQ, ⟨E⟩⟩ := LocalField.process F hiid
  let H (z : C(LocalField.Domain F, ℝ)) : ChartSpace A :=
    fun i => -((A i).R.toChartFunctions (LocalField.restrict F i z))
  have hc : Continuous H := continuous_pi fun i =>
    ((A i).R.toResolutionAtlas.continuous_toChartFunctions.comp
      (LocalField.continuous_restrict F i)).neg
  let μ := Q.map (H ∘ E.Ψlim)
  have ht := E.tendsto.continuous_comp hc
  have hp : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff ht.aemeasurable_limit).mpr hQ
  have hz : TendstoInDistribution (fields A Xs) atTop id (fun _ => P) μ := by
    refine TendstoInDistribution.congr ?_ EventuallyEq.rfl
      (show TendstoInDistribution (fun n => H ∘ E.Ψ n) atTop id (fun _ => P) μ from
        ⟨ht.forall_aemeasurable, aemeasurable_id, by simpa only [Measure.map_id] using ht.tendsto⟩)
    intro n
    filter_upwards [E.Ψ_ae_eq n] with ω hω
    funext i
    exact ((A i).lift_field (U := LocalField.restrict F i (E.Ψ n ω))
      (fun u => hω ⟨i, u⟩)).symm
  refine ⟨μ, hp, .of_clt hiid (innovations_measurable A) (innovations_second A)
    (innovations_center A) ?_, hz⟩
  exact hz.congr (fun n => .of_forall (fields_eq A Xs n)) .rfl

namespace ChartLaw
variable {A} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)
include h

omit [IsProbabilityMeasure q] in
/-- Convergence together with arbitrary finitely many continuous functions of the field.
The additional data-dependent observations need only agree in probability. -/
theorem extend {Y : ℕ × Ω → I → ℝ} {f : ChartSpace A → I → ℝ}
    (hc : Continuous f) (hm : ∀ n, AEMeasurable (fun ω => Y (n, ω)) P)
    (he : ∀ i, Tendsto (fun x => Y x i - f (fields A Xs x.1 x.2) i)
      (inProbability P) (𝓝 0)) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω, Y (n, ω))) atTop
      (fun z => (z, f z)) (fun _ => P) μ := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _
    (h.limit.continuous_comp (continuous_id.prodMk hc)) ?_
    (fun n => (h.limit.forall_aemeasurable n).prodMk (hm n))
  let e (x : ℕ × Ω) := ((0 : ChartSpace A), Y x - f (fields A Xs x.1 x.2))
  have ht : Tendsto e (inProbability P) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr he)
  convert! (tendsto_inProbability_iff (f := e) (a := 0)).mp ht with n ω
  simp only [Pi.sub_apply, Function.comp_apply, id_eq, Prod.mk_sub_mk, sub_self, e]

/-- All order-one remainders and their inputs jointly. In particular,
the powers may be chosen after seeing the sample. -/
theorem joint (hiid : IsIIDSample q Xs P)
    {b : I → ℕ × Ω → ℝ} {β : I → ℝ} (hp : ∀ i, 0 < β i)
    (hm : ∀ i n, AEMeasurable (fun ω => b i (n, ω)) P)
    (hb : ∀ i, Tendsto (b i) (inProbability P) (𝓝 (β i))) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω,
        fun i => (D i).residual (b i (n, ω)) Xs (n, ω))) atTop
      (fun z => (z, fun i => (A i).terminal (β i) (z i))) (fun _ => P) μ :=
  h.extend (continuous_pi fun i => ((A i).terminal_continuous (hp i)).comp (continuous_apply i))
    (fun n => AEMeasurable.of_eval fun i =>
      ((A i).adaptive hiid (hp i) (hm i) (hb i)).measurable n)
    (fun i => (A i).terminal_error hiid (hp i) (hm i) (hb i))

end ChartLaw
end Joint

/-- A measurable temperature computed using only the two free energy
observables, even if there is a flat WBIC curve at a small date.
The rational search is confined to the logarithmic window. -/
def calibration (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  Crossing.cut (fun a => B.energy 1 Xs x + log B.mass - B.wbic Xs x a) (1 / log x.1)

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_calibration (B : Basin q) (hiid : IsIIDSample q Xs P) (n : ℕ) :
    AEMeasurable (fun ω => B.calibration Xs (n, ω)) P := by
  refine Crossing.measurable_cut
    (E := fun ω a => B.energy 1 Xs (n, ω) + log B.mass - B.wbic Xs (n, ω) a)
    (b := fun _ => 1 / log n) aemeasurable_const fun r => ?_
  exact ((B.measurable_energy hiid 1 n).add_const (log B.mass)).sub
    (((B.measurable_fit hiid n).const_mul (n:ℝ)).add
      (B.measurable_training hiid n (measurable_const (a := (r:ℝ))))).aemeasurable

/-- On events of probability approaching one the reading is the
unique optimal inverse temperature. -/
theorem calibrated_ae (B : Basin q) (hiid : IsIIDSample q Xs P) :
    ∀ᶠ x in inProbability P, B.calibration Xs x = B.optimal Xs x ∧
      ∀ t, B.Optimal Xs x t ↔ t = B.calibration Xs x := by
  obtain ⟨hu, ht⟩ := B.optimal_consistent hiid
  have hb : Tendsto (fun x => B.optimal Xs x * log x.1) (inProbability P) (𝓝 1) :=
    tendsto_inProbability_iff.mpr ht
  filter_upwards [hu, hb.eventually (Ioo_mem_nhds (show (1:ℝ)/2 < 1 by norm_num)
    (show (1:ℝ) < 2 by norm_num)), (Profile.log_top.comp horizon).eventually_gt_atTop 0,
    (B.tempering_invLog hiid one_pos).valid] with x hx he hl hv
  change 0 < log x.1 at hl
  let F a := B.energy 1 Xs x + log B.mass - B.wbic Xs x a
  have hm : StrictMonoOn F (Icc ((1 / log x.1)/2) (2 * (1 / log x.1))) :=
    fun _ _ _ _ hab => sub_lt_sub_left
      (add_lt_add_right (hv.strictAnti (hv.unique_iff.mp hx) hab) _) _
  have ha : B.optimal Xs x ∈ Ioo ((1 / log x.1)/2) (2 * (1 / log x.1)) := by
    rw [mem_Ioo, div_right_comm, div_lt_iff₀ hl, ← mul_div_assoc, lt_div_iff₀ hl, mul_one]
    exact he
  have hz : F (B.optimal Xs x) = 0 := sub_eq_zero.mpr hv.optimal_spec.2.symm
  have h₁ : B.optimal Xs x = B.calibration Xs x :=
    ((Crossing.of_root hm ha hz).tied (Ioo_subset_Icc_self ha)).mp hz
  refine ⟨h₁.symm, fun t => ?_⟩
  rw [← h₁]
  exact ⟨fun ht => hx.unique ht hv.optimal_spec, fun ht => ht.symm ▸ hv.optimal_spec⟩

namespace Atlas
variable (A : B.Atlas)

/-- The limit of the order-one part of the inverse calibration,
with both the empirical and the asymptotic prior normalization. -/
def calibrationLimit (z : A.R.ChartFunctions) :=
  A.terminal 1 z + log B.mass + (B.m - (1:ℝ)) +
    A.varianceForm z + A.correction z ^ 2 / (2 * B.lam)

theorem calibrationLimit_continuous : Continuous A.calibrationLimit :=
  ((((A.terminal_continuous one_pos).add continuous_const).add continuous_const).add
    A.varianceForm_continuous).add ((A.correction.continuous.pow 2).div_const _)

theorem calibration_limit_error (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => A.discrepancy Xs (B.calibration Xs) x -
      A.calibrationLimit (A.field Xs x)) (inProbability P) (𝓝 0) := by
  have ht := (A.optimal_adjustment hiid).add
    (A.terminal_error hiid one_pos (b := fun _ => 1) (fun _ => aemeasurable_const)
      tendsto_const_nhds)
  rw [zero_add] at ht
  refine ht.congr' ?_
  filter_upwards [B.calibrated_ae hiid] with x hx
  simp only [discrepancy, hx.1, calibrationLimit, adjustment, quadraticScore, score]
  ring

omit [IsProbabilityMeasure P] in
theorem calibration_measurable (hiid : IsIIDSample q Xs P) (n : ℕ) :
    AEMeasurable (fun ω => A.discrepancy Xs (B.calibration Xs) (n, ω)) P := by
  have hm := (B.measurable_calibration hiid n).inv
  have hs : Measurable (fun ω => A.score Xs (n, ω)) :=
    A.correction.continuous.measurable.comp (A.field_measurable hiid n)
  simp only [discrepancy]
  exact (((hm.sub_const (log n)).const_mul B.lam).add_const
    (((B.m:ℝ) - 1) * log (log n))).sub (hs.mul_const (√(log n))).aemeasurable

end Atlas

namespace ChartLaw
variable [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

/-- The full order-one law of the inverse calibrations, jointly with
the entire input field and therefore with every linear or quadratic
score. The same Gaussian draw drives all terms. -/
theorem calibration_joint (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω,
        fun i => (A i).discrepancy Xs ((D i).calibration Xs) (n, ω))) atTop
      (fun z => (z, fun i => (A i).calibrationLimit (z i))) (fun _ => P) μ :=
  h.extend (continuous_pi fun i => (A i).calibrationLimit_continuous.comp (continuous_apply i))
    (fun n => AEMeasurable.of_eval fun i => (A i).calibration_measurable hiid n)
    (fun i => (A i).calibration_limit_error hiid)

/-- Exact test for a closed constraint on the limiting field. It is
enough to check all finite linear combinations of innovations on a
single conull observation set. Conversely every such constraint on
the Gaussian already holds on one of these spans. -/
theorem closed_iff (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
    {S : Set (ChartSpace A)} (hs : IsClosed S) :
    (∀ᵐ z ∂μ, z ∈ S) ↔ ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
      ∀ w : Fin n → ℝ, (∑ j, w j • innovations A (x j)) ∈ S := by
  constructor
  · intro hz
    refine ⟨{x | innovations A x ∈ μ.support}, h.matching.feature,
      fun n x hx w => Measure.support_subset_of_isClosed hs hz ?_⟩
    refine (h.matching.support_iff _).mpr fun L hL => ?_
    rw [map_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [map_smul, (h.matching.support_iff _).mp (hx j) L hL, smul_zero]
  rintro ⟨V, hv, he⟩
  have ha (n : ℕ) : P.map (fields A Xs n) Sᶜ = 0 := by
    rw [Measure.map_apply_of_aemeasurable (h.limit.forall_aemeasurable n)
      hs.isOpen_compl.measurableSet]
    have hi : ∀ᵐ ω ∂P, ∀ j, Xs j ω ∈ V :=
      ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hv
    suffices ∀ᵐ ω ∂P, fields A Xs n ω ∈ S from this
    filter_upwards [hi] with ω hω
    have ht := he n (fun j => Xs j ω) (fun j => hω j) (fun _ => (√n)⁻¹)
    rw [← Finset.smul_sum, Fin.sum_univ_eq_sum_range (fun j => innovations A (Xs j ω))] at ht
    rwa [fields_eq]
  have hu := ProbabilityMeasure.le_liminf_measure_open_of_tendsto h.limit.tendsto hs.isOpen_compl
  change μ.map id Sᶜ ≤ liminf (fun n => P.map (fields A Xs n) Sᶜ) atTop at hu
  simp only [Measure.map_id, ha, liminf_const, nonpos_iff_eq_zero] at hu
  exact hu

/-- Any continuous statistic analytic along rotations of two draws
has a density unless it is constant on the limiting support. -/
theorem density_iff (h : ChartLaw A Xs P μ) {g : ChartSpace A → ℝ}
    (hc : Continuous g) (ha : Rotation.AlongArcs g) :
    μ.map g ≪ volume ↔ ∃ z ∈ μ.support, g z ≠ g 0 := by
  have hz : (0 : ChartSpace A) ∈ μ.support :=
    (h.matching.support_iff _).mpr fun L _ => map_zero L
  constructor
  · intro hd
    by_contra! hn
    have he : μ (g ⁻¹' {g 0}) = 0 := by
      rw [← Measure.map_apply hc.measurable (measurableSet_singleton _)]
      exact hd (measure_singleton _)
    obtain ⟨z, h₁, h₂⟩ := (show ∀ᵐ z ∂μ, z ∈ μ.support ∧ z ∉ g ⁻¹' {g 0} from
      (show ∀ᵐ z ∂μ, z ∈ μ.support from Measure.support_mem_ae).and
        (by simpa [ae_iff, Set.preimage] using he)).exists
    exact h₂ (hn z h₁)
  rintro ⟨z, hz', he⟩
  refine h.matching.invariant.density hc.measurable ha ?_
  rintro ⟨a, hh⟩
  have hr := Measure.support_subset_of_isClosed (μ := μ) (t := {z | g z = a})
    (isClosed_eq hc continuous_const) hh
  exact he ((show g z = a from hr hz').trans (show g 0 = a from hr hz).symm)

end ChartLaw

end Rati.SLT.Phase.Basin
