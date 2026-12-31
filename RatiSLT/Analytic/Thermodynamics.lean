/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.WBICLaw
import RatiSLT.Phase.Thermal
import SLT.BayesGibbs.HalfRadial.Measure

/-!
# Posterior temperature curves from the Watanabe chart field

The exponential tilt on a resolved face has reference measure
dρ(u) t^(λ-1) dt and statistic √t z(u) - t. Every derivative of its
partition function gives a moment under the limiting tilt. The same
joint empirical field approximates all these moments, uniformly on any
compact set of positive temperatures. The sample-side assumptions are
exactly those of the free energy formula, even for high moment orders.

In particular both the derivative and curvature of the empirical free
energy are controlled at any fixed positive inverse temperature. The
curvature here involves the variance of the **total** training loss.
It differs from a sum of pointwise posterior variances.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory

namespace Thermal

section Cone
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Measure K) [IsFiniteMeasure ρ] {lam β : ℝ}

/-- Infinite base measure for the limiting tilt. -/
def cone (lam : ℝ) : Measure (K × ℝ) :=
  (ρ.prod (volume.restrict (Ioi 0))).withDensity
    (fun p => ENNReal.ofReal (p.2 ^ (lam-1)))

def statistic (z : C(K, ℝ)) (p : K × ℝ) := √p.2 * z p.1 - p.2

theorem cone_integral (hl : 0 < lam) (hp : 0 < β) (z : C(K, ℝ)) :
    mgf (statistic z) (cone ρ lam) β = GaussianPosterior.compactD β lam ρ z := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let f (p : K × ℝ) := p.2 ^ (lam-1) * exp (-(β*p.2) + β*√p.2*z p.1)
  have hf : Measurable f := by unfold f; fun_prop
  have hi : Integrable f (ρ.prod ν) := by
    refine (integrable_prod_iff hf.aestronglyMeasurable).mpr ⟨.of_forall fun u =>
      NormalCrossing.integrableOn_rpow_mul_exp_frozen hl hp (ξ := z u) le_rfl, ?_⟩
    refine (GaussianPosterior.integrable_fluctuation_comp ρ hp hl z).congr
      (.of_forall fun u => ?_)
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
    change 0 < t at ht
    rw [Real.norm_eq_abs, abs_of_nonneg]
    dsimp [f]
    positivity
  have hm : Measurable (fun p : K × ℝ => ENNReal.ofReal (p.2 ^ (lam-1))) := by fun_prop
  rw [mgf, cone, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (b := ∫ p, f p ∂ρ.prod ν) (integral_congr_ae ?_) (integral_prod f hi)
  filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ρ)).ae
    (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with p hp'
  change 0 < p.2 at hp'
  dsimp only [statistic, f, smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 2
  ring

end Cone

/-- The k-th moment of the loss (the negative tilt statistic). -/
def moment (k : ℕ) (v : ℕ → ℝ) := (-1 : ℝ)^k * v k / v 0

def variance (v : ℕ → ℝ) := moment 2 v - moment 1 v ^ 2

theorem continuousAt_moment (k : ℕ) {v : ℕ → ℝ} (h : v 0 ≠ 0) :
    ContinuousAt (moment k) v :=
  (continuousAt_const.mul (continuous_apply k).continuousAt).div
    (continuous_apply 0).continuousAt h

theorem continuousAt_variance {v : ℕ → ℝ} (h : v 0 ≠ 0) : ContinuousAt variance v :=
  (continuousAt_moment 2 h).sub ((continuousAt_moment 1 h).pow 2)

variable {F : ℕ → ℝ → ℝ} {β : ℝ}

theorem Family.log_derivative (h : Family F) (hp : 0 < β) (hn : F 0 β ≠ 0) :
    HasDerivAt (fun b => -log (F 0 b)) (moment 1 (jet F β)) β := by
  simpa [moment, jet, neg_div] using! ((h.slope 0 hp).log hn).neg

theorem Family.mean_derivative (h : Family F) (hp : 0 < β) (hn : F 0 β ≠ 0) :
    HasDerivAt (fun b => moment 1 (jet F b)) (-variance (jet F β)) β := by
  have hd := ((h.slope 1 hp).neg.div (h.slope 0 hp) hn)
  simp only [variance, moment, jet, pow_one, neg_one_mul, even_two.neg_one_pow, one_mul]
  convert hd using 1
  simp only [Pi.neg_apply]
  field_simp
  ring

end Thermal

namespace Basin
open Thermal

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {Xs : ℕ → Ω → X} {x : ℕ × Ω} {β : ℝ}

section Empirical
variable (B) (Xs) (x)

/-- Derivatives of the partition function with the reference and
the temperature-independent resolution penalty removed. -/
def partition (k : ℕ) (b : ℝ) := exp (B.penalty x.1) *
  raw (priorMeasure B.φ B.W) (B.statistic Xs x) k b

def lossMoment (k : ℕ) (b : ℝ) :=
  ∫ w, (-B.statistic Xs x w)^k ∂posteriorMeasure B.p B.w₀ B.W B.φ b Xs x.1 x.2

def susceptibility (b : ℝ) :=
  B.lossMoment Xs x 2 b - B.lossMoment Xs x 1 b ^ 2

theorem partition_zero (b : ℝ) :
    B.partition Xs x 0 b = exp (B.penalty x.1) * B.relative b Xs x := by
  rw [partition, zero, B.mgf_relative]

theorem lossMoment_eq (k : ℕ) (b : ℝ) :
    B.lossMoment Xs x k b = Thermal.moment k (jet (B.partition Xs x) b) := by
  have he (w) : b * B.statistic Xs x w =
      -(x.1 * b * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w) := by unfold statistic; ring
  rw [lossMoment, B.tilt, integral_expMeasure_eq_ratio _
    ((B.measurable_loss Xs x).const_mul (x.1 * b)), Thermal.moment]
  simp only [jet, partition, mul_left_comm ((-1:ℝ)^k) (exp _)]
  rw [mul_div_mul_left _ _ (exp_pos _).ne']
  simp only [raw, he, pow_zero, one_mul, ← integral_const_mul]
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [← mul_assoc, ← mul_pow, neg_one_mul]

theorem first_moment (b : ℝ) : B.lossMoment Xs x 1 b = B.training Xs x b := by
  simp [lossMoment, statistic, training, gibbsTrainingError, integral_const_mul]

theorem susceptibility_eq (b : ℝ) :
    B.susceptibility Xs x b = Thermal.variance (jet (B.partition Xs x) b) := by
  simp only [susceptibility, lossMoment_eq, Thermal.variance]

end Empirical

namespace Valid

theorem family (h : B.Valid Xs x) : Family (B.partition Xs x) :=
  (Thermal.family fun b _ => h.integrable b).scale (exp_pos _).le

theorem partition_pos (h : B.Valid Xs x) (b : ℝ) : 0 < B.partition Xs x 0 b := by
  rw [partition_zero]
  exact mul_pos (exp_pos _) (h.positive _)

theorem partition_eq (h : B.Valid Xs x) (b : ℝ) :
    B.partition Xs x 0 b = exp (-B.residual b Xs x) := by
  have he := B.energy_eq b Xs x
  rw [energy, freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    h.pos B.standing.mem _ _ (h.positive b)] at he
  rw [partition_zero, ← exp_log (h.positive b), ← exp_add]
  unfold relative
  unfold fit at he
  congr 1
  linarith

theorem wbic_derivative (h : B.Valid Xs x) (hp : 0 < β) :
    HasDerivAt (B.wbic Xs x) (-B.susceptibility Xs x β) β := by
  rw [susceptibility_eq]
  have hd := (h.family.mean_derivative hp (h.partition_pos _).ne').const_add
    (x.1 * B.fit Xs x)
  simpa only [← lossMoment_eq, first_moment] using! hd

end Valid

namespace Atlas
attribute [local instance] ResolutionAtlas.faceMetric

variable (A : B.Atlas)

/-- The k-th derivative of the limiting partition function, evaluated
on the full chart field of the same sample. -/
def limiting (z : A.R.ChartFunctions) : ℕ → ℝ → ℝ :=
  raw (cone A.R.essentialFaceMeasure A.R.rlct) (Thermal.statistic (A.R.chartFieldCM z))

def terminalMoment (k : ℕ) (b : ℝ) (z : A.R.ChartFunctions) :=
  Thermal.moment k (jet (A.limiting z) b)

def terminalVariance (b : ℝ) (z : A.R.ChartFunctions) :=
  Thermal.variance (jet (A.limiting z) b)

theorem limiting_zero (z : A.R.ChartFunctions) (hp : 0 < β) :
    A.limiting z 0 β = A.R.limitFunctional β z := by
  rw [limiting, zero, cone_integral _ A.R.rlct_pos hp,
    A.R.toResolutionAtlas.compactD_essentialFaceMeasure hp,
    A.R.toResolutionAtlas.toChartFunctions_chartFieldCM]

theorem limiting_pos (z : A.R.ChartFunctions) (hp : 0 < β) :
    0 < A.limiting z 0 β := (A.limiting_zero z hp).symm ▸ A.R.limitFunctional_pos hp z

theorem limiting_family (z : A.R.ChartFunctions) : Family (A.limiting z) := by
  refine Thermal.family fun b hp => ?_
  by_contra hn
  exact (A.limiting_pos z hp).ne' (by rw [limiting, zero, mgf, integral_undef hn])

theorem limiting_continuous (hp : 0 < β) : Continuous (fun z => A.limiting z 0 β) := by
  simp only [A.limiting_zero _ hp]
  exact A.R.toResolutionAtlas.continuous_limitFunctional hp

theorem terminal_derivative (hp : 0 < β) (z : A.R.ChartFunctions) :
    HasDerivAt (fun b => A.terminal b z) (A.terminalMoment 1 β z) β := by
  refine ((A.limiting_family z).log_derivative hp (A.limiting_pos _ hp).ne')
    |>.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hp] with b hb
  rw [terminal, A.limiting_zero _ hb]

theorem terminal_curvature (hp : 0 < β) (z : A.R.ChartFunctions) :
    HasDerivAt (fun b => A.terminalMoment 1 b z) (-A.terminalVariance β z) β :=
  (A.limiting_family z).mean_derivative hp (A.limiting_pos _ hp).ne'

/-- Joint continuity in both the inverse temperature and the field. -/
theorem jet_limit {α : Type*} {l : Filter α} {t : α → ℝ} {y : α → A.R.ChartFunctions}
    {z : A.R.ChartFunctions} (hp : 0 < β) (ht : Tendsto t l (𝓝 β)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun x => jet (A.limiting (y x)) (t x)) l (𝓝 (jet (A.limiting z) β)) :=
  tendsto_pi_nhds.mpr fun k => Thermal.moving (U := fun x => A.limiting (y x))
    (.of_forall fun _ => A.limiting_family _) (A.limiting_family z)
    (fun _ hb => (A.limiting_continuous hb).continuousAt.tendsto.comp hy) k hp ht

theorem moment_limit (k : ℕ) {α : Type*} {l : Filter α} {t : α → ℝ} {y : α → A.R.ChartFunctions}
    {z : A.R.ChartFunctions} (hp : 0 < β) (ht : Tendsto t l (𝓝 β)) (hy : Tendsto y l (𝓝 z)) :
    Tendsto (fun x => A.terminalMoment k (t x) (y x)) l (𝓝 (A.terminalMoment k β z)) :=
  (Thermal.continuousAt_moment k (v := jet (A.limiting z) β)
    (A.limiting_pos z hp).ne').tendsto.comp (A.jet_limit hp ht hy)

theorem continuous_terminalMoment (k : ℕ) (hp : 0 < β) : Continuous (A.terminalMoment k β) :=
  continuous_iff_continuousAt.mpr fun _ => A.moment_limit k hp tendsto_const_nhds tendsto_id

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  [IsProbabilityMeasure q]

theorem field_weak (hiid : IsIIDSample q Xs P) :
    ∃ (μ : Measure A.R.ChartFunctions) (_ : IsProbabilityMeasure μ),
      TendstoInDistribution (fun n ω => A.field Xs (n, ω)) atTop id (fun _ => P) μ := by
  let D : Unit → Basin q := fun _ => B
  let T : ∀ i, (D i).Atlas := fun _ => A
  obtain ⟨ν, hν, h⟩ := chart_law T hiid
  let f (z : ChartSpace T) := z ()
  have hc : Continuous f := continuous_apply ()
  have ht := h.limit.continuous_comp hc
  have hp : IsProbabilityMeasure (ν.map f) :=
    (Measure.isProbabilityMeasure_map_iff hc.measurable.aemeasurable).mpr hν
  refine ⟨_, hp, ht.forall_aemeasurable, aemeasurable_id, ?_⟩
  simpa only [Function.comp_id, Measure.map_id] using! ht.tendsto

theorem partition_limit (hiid : IsIIDSample q Xs P) (hp : 0 < β) :
    Tendsto (fun x => B.partition Xs x 0 β - A.limiting (A.field Xs x) 0 β)
      (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, h⟩ := A.field_weak hiid
  have he := A.terminal_error hiid hp (b := fun _ => β)
    (fun _ => aemeasurable_const) tendsto_const_nhds
  have hv : ∀ᶠ x in inProbability P, B.Valid Xs x :=
    eventually_of_ae (.of_forall fun n => (B.ae_valid hiid).mono fun _ hw => hw n)
  refine tendsto_def.mpr fun s hs => Thermal.transfer h fun z l hl hz => ?_
  have ht : Tendsto (fun x => A.terminal β (A.field Xs x)) l (𝓝 (A.terminal β z)) :=
    (A.terminal_continuous hp).continuousAt.tendsto.comp hz
  have hr := ((he.mono_left hl).add ht).neg.rexp.sub ht.neg.rexp
  simp only [sub_add_cancel, zero_add, sub_self] at hr
  filter_upwards [hv.filter_mono hl, hr.eventually hs] with x hx hx'
  rw [hx.partition_eq, A.limiting_zero]
  · simpa only [terminal, neg_neg, exp_log (A.R.limitFunctional_pos hp _)] using! hx'
  · exact hp

/-- Uniform approximation of any continuous response of the scaled
partition function and its derivatives. -/
theorem thermal_response (hiid : IsIIDSample q Xs P)
    {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0)
    {F : Type*} [PseudoMetricSpace F] {g : (ℕ → ℝ) → F}
    (hg : ∀ z, ∀ b ∈ K, ContinuousAt g (jet (A.limiting z) b)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ b ∈ K, dist (g (jet (B.partition Xs x) b))
      (g (jet (A.limiting (A.field Xs x)) b)) < ε := by
  obtain ⟨μ, hμ, h⟩ := A.field_weak hiid
  exact Thermal.response h (U := B.partition Xs)
    (eventually_of_ae (.of_forall fun n => (B.ae_valid hiid).mono fun _ hw => (hw n).family))
    A.limiting_family (fun _ => A.limiting_continuous) (fun _ => A.partition_limit hiid)
    hk hp hg hε

theorem posterior_moments (hiid : IsIIDSample q Xs P) (k : ℕ)
    {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ b ∈ K,
      |B.lossMoment Xs x k b - A.terminalMoment k b (A.field Xs x)| < ε := by
  simpa only [Real.dist_eq, lossMoment_eq, terminalMoment] using
    A.thermal_response hiid hk hp (g := Thermal.moment k) (fun z _ hb =>
      Thermal.continuousAt_moment _ (A.limiting_pos z (hp hb)).ne') hε

theorem posterior_variance (hiid : IsIIDSample q Xs P)
    {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ b ∈ K,
      |B.susceptibility Xs x b - A.terminalVariance b (A.field Xs x)| < ε := by
  simpa only [Real.dist_eq, susceptibility_eq, terminalVariance] using
    A.thermal_response hiid hk hp (g := Thermal.variance) (fun z _ hb =>
      Thermal.continuousAt_variance (A.limiting_pos z (hp hb)).ne') hε

/-- Control of training error throughout a closed temperature interval,
including arbitrary choices made after seeing the data. -/
theorem training_curve (hiid : IsIIDSample q Xs P)
    {K : Set ℝ} (hk : IsCompact K) (hp : K ⊆ Ioi 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in inProbability P, ∀ b ∈ K,
      |B.training Xs x b - A.terminalMoment 1 b (A.field Xs x)| < ε := by
  simpa only [first_moment] using A.posterior_moments hiid 1 hk hp hε

theorem training_terminal (hiid : IsIIDSample q Xs P) {b : ℕ × Ω → ℝ} (hp : 0 < β)
    (hb : Tendsto b (inProbability P) (𝓝 β)) :
    Tendsto (fun x => B.training Xs x (b x) - A.terminalMoment 1 β (A.field Xs x))
      (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, h⟩ := A.field_weak hiid
  have hK : IsCompact (band β) := isCompact_Icc
  have hsub : band β ⊆ Ioi 0 := fun _ he => (half_pos hp).trans_le he.1
  have ht : Tendsto (fun x => B.training Xs x (b x) -
      A.terminalMoment 1 (b x) (A.field Xs x)) (inProbability P) (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    filter_upwards [A.training_curve hiid hK hsub hε,
      hb.eventually (mem_interior_iff_mem_nhds.mp (inside hp))] with x hx hx'
    rw [Real.dist_eq, sub_zero]
    exact hx _ hx'
  refine tendsto_def.mpr fun s hs => Thermal.transfer h fun z l hl hz => ?_
  have hy : Tendsto (A.field Xs) l (𝓝 z) := hz
  have he := (A.moment_limit 1 hp (hb.mono_left hl) hy).sub
    (A.moment_limit 1 hp tendsto_const_nhds hy)
  have hh := (ht.mono_left hl).add he
  simp only [sub_add_sub_cancel, sub_self, add_zero] at hh
  exact hh.eventually hs

end Atlas

end Basin
end Rati.SLT.Phase
