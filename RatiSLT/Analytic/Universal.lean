/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.IteratedLog
import RatiSLT.Analytic.Moments
import RatiSLT.Phase.Prediction

/-!
# Universal mixtures of empirical singular likelihoods

The local Wat09 conditions determine a polynomial evidence cost
relative to the basin's own optimum. They do not normalize a density.
We state the separate one-observation requirement for comparison with
a benchmark log score g, and prove it for ordinary dominated models
even when the truth does not have full support.

For fixed inverse temperatures in (0,1], every normalized ratio is a
test supermartingale. Its reference factor is itself a test process.
Consequently the local RLCT forces almost sure decay without a KL gap
or even integrability of the reference log score. Uniform control of
countable portfolios permits summation without a common analytic rate.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential
open scoped ENNReal

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  {P : Measure Ω} {Xs : ℕ → Ω → X} (B : Basin q) {g : X → ℝ} {β : ℝ}

/-- One-draw normalization relative to the benchmark. This is a separate
condition from the local geometry in `StandingAssumptions`. -/
structure LikelihoodBound (g : X → ℝ) : Prop where
  measurable : Measurable g
  ratio : ∀ w ∈ B.W, Integrable (fun x => exp (log (B.p w x) - g x)) q ∧
    (∫ x, exp (log (B.p w x) - g x) ∂q) ≤ 1

/-- The same per-observation loss bound must hold for the entire prior
support. The benchmark need not be the optimum. -/
def LossFloor (g : X → ℝ) (β L : ℝ) :=
  ∀ᵐ x ∂q, ∀ w ∈ B.W, -L ≤ β * (log (B.p w x) - g x)

/-- Normalization for a dominated experiment. Only the mass of p on
the support of the data law counts toward the expected ratio. -/
theorem likelihoodBound_of_density {μ : Measure X} {ρ : X → ℝ} (hm : Measurable ρ)
    (hd : q = μ.withDensity (fun x => ENNReal.ofReal (ρ x)))
    (hp : ∀ w ∈ B.W, 0 ≤ᵐ[μ] B.p w)
    (hi : ∀ w ∈ B.W, Integrable (B.p w) μ)
    (hn : ∀ w ∈ B.W, (∫ x, B.p w x ∂μ) ≤ 1) :
    B.LikelihoodBound (fun x => log (ρ x)) := by
  subst q
  refine ⟨hm.log, fun w hw => ?_⟩
  let r := fun x => exp (log (B.p w x) - log (ρ x))
  let u := fun x => (ENNReal.ofReal (ρ x)).toReal • r x
  have hpos := B.standing.pos
  rw [ae_withDensity_iff' hm.ennreal_ofReal.aemeasurable] at hpos
  have hle : u ≤ᵐ[μ] B.p w := by
    filter_upwards [hpos, hp w hw] with x hx h0
    by_cases hr : 0 < ρ x
    · have ht := hx (ENNReal.ofReal_pos.mpr hr).ne' w hw
      simp only [u, smul_eq_mul, ENNReal.toReal_ofReal hr.le, r,
        exp_sub, exp_log ht, exp_log hr]
      exact (mul_div_cancel₀ _ hr.ne').le
    · simpa [u, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hr)] using h0
  have hm' : Measurable u := by
    have he : Measurable (B.p w) := B.standing.measurable.comp
      (measurable_const.prodMk measurable_id)
    exact hm.ennreal_ofReal.ennreal_toReal.smul ((he.log.sub hm.log).exp)
  have hu : Integrable u μ := by
    refine integrable_of_le_of_le hm'.aestronglyMeasurable ?_ hle (integrable_zero _ _ _) (hi w hw)
    exact Eventually.of_forall fun x => mul_nonneg ENNReal.toReal_nonneg (exp_pos _).le
  have ht : ∀ᵐ x ∂μ, ENNReal.ofReal (ρ x) < ⊤ := .of_forall fun _ => ENNReal.ofReal_lt_top
  rw [integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal.aemeasurable ht,
    integrable_withDensity_iff_integrable_smul₀' hm.ennreal_ofReal.aemeasurable ht]
  exact ⟨hu, (integral_mono_ae hu (hi w hw) hle).trans (hn w hw)⟩

theorem mass_eq_prior : B.mass = (priorMeasure B.φ B.W).real univ := by
  simpa [mass] using (B.prior_integral (fun _ => 1)).symm

theorem mass_pos : 0 < B.mass := by
  let : IsFiniteMeasure (priorMeasure B.φ B.W) :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  let : NeZero (priorMeasure B.φ B.W) := ⟨B.prior_nonzero⟩
  rw [B.mass_eq_prior]
  exact measureReal_univ_pos

/-- Marginal likelihood relative to the benchmark, after normalizing
the basin's own prior. Model weights will be supplied separately. -/
def ratio (g : X → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  B.mass⁻¹ * ∫ w, Sequential.product
    (fun x => exp (β * (log (B.p w x) - g x))) Xs n ω ∂priorMeasure B.φ B.W

omit [MeasurableSpace Ω] in
theorem ratio_zero (g : X → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (ω : Ω) :
    B.ratio g β Xs 0 ω = 1 := by
  simp [ratio, Sequential.product, ← B.mass_eq_prior, B.mass_pos.ne']

omit [MeasurableSpace Ω] in
/-- Exact identity with the vendored unnormalized empirical evidence.
No positivity assumption on a realized prefix is needed for this algebra. -/
theorem ratio_evidence (g : X → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    B.ratio g β Xs n ω = B.mass⁻¹ * (exp (-(β * ∑ i ∈ Finset.range n, g (Xs i ω))) *
      evidence B.p B.W B.φ β Xs n ω) := by
  rw [ratio, B.prior_integral, evidence]
  rw [← integral_const_mul (exp _)]
  refine congrArg (B.mass⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards with w
  rw [Sequential.product, ← exp_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
    empiricalNegativeLogLikelihood, ← mul_assoc, ← exp_add]
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp
  congr 2
  field_simp
  ring

theorem ae_log_ratio (hiid : IsIIDSample q Xs P) (g : X → ℝ) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ n, 0 < B.ratio g β Xs n ω ∧
      log (B.ratio g β Xs n ω) = -B.energy β Xs (n, ω) -
        β * (∑ i ∈ Finset.range n, g (Xs i ω)) - log B.mass := by
  refine ae_all_iff.mpr fun n => ?_
  filter_upwards [ae_positive_evidence (β := β) B.standing B.prior B.zeroSet hiid n] with ω he
  rw [B.ratio_evidence]
  refine ⟨mul_pos (inv_pos.mpr B.mass_pos) (mul_pos (exp_pos _) he), ?_⟩
  rw [log_mul (inv_ne_zero B.mass_pos.ne') (mul_pos (exp_pos _) he).ne',
    log_inv, log_mul (exp_pos _).ne' he.ne', log_exp, energy, freeEnergy]
  ring

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P] {B : Basin q}

namespace LikelihoodBound

variable (h : B.LikelihoodBound g)
include h

theorem powers (hβ : β ∈ Icc (0 : ℝ) 1) {w : Fin B.d → ℝ} (hw : w ∈ B.W) :
    Integrable (fun x => exp (β * (log (B.p w x) - g x))) q ∧
    (∫ x, exp (β * (log (B.p w x) - g x)) ∂q) ≤ 1 := by
  obtain ⟨hi, he⟩ := h.ratio w hw
  have hm : Measurable (B.p w) :=
    B.standing.measurable.comp (measurable_const.prodMk measurable_id)
  let z (x : X) := log (B.p w x) - g x
  have hle (x) : exp (β * z x) ≤ β * exp (z x) + (1 - β) := by
    simpa only [smul_eq_mul, mul_zero, add_zero, exp_zero, mul_one] using
      convexOn_exp.2 (mem_univ (z x)) (mem_univ 0) hβ.1 (sub_nonneg.mpr hβ.2)
        (by ring : β + (1 - β) = 1)
  have hb := (hi.const_mul β).add (integrable_const (1 - β))
  have ht := integrable_of_le_of_le ((hm.log.sub h.measurable).const_mul β).exp.aestronglyMeasurable
    (Eventually.of_forall fun x => (exp_pos _).le) (Eventually.of_forall hle)
    (integrable_const 0) hb
  refine ⟨ht, (integral_mono ht hb hle).trans ?_⟩
  simp only [Pi.add_apply]
  rw [integral_add (hi.const_mul β) (integrable_const _), integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith [hβ.1]

theorem capital (hiid : IsIIDSample q Xs P) (hβ : β ∈ Icc (0 : ℝ) 1) :
    Capital (past hiid) P (B.ratio g β Xs) := by
  let : IsFiniteMeasure (priorMeasure B.φ B.W) :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  refine Capital.weight (integrated_likelihood hiid
    (ν := priorMeasure B.φ B.W) (r := fun w x => exp (β * (log (B.p w x) - g x)))
      ?_ (fun _ _ => (exp_pos _).le) ?_) (inv_nonneg.mpr B.mass_pos.le)
  · exact ((B.standing.measurable.log.sub (h.measurable.comp measurable_snd)).const_mul _).exp
  · have he : ∀ᵐ w ∂priorMeasure B.φ B.W, w ∈ B.W :=
      ae_iff.mpr (withDensity_absolutelyContinuous _ _
        (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))
    exact he.mono fun _ hw => h.powers hβ hw

/-- The benchmark factor at the optimum is also a test. It cannot
offset the singular penalty on a typical stream. -/
theorem reference_capital (hiid : IsIIDSample q Xs P) (hβ : β ∈ Icc (0 : ℝ) 1) :
    Capital (past hiid) P
      (Sequential.product (fun x => exp (β * (B.reference x - g x))) Xs) :=
  likelihood hiid ((B.measurable_reference.sub h.measurable).const_mul β).exp
    (fun _ => (exp_pos _).le) (h.powers hβ B.standing.mem).1 (h.powers hβ B.standing.mem).2

/-- Integrate the pointwise floor under the updated prior. -/
theorem limited (hiid : IsIIDSample q Xs P) (hβ : β ∈ Icc (0 : ℝ) 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : B.LossFloor g β L) :
    Limited (past hiid) P (B.ratio g β Xs) L where
  toCapital := h.capital hiid hβ
  bound := hL
  unit := B.ratio_zero _ _ _
  step n := by
    filter_upwards [B.ae_log_ratio hiid g β,
      (hiid.measurePreserving n).quasiMeasurePreserving.ae hl] with ω hs hw
    let μ := priorMeasure B.φ B.W
    let r (w : Fin B.d → ℝ) (x : X) := exp (β * (log (B.p w x) - g x))
    let f (k : ℕ) (w : Fin B.d → ℝ) := Sequential.product (r w) Xs k ω
    have hi (k) : Integrable (f k) μ := by
      by_contra hn
      have hp : 0 < B.mass⁻¹ * ∫ w, f k w ∂μ := (hs k).1
      rw [integral_undef hn, mul_zero] at hp
      exact lt_irrefl _ hp
    have he : ∀ᵐ w ∂μ, w ∈ B.W := ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))
    change exp (-L) * (B.mass⁻¹ * ∫ w, f n w ∂μ) ≤ B.mass⁻¹ * ∫ w, f (n+1) w ∂μ
    rw [mul_left_comm, ← integral_const_mul]
    refine mul_le_mul_of_nonneg_left (integral_mono_ae ((hi _).const_mul _) (hi _) ?_)
      (inv_nonneg.mpr B.mass_pos.le)
    filter_upwards [he] with w hW
    simp only [f, Sequential.product, Finset.prod_range_succ]
    rw [mul_comm (exp (-L))]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (hw w hW))
      (Finset.prod_nonneg fun _ _ => (exp_pos _).le)

end LikelihoodBound

variable (B)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
/-- Strip the reference product off the empirical ratio *on the same path*.
This also holds at time zero. -/
theorem factor_ratio (g : X → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    B.ratio g β Xs n ω = B.ratio B.reference β Xs n ω *
      Sequential.product (fun x => exp (β * (B.reference x - g x))) Xs n ω := by
  rw [B.ratio_evidence, B.ratio_evidence, Sequential.product, ← exp_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [mul_comm (exp _) (evidence ..), mul_comm (exp _) (evidence ..),
    mul_assoc, mul_assoc, ← exp_add]
  congr 3
  ring

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem ratio_congr (hiid : IsIIDSample q Xs P) (hg : B.reference =ᵐ[q] g) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ n, B.ratio g β Xs n ω = B.ratio B.reference β Xs n ω := by
  have he : ∀ᵐ ω ∂P, ∀ i, B.reference (Xs i ω) = g (Xs i ω) :=
    ae_all_iff.mpr fun i => (hiid.measurePreserving i).quasiMeasurePreserving.ae hg
  filter_upwards [he] with ω h n
  simp [B.factor_ratio g, Sequential.product, h]

omit [IsProbabilityMeasure P] in
/-- Almost sure relative complexity, at arbitrary positive fixed
temperature. This part uses resolution but no density normalization. -/
theorem ratio_rate (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => log (B.ratio B.reference β Xs n ω) / log n)
      atTop (𝓝 (-B.lam)) := by
  filter_upwards [B.ae_log_ratio hiid B.reference β, B.residual_sublog hiid hβ] with ω he hr
  have ht := (((tendsto_const_nhds (x := -B.lam)).add
    (Profile.logLog_div_log.const_mul ((B.m : ℝ) - 1))).sub hr).sub
      ((tendsto_const_nhds (x := log B.mass)).div_atTop Profile.log_top)
  simp only [mul_zero, add_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0] with n hn hlog
  rw [(he n).2, B.energy_eq, fit, empiricalNegativeLogLikelihood, penalty]
  simp only [reference]
  field_simp
  ring

/-- An upper bound on every power below the local RLCT. A reference
with a divergent mean log loss is allowed. -/
theorem LikelihoodBound.power_decay {B : Basin q} (h : B.LikelihoodBound g)
    (hiid : IsIIDSample q Xs P) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, a < B.lam →
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * B.ratio g β Xs n ω) atTop (𝓝 0) := by
  filter_upwards [B.ratio_rate hiid hβ.1, B.ae_log_ratio hiid B.reference β,
    (h.reference_capital hiid ⟨hβ.1.le, hβ.2⟩).converges] with ω ht hp hc a ha
  obtain ⟨C, _, hC⟩ := hc
  have hx := Profile.log_top.atTop_mul_neg (show a + -B.lam < 0 by linarith)
    (ht.const_add a)
  have hy := (tendsto_exp_atBot.comp hx).mul hC
  rw [zero_mul] at hy
  refine hy.congr' ?_
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0] with n hn hlog
  rw [B.factor_ratio g]
  simp only [comp_apply, mul_add, mul_div_cancel₀ _ hlog.ne', exp_add, exp_log (hp n).1,
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ)), mul_assoc]

theorem LikelihoodBound.vanishes {B : Basin q} (h : B.LikelihoodBound g)
    (hiid : IsIIDSample q Xs P) (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.ratio g β Xs n ω) atTop (𝓝 0) := by
  filter_upwards [h.power_decay hiid hβ] with ω hω
  simpa only [Real.rpow_zero, one_mul] using hω 0 B.positive_type.1

/-- A discrete library with a summable initial budget. The parameter
dimension, priors, shapes and fixed inverse temperatures may all vary.
Comparing ordinary marginal likelihoods uses a common temperature. -/
structure Catalogue (q : Measure X) (g : X → ℝ) (I : Type*) where
  model : I → Basin q
  a : I → ℝ
  β : I → ℝ
  calibrated : ∀ i, (model i).LikelihoodBound g
  temp : ∀ i, β i ∈ Ioc (0 : ℝ) 1
  positive : ∀ i, 0 < a i
  budget : Summable a

namespace Catalogue

variable (C : Catalogue q g I)

def entry (Xs : ℕ → Ω → X) (i : I) (n : ℕ) (ω : Ω) :=
  C.a i * (C.model i).ratio g (C.β i) Xs n ω

def total (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) := ∑' i, C.entry Xs i n ω

def share (Xs : ℕ → Ω → X) (i : I) (n : ℕ) (ω : Ω) :=
  C.entry Xs i n ω / C.total Xs n ω

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem initial (Xs : ℕ → Ω → X) (ω : Ω) : C.total Xs 0 ω = ∑' i, C.a i := by
  simp [total, entry, ratio_zero]

theorem portfolio (hiid : IsIIDSample q Xs P) :
    Portfolio (past hiid) P (C.entry Xs) where
  entry i := ((C.calibrated i).capital hiid ⟨(C.temp i).1.le, (C.temp i).2⟩).weight
    (C.positive i).le
  budget := by simpa [entry, ratio_zero] using C.budget

variable [Countable I]

/-- Exact budget for arbitrary stopping, even when no finite subcollection
attains the tested threshold. -/
theorem anytime (hiid : IsIIDSample q Xs P) {b : ℝ} (hb : 0 < b) :
    b * P.real {ω | ∃ n, b ≤ C.total Xs n ω} ≤ ∑' i, C.a i := by
  have ht : Capital (past hiid) P (C.total Xs) := (C.portfolio hiid).total
  simpa only [C.initial, integral_const, probReal_univ, smul_eq_mul, one_mul] using ht.anytime hb

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem positive_entries (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i n, 0 < C.entry Xs i n ω := by
  refine ae_all_iff.mpr fun i => ?_
  filter_upwards [(C.model i).ae_log_ratio hiid g (C.β i)] with ω h n
  exact mul_pos (C.positive i) (h n).1

/-- No rate uniformity across basins. All the singular alternatives
jointly lose against the benchmark, even with no least RLCT. -/
theorem vanishes (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => C.total Xs n ω) atTop (𝓝 0) := by
  refine (C.portfolio hiid).vanishes fun i => ?_
  filter_upwards [(C.calibrated i).vanishes hiid (C.temp i)] with ω ht
  simpa only [entry, mul_zero] using ht.const_mul (C.a i)

/-- Adding one benchmark atom with any positive mass gives posterior
selection of that atom in the full model. -/
theorem selection (hiid : IsIIDSample q Xs P) {p : ℝ} (hp : 0 < p) :
    ∀ᵐ ω ∂P, Tendsto (fun n => p / (p + C.total Xs n ω)) atTop (𝓝 1) := by
  filter_upwards [C.vanishes hiid] with ω ht
  simpa only [add_zero, div_self hp.ne'] using!
    (tendsto_const_nhds (x := p)).div (ht.const_add p) (by positivity)

/-- Models with the benchmark optimum approach this complexity from above.
An exact minimizer also suffices. -/
def Accessible (l : ℝ) : Prop :=
  ∀ a : ℝ, l < a → ∃ i, (C.model i).reference =ᵐ[q] g ∧ (C.model i).lam < a

theorem normalized [Nonempty I] (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n, 0 < C.total Xs n ω ∧ HasSum (fun i => C.share Xs i n ω) 1 := by
  filter_upwards [(C.portfolio hiid).summable, C.positive_entries hiid] with ω hs hp n
  have ht : 0 < C.total Xs n ω :=
    (hs n).tsum_pos (fun i => (hp i n).le) (Classical.arbitrary I) (hp _ _)
  refine ⟨ht, ?_⟩
  have he := (hs n).hasSum.div_const (C.total Xs n ω)
  rw [show (∑' i, C.entry Xs i n ω) = C.total Xs n ω from rfl, div_self ht.ne'] at he
  exact he

omit [IsProbabilityMeasure P] [Countable I] in
theorem entry_rate (hiid : IsIIDSample q Xs P) {i : I} (hg : (C.model i).reference =ᵐ[q] g) :
    ∀ᵐ ω ∂P, Tendsto (fun n => log (C.entry Xs i n ω) / log n) atTop
      (𝓝 (-(C.model i).lam)) := by
  filter_upwards [(C.model i).ratio_congr hiid hg (C.β i),
    (C.model i).ae_log_ratio hiid g (C.β i), (C.model i).ratio_rate hiid
      (C.temp i).1] with ω he hp ht
  have hx := ((tendsto_const_nhds (x := log (C.a i))).div_atTop Profile.log_top).add ht
  rw [zero_add] at hx
  refine hx.congr' ?_
  filter_upwards with n
  rw [entry, log_mul (C.positive i).ne' (hp n).1.ne', add_div, he n]

omit [IsProbabilityMeasure P] in
theorem entry_rates (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ i, (C.model i).reference =ᵐ[q] g →
      Tendsto (fun n => log (C.entry Xs i n ω) / log n) atTop (𝓝 (-(C.model i).lam)) := by
  refine ae_all_iff.mpr fun i => ?_
  by_cases hg : (C.model i).reference =ᵐ[q] g
  · exact (C.entry_rate hiid hg).mono fun _ he _ => he
  · exact .of_forall fun _ he => (hg he).elim

variable {l : ℝ}

/-- A lower comparison against each near-minimal model. No uniformity
of its Watanabe expansion in the model index is required. -/
theorem lower (hiid : IsIIDSample q Xs P) (h : C.Accessible l) :
    ∀ᵐ ω ∂P, ∀ a : ℝ, l < a →
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * C.total Xs n ω) atTop atTop := by
  have ht := C.entry_rates hiid
  filter_upwards [ht, (C.portfolio hiid).summable, C.positive_entries hiid] with ω he hs hp a ha
  obtain ⟨i, hg, hi⟩ := h a ha
  have hx := Profile.log_top.atTop_mul_pos (show 0 < a + -(C.model i).lam by linarith)
    ((he i hg).const_add a)
  refine tendsto_atTop_mono' atTop ?_ (tendsto_exp_atTop.comp hx)
  filter_upwards [eventually_gt_atTop 0, Profile.log_top.eventually_gt_atTop 0] with n hn hlog
  simp only [comp_apply, mul_add, mul_div_cancel₀ _ hlog.ne', exp_add, exp_log (hp i n),
    Real.rpow_def_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
  exact mul_le_mul_of_nonneg_left ((hs n).le_tsum i fun j _ => (hp j n).le) (exp_pos _).le

/-- A pathwise rate for every old model, including misspecified ones.
The posterior can leave every finite set when the infimum is unattained. -/
theorem escape (hiid : IsIIDSample q Xs P) (h : C.Accessible l) :
    ∀ᵐ ω ∂P, ∀ (s : Finset I) (a : ℝ), (∀ i ∈ s, a + l < (C.model i).lam) →
      Tendsto (fun n : ℕ => (n : ℝ) ^ a * ∑ i ∈ s, C.share Xs i n ω) atTop (𝓝 0) := by
  have he := ae_all_iff.mpr fun i => (C.calibrated i).power_decay hiid (C.temp i)
  filter_upwards [he, C.lower hiid h] with ω ht hm s a hs
  suffices ∀ i ∈ s, Tendsto (fun n : ℕ => (n : ℝ) ^ a * C.share Xs i n ω) atTop (𝓝 0) by
    simpa only [Finset.sum_const_zero, Finset.mul_sum] using tendsto_finsetSum s this
  intro i hi
  obtain ⟨u, hu, hv⟩ := exists_between (show l < (C.model i).lam - a by linarith [hs i hi])
  have hx := ((ht i (a+u) (by linarith)).const_mul (C.a i)).div_atTop (hm u hu)
  refine hx.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : 0 < (n : ℝ) := by positivity
  rw [share, entry, rpow_add hn']
  have hp := rpow_pos_of_pos hn' u
  rw [← mul_div_assoc, ← mul_div_mul_left _ (C.total Xs n ω) hp.ne']
  ring

/-- A vanishing total can have effective exponent zero. Here both the
code length and its normalization refer to the *same observed stream*. -/
theorem sublog (hiid : IsIIDSample q Xs P) (h : C.Accessible 0) :
    ∀ᵐ ω ∂P,
      Tendsto (fun n => -log (C.total Xs n ω)) atTop atTop ∧
      Tendsto (fun n => -log (C.total Xs n ω) / log n) atTop (𝓝 0) := by
  obtain ⟨i, _, _⟩ := h 1 one_pos
  let : Nonempty I := ⟨i⟩
  filter_upwards [C.normalized hiid, C.lower hiid h, C.vanishes hiid] with ω hp hl hv
  have hn : Tendsto (fun n => C.total Xs n ω) atTop (𝓝[>] 0) :=
    tendsto_inf.mpr ⟨hv, tendsto_principal.mpr (Eventually.of_forall fun n => (hp n).1)⟩
  refine ⟨tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hn),
    Metric.tendsto_nhds.mpr fun ε hε => ?_⟩
  filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0,
    hv.eventually (gt_mem_nhds one_pos), (hl ε hε).eventually_gt_atTop 1] with n hn hn' he ht
  have hw := log_pos ht
  rw [log_mul (rpow_pos_of_pos (Nat.cast_pos.mpr hn') _).ne' (hp n).1.ne',
    log_rpow (Nat.cast_pos.mpr hn')] at hw
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg
    (neg_nonneg.mpr (log_nonpos (hp n).1.le he.le)) hn.le), div_lt_iff₀ hn]
  linarith

/-- The decay exponent of each benchmark-fitting share is then exactly
its own RLCT. This does not assert a limiting law after multiplying by
the critical power. -/
theorem share_rate (hiid : IsIIDSample q Xs P) (h : C.Accessible 0) {i : I}
    (hg : (C.model i).reference =ᵐ[q] g) :
    ∀ᵐ ω ∂P, Tendsto (fun n => -log (C.share Xs i n ω) / log n) atTop
      (𝓝 (C.model i).lam) := by
  let : Nonempty I := ⟨i⟩
  filter_upwards [C.entry_rate hiid hg, C.sublog hiid h, C.normalized hiid,
    C.positive_entries hiid] with ω he ht hp hz
  have hh := he.neg.sub ht.2
  rw [neg_neg, sub_zero] at hh
  refine hh.congr' ?_
  filter_upwards with n
  rw [share, log_div (hz i n).ne' (hp n).1.ne']
  ring

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Countable I] in
private lemma log_add {u v : ℕ → ℝ} {a b : ℝ} (hu : ∀ n, 0 < u n) (hv : ∀ n, 0 < v n)
    (hu' : Tendsto (fun n => log (u n) / log n) atTop (𝓝 a))
    (hv' : Tendsto (fun n => log (v n) / log n) atTop (𝓝 b)) :
    Tendsto (fun n => log (u n + v n) / log n) atTop (𝓝 (max a b)) := by
  have ht := hu'.max hv'
  have hd := ((tendsto_const_nhds (x := log 2)).div_atTop Profile.log_top).add ht
  rw [zero_add] at hd
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht hd (fun n => ?_) (fun n => ?_)
  · exact max_le
      (div_le_div_of_nonneg_right (log_le_log (hu n) (le_add_of_nonneg_right (hv n).le))
        (log_natCast_nonneg n))
      (div_le_div_of_nonneg_right (log_le_log (hv n) (le_add_of_nonneg_left (hu n).le))
        (log_natCast_nonneg n))
  · rw [max_div_div_right (log_natCast_nonneg _), ← add_div]
    refine div_le_div_of_nonneg_right ?_ (log_natCast_nonneg _)
    have hm : 0 < max (u n) (v n) := (hu n).trans_le (le_max_left _ _)
    have he : log (max (u n) (v n)) = max (log (u n)) (log (v n)) := by
      rcases le_total (u n) (v n) with h | h
      · rw [max_eq_right h, max_eq_right (log_le_log (hu n) h)]
      · rw [max_eq_left h, max_eq_left (log_le_log (hv n) h)]
    rw [← he, ← log_mul (by norm_num) hm.ne', two_mul]
    exact log_le_log (add_pos (hu n) (hv n)) (add_le_add (le_max_left _ _) (le_max_right _ _))

omit [IsProbabilityMeasure P] in
/-- Every fixed nonempty finite truncation fitting the benchmark has
the minimum local coefficient on that truncation, simultaneously. -/
theorem finite_rate (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (s : Finset I) (hs : s.Nonempty), (∀ i ∈ s, (C.model i).reference =ᵐ[q] g) →
      Tendsto (fun n => log (∑ i ∈ s, C.entry Xs i n ω) / log n)
        atTop (𝓝 (-(s.inf' hs fun i => (C.model i).lam))) := by
  have ht := C.entry_rates hiid
  filter_upwards [ht, C.positive_entries hiid] with ω he hp s hs
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i =>
    intro h
    simpa only [Finset.sum_singleton, Finset.inf'_singleton] using he i (h i (by simp))
  | cons i s hi hs ih =>
    intro h
    have hv := ih (fun j hj => h j (Finset.mem_cons.mpr (.inr hj)))
    have hu := he i (h i (by simp))
    simp only [Finset.sum_cons, Finset.inf'_cons hs, neg_inf]
    exact log_add (fun n => hp i n)
      (fun n => Finset.sum_pos (fun j _ => hp j n) hs) hu hv

/-- A uniform pointwise guarantee is inherited by the predictions of
the whole catalogue, even after observing an arbitrary prefix. -/
theorem limited (hiid : IsIIDSample q Xs P) (ha : ∑' i, C.a i = 1)
    {L : ℝ} (hL : 0 ≤ L) (hl : ∀ i, (C.model i).LossFloor g (C.β i) L) :
    Limited (past hiid) P (C.total Xs) L := by
  refine (C.portfolio hiid).limited hL (fun ω => (C.initial Xs ω).trans ha) ?_
  intro i n
  filter_upwards [((C.calibrated i).limited hiid
    ⟨(C.temp i).1.le, (C.temp i).2⟩ hL (hl i)).step n] with ω hω
  rw [entry, entry, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hω (C.positive i).le

/-- A countable catalogue with accessible coefficient zero can incur
an infinite total conditional loss on a scale below every fixed basin. -/
theorem predictive_sublog (hiid : IsIIDSample q Xs P) (h : C.Accessible 0)
    (ha : ∑' i, C.a i = 1) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ i, (C.model i).LossFloor g (C.β i) L) :
    ∀ᵐ ω ∂P, Tendsto (fun n => risk (past hiid) P (C.total Xs) n ω) atTop atTop ∧
      Tendsto (fun n => risk (past hiid) P (C.total Xs) n ω / log n) atTop (𝓝 0) := by
  filter_upwards [(C.limited hiid ha hL hl).tracks, C.sublog hiid h] with ω ht hs
  exact ⟨ht.diverges.mp hs.1, ht.transfer Profile.log_top hs.2⟩

end Catalogue

namespace LikelihoodBound

variable {B : Basin q} (h : B.LikelihoodBound g)
include h

/-- Sequential log-score risk has the RLCT as its leading coefficient
under a uniform loss bound. At β=1 with a true reference this is the
conditional loss of the usual Bayesian forecaster. -/
theorem risk_rate (hiid : IsIIDSample q Xs P) (hg : B.reference =ᵐ[q] g)
    (hβ : β ∈ Ioc (0 : ℝ) 1) {L : ℝ} (hL : 0 ≤ L) (hl : B.LossFloor g β L) :
    ∀ᵐ ω ∂P, Tendsto (fun n => risk (past hiid) P (B.ratio g β Xs) n ω / log n)
      atTop (𝓝 B.lam) := by
  filter_upwards [(h.limited hiid ⟨hβ.1.le, hβ.2⟩ hL hl).tracks, B.ratio_rate hiid hβ.1,
    B.ratio_congr hiid hg β] with ω ht hr he
  apply ht.transfer Profile.log_top
  simpa only [he, neg_div, neg_neg] using hr.neg

/-- Upper bound for cumulative squared Hellinger distances. No lower
bound on individual density ratios or moments of the log truth. -/
theorem hellinger_rate (hiid : IsIIDSample q Xs P) (hg : B.reference =ᵐ[q] g)
    (hβ : β ∈ Ioc (0 : ℝ) 1) :
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      Hellinger.distance (past hiid) P (B.ratio g β Xs) n ω ≤ (B.lam + ε) * log n := by
  filter_upwards [Hellinger.path (h.capital hiid ⟨hβ.1.le, hβ.2⟩), B.ratio_rate hiid hβ.1,
    B.ratio_congr hiid hg β, B.ae_log_ratio hiid g β] with ω hp hr he hx ε hε
  obtain ⟨c, hc⟩ := hp
  have ht := hr.neg.add ((tendsto_const_nhds (x := c)).div_atTop Profile.log_top)
  simp only [neg_neg, add_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds (lt_add_of_pos_right B.lam hε)),
    Profile.log_top.eventually_gt_atTop 0] with n hn hz
  apply (hc n (hx n).1).trans
  rw [he n, ← div_le_iff₀ hz, add_div, neg_div]
  exact hn.le

end LikelihoodBound

end Rati.SLT.Phase.Basin
