/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Pilot
import RatiSLT.Analytic.Rays

/-!
# Exact degeneracies at fixed positive temperature

When do two local singularities have the same residual fluctuation?
At any one positive temperature, this holds just when the full
radial laws agree along finite combinations of the one-observation
directions on a single conull set. Thus the test is independent
of the query temperature. Its first two orders are the influence
and pair kernel tests for the WBIC window.

Signed contrasts of arbitrary length, including different temperatures
across basins, have an analogous all-cumulant criterion. The same test
also classifies the pilot estimator based on the thermal mean.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Set Function Real SingularLearningTheory

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {D : I → Basin q} [Fintype I]

namespace ChartLaw
variable (A : ∀ i, (D i).Atlas) {b : I → ℝ}

def potential (A : ∀ i, (D i).Atlas) (b c : I → ℝ) (z : ChartSpace A) :=
  ∑ i, c i * (A i).terminal (b i) (z i)

def series (b c : I → ℝ) (z : ChartSpace A) (t : ℝ) :=
  ∑ i, c i * (A i).cumulant (√(b i) • z i) t

def coefficient (b c : I → ℝ) (z : ChartSpace A) (k : ℕ) :=
  ∑ i, c i * iteratedDeriv k ((A i).cumulant (√(b i) • z i)) 0

/-- A property of the analytic models and a conull observation set.
All weights, orders and finite linear combinations use the same set. -/
def Cancels (b c : I → ℝ) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
    ∀ (w : Fin n → ℝ) (k : ℕ), coefficient A b c (∑ j, w j • innovations A (x j)) k = 0

/-- Equivalent pairwise condition using only moments of real variables. -/
def EqualMoments (i j : I) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ k, x k ∈ V) → ∀ w : Fin n → ℝ,
    let z := ∑ k, w k • innovations A (x k)
    (A i).radialMoment (z i) = (A j).radialMoment (z j)

omit [IsProbabilityMeasure q] in
theorem continuous_potential (hp : ∀ i, 0 < b i) (c : I → ℝ) : Continuous (potential A b c) :=
  continuous_finsetSum _ fun i _ => continuous_const.mul
    (((A i).terminal_continuous (hp i)).comp (continuous_apply i))

theorem analytic_potential (hp : ∀ i, 0 < b i) (c : I → ℝ) (z : ChartSpace A) (t : ℝ) :
    AnalyticAt ℝ (fun s : ℝ => potential A b c (s • z)) t := by
  simp only [potential, Pi.smul_apply]
  exact Finset.analyticAt_fun_sum _ fun i _ =>
    analyticAt_const.mul ((A i).analytic_ray (hp i) _ _)

theorem potential_derivative (hp : ∀ i, 0 < b i) (c : I → ℝ) (z : ChartSpace A) (t : ℝ) :
    t * deriv (fun s : ℝ => potential A b c (s • z)) t =
      2 * (meanLoss A b (c*b) (t • z) - meanLoss A b (c*b) 0) := by
  let g (i : I) (s : ℝ) := (A i).terminal (b i) (s • z i)
  have hd (i : I) : DifferentiableAt ℝ (g i) t :=
    ((A i).analytic_ray (hp i) (z i) t).differentiableAt
  change t * deriv (fun s => ∑ i, c i * g i s) t = _
  rw [deriv_fun_sum (A := fun i s => c i * g i s)
    (fun i _ => (hd i).const_mul _), meanLoss, meanLoss, ← Finset.sum_sub_distrib,
    Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [deriv_const_mul _ (hd i), mul_left_comm]
  unfold g
  rw [(A i).ray_derivative (hp i)]
  simp only [Pi.smul_apply, Pi.zero_apply, Pi.mul_apply]
  ring

theorem analytic_series (b c : I → ℝ) (z : ChartSpace A) :
    AnalyticOnNhd ℝ (series A b c z) univ := fun t _ =>
  Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul ((A i).analytic_cumulant _ t)

theorem series_coefficient (b c : I → ℝ) (z : ChartSpace A) (k : ℕ) :
    iteratedDeriv k (series A b c z) 0 = coefficient A b c z k := by
  let g (i : I) := (A i).cumulant (√(b i) • z i)
  have hg (i : I) : AnalyticAt ℝ (g i) 0 := (A i).analytic_cumulant _ _
  change iteratedDeriv k (fun s => ∑ i, c i * g i s) 0 = _
  rw [iteratedDeriv_fun_sum (f := fun i s => c i * g i s)
    (fun i _ => (analyticAt_const.mul (hg i)).contDiffAt)]
  exact Finset.sum_congr rfl fun i _ => iteratedDeriv_const_mul _ (hg i).contDiffAt

theorem series_zero_iff (b c : I → ℝ) (z : ChartSpace A) :
    series A b c z = 0 ↔ ∀ k, coefficient A b c z k = 0 := by
  have he : ∀ k, iteratedDeriv k (0 : ℝ → ℝ) 0 = 0 := fun k => by simp
  simp only [← series_coefficient]
  refine ⟨fun h => h.symm ▸ he, fun h => ?_⟩
  have hf := analytic_series A b c z
  have hg : AnalyticOnNhd ℝ (0 : ℝ → ℝ) univ := fun _ _ => analyticAt_const
  have hs := (hf 0 trivial).hasFPowerSeriesAt
  have ht := (hg 0 trivial).hasFPowerSeriesAt
  simp only [h] at hs
  simp only [he] at ht
  have hu : series A b c z =ᶠ[𝓝 0] 0 := by
    filter_upwards [hs.eventually_hasSum_sub, ht.eventually_hasSum_sub] with x hx hx'
    exact hx.unique hx'
  exact funext fun _ => hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ trivial hu
    trivial

theorem series_eq (hp : ∀ i, 0 < b i) (c : I → ℝ) (z : ChartSpace A) (t : ℝ) :
    series A b c z t = potential A b c 0 - potential A b c (t • z) := by
  rw [potential, potential, series, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Pi.zero_apply, Pi.smul_apply, (A i).terminal_zero (hp i),
    (A i).terminal_formula (hp i), Atlas.cumulant_smul, Atlas.cumulant_smul, mul_comm t]
  ring

theorem second_coefficient (hp : ∀ i, 0 < b i) (c : I → ℝ) (z : ChartSpace A) :
    coefficient A b c z 2 = 2 * weighted A (c*b) z z := by
  rw [coefficient, weighted_score, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Atlas.quadratic_cumulant, ← Atlas.covarianceForm_self, map_smul,
    _root_.smul_apply, smul_eq_mul, Pi.mul_apply]
  linear_combination c i * 2 * (A i).covarianceForm (z i) (z i) * sq_sqrt (hp i).le

variable {A} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
include h

theorem constant_on_support {f : ChartSpace A → ℝ} (hc : Continuous f) :
    (∀ᵐ z ∂μ, f z = f 0) ↔ ∀ z ∈ μ.support, ∀ t : ℝ, f (t • z) = f 0 := by
  constructor
  · intro he z hz t
    exact Measure.support_subset_of_isClosed (μ := μ) (t := {w | f w = f 0})
      (isClosed_eq hc continuous_const) he (h.matching.smul hz t)
  intro he
  filter_upwards [Measure.support_mem_ae] with z hz
  simpa only [one_smul] using he z hz 1

/-- A deterministic thermal contrast is equivalent to a deterministic
free energy contrast, with one temperature factor per coefficient. -/
theorem energy_mean_iff (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    (∀ᵐ z ∂μ, potential A b c z = potential A b c 0) ↔
      ∀ᵐ z ∂μ, meanLoss A b (c*b) z = meanLoss A b (c*b) 0 := by
  rw [h.constant_on_support (continuous_potential A hp c)]
  constructor
  · intro he
    filter_upwards [Measure.support_mem_ae] with z hz
    have hd := potential_derivative A hp c z 1
    rw [funext (he z hz), deriv_const, one_smul] at hd
    linarith
  rw [h.constant_on_support (continuous_meanLoss A hp (c*b))]
  intro he z hz t
  let F (s : ℝ) := potential A b c (s • z)
  have hf (s) : AnalyticAt ℝ F s := analytic_potential A hp c z s
  have hd (s : ℝ) (hs : s ≠ 0) : deriv F s = 0 := by
    have H := potential_derivative A hp c z s
    rw [he z hz s, sub_self, mul_zero] at H
    exact (mul_eq_zero.mp H).resolve_left hs
  have h0 : deriv F 0 = 0 := by
    refine tendsto_nhds_unique ((hf 0).deriv.continuousAt.tendsto.mono_left
      (nhdsWithin_le_nhds (s := {0}ᶜ))) (tendsto_const_nhds.congr' ?_)
    filter_upwards [self_mem_nhdsWithin] with s hs using (hd s hs).symm
  have hh := is_const_of_deriv_eq_zero (fun s => (hf s).differentiableAt)
    (fun s => (eq_or_ne s 0).elim (fun e => e.symm ▸ h0) (hd s)) t 0
  simpa [F] using hh

include hiid

theorem test_on_rays {f : ChartSpace A → ℝ} (hc : Continuous f) :
    (∀ᵐ z ∂μ, f z = f 0) ↔ ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
      ∀ (w : Fin n → ℝ) (t : ℝ), f (t • ∑ j, w j • innovations A (x j)) = f 0 := by
  let S := {z : ChartSpace A | ∀ t : ℝ, f (t • z) = f 0}
  have hs : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_eq
      (hc.comp (show Continuous (fun z : ChartSpace A => t • z) by fun_prop))
      continuous_const
  refine Iff.trans ?_ (h.closed_iff hiid hs)
  rw [h.constant_on_support hc]
  refine ⟨fun he => ?_, fun he z hz => Measure.support_subset_of_isClosed hs he hz⟩
  filter_upwards [Measure.support_mem_ae] with z hz using he z hz

theorem potential_iff (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    (∀ᵐ z ∂μ, potential A b c z = potential A b c 0) ↔ Cancels A b c := by
  rw [h.test_on_rays hiid (continuous_potential A hp c)]
  have he (z : ChartSpace A) :
      (∀ t : ℝ, potential A b c (t • z) = potential A b c 0) ↔
        ∀ k, coefficient A b c z k = 0 := by
    rw [← series_zero_iff, funext_iff]
    simp only [series_eq A hp, Pi.zero_apply, sub_eq_zero]
    exact forall_congr' fun _ => eq_comm
  simp only [he, Cancels]

theorem thermal_iff (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    (∀ᵐ z ∂μ, meanLoss A b c z = meanLoss A b c 0) ↔ Cancels A b (c/b) := by
  rw [← h.potential_iff hiid hp, h.energy_mean_iff hp]
  rw [show c / b * b = c from funext fun i => div_mul_cancel₀ _ (hp i).ne']

theorem necessary_pair (hp : ∀ i, 0 < b i) {c : I → ℝ} (hc : Cancels A b c) :
    vanishes A (c*b) := by
  have hu := (h.constant_on_support (continuous_potential A hp c)).mp
    ((h.potential_iff hiid hp c).mpr hc)
  refine (h.vanishes_iff hiid _).mp ?_
  filter_upwards [Measure.support_mem_ae] with z hz
  have he : series A b c z = 0 := funext fun t => by
    rw [series_eq A hp, hu z hz t, sub_self, Pi.zero_apply]
  have ht := (series_zero_iff A b c z).mp he 2
  rw [second_coefficient A hp] at ht
  linarith

/-- The pairwise comparison is independent of the common temperature.
The tests include all moments of the Gamma-scaled angular signal. -/
theorem gap_iff {β : ℝ} (hp : 0 < β) (i j : I) :
    (∀ᵐ z ∂μ, (A i).terminal β (z i) - (A j).terminal β (z j) =
      (A i).terminal β 0 - (A j).terminal β 0) ↔ EqualMoments A i j := by
  let f (z : ChartSpace A) := (A i).terminal β (z i) - (A j).terminal β (z j)
  have hc : Continuous f := (((A i).terminal_continuous hp).comp (continuous_apply i)).sub
    (((A j).terminal_continuous hp).comp (continuous_apply j))
  rw [show (∀ᵐ z ∂μ, (A i).terminal β (z i) - (A j).terminal β (z j) =
      (A i).terminal β 0 - (A j).terminal β 0) ↔ (∀ᵐ z ∂μ, f z = f 0) from Iff.rfl,
    h.test_on_rays hiid hc]
  have he (z : ChartSpace A) : (∀ t : ℝ, f (t • z) = f 0) ↔
      (A i).radialMoment (z i) = (A j).radialMoment (z j) :=
    ((A i).ray_law_iff (A j) hp _ _).trans ((A i).moment_law_iff (A j) _ _).symm
  simp only [he, EqualMoments]

omit h hiid in
theorem pair_cancel [DecidableEq I] {β : ℝ} (hp : 0 < β) (i j : I) :
    Cancels A (fun _ => β) (Pi.single i 1 - Pi.single j 1) ↔ EqualMoments A i j := by
  unfold Cancels EqualMoments
  have he (z : ChartSpace A) : (∀ k, coefficient A (fun _ => β)
      (Pi.single i 1 - Pi.single j 1) z k = 0) ↔
      (A i).radialMoment (z i) = (A j).radialMoment (z j) := by
    rw [← series_zero_iff, funext_iff, (A i).moment_law_iff,
      ← (A i).ray_law_iff (A j) hp]
    simp only [series_eq A (b := fun _ => β) (fun _ => hp), Pi.zero_apply,
      sub_eq_zero, potential, Pi.sub_apply, Pi.single_apply, sub_mul, ite_mul,
      Finset.sum_sub_distrib, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true, Pi.smul_apply]
    exact forall_congr' fun _ => eq_comm
  simp only [he]

/-- A single nonzero pair trace guarantees nondegeneracy at every
fixed positive temperature. There is no first-order condition. -/
theorem absolute_iff {β : ℝ} (hp : 0 < β) (i : I) :
    (∀ᵐ z ∂μ, (A i).terminal β (z i) = (A i).terminal β 0) ↔ (A i).pair.trace = 0 := by
  classical
  have hv := h.vanishes_iff hiid (Pi.single i 1)
  rw [unit_vanishes, (A i).pair_zero_iff] at hv
  simp only [weighted_score, Pi.single_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hv
  rw [← hv]
  have hc : Continuous (fun z : ChartSpace A => (A i).terminal β (z i)) :=
    ((A i).terminal_continuous hp).comp (continuous_apply i)
  constructor
  · intro he
    have hu := (h.constant_on_support hc).mp he
    filter_upwards [Measure.support_mem_ae] with z hz using
      ((A i).flat_ray_iff hp _).mp (hu z hz)
  intro he
  filter_upwards [he] with z hz
  simpa only [one_smul] using ((A i).flat_ray_iff hp _).mpr hz 1

theorem absolute_mean_iff {β : ℝ} (hp : 0 < β) (i : I) :
    (∀ᵐ z ∂μ, (A i).terminalMoment 1 β (z i) = (A i).terminalMoment 1 β 0) ↔
      (A i).pair.trace = 0 := by
  classical
  have he := h.energy_mean_iff (b := fun _ => β) (fun _ => hp) (Pi.single i 1)
  simp only [potential, meanLoss, Pi.mul_apply, Pi.single_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply,
    mul_right_inj' hp.ne'] at he
  exact he.symm.trans (h.absolute_iff hiid hp i)

theorem gap_mean_iff {β : ℝ} (hp : 0 < β) (i j : I) :
    (∀ᵐ z ∂μ, (A i).terminalMoment 1 β (z i) - (A j).terminalMoment 1 β (z j) =
      (A i).terminalMoment 1 β 0 - (A j).terminalMoment 1 β 0) ↔ EqualMoments A i j := by
  classical
  have he := h.energy_mean_iff (b := fun _ => β) (fun _ => hp)
    (Pi.single i 1 - Pi.single j 1)
  simp only [potential, meanLoss, Pi.mul_apply, Pi.sub_apply, Pi.single_apply, sub_mul,
    ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Pi.zero_apply, ← mul_sub, mul_right_inj' hp.ne'] at he
  exact he.symm.trans (h.gap_iff hiid hp i j)

/-- Agreement of every order entails both leading WBIC cancellation
conditions. Equality of the learning coefficients is not needed. -/
theorem equal_leading {i j : I} (he : EqualMoments A i j) :
    (A i).influence =ᵐ[q] (A j).influence ∧
      uncurry (A i).pair.val =ᵐ[q.prod q] uncurry (A j).pair.val := by
  classical
  have hh := (h.gap_iff hiid one_pos i j).mpr he
  constructor
  · have hc : Continuous (fun z : ChartSpace A =>
        (A i).terminal 1 (z i) - (A j).terminal 1 (z j)) :=
      (((A i).terminal_continuous one_pos).comp (continuous_apply i)).sub
        (((A j).terminal_continuous one_pos).comp (continuous_apply j))
    filter_upwards [h.matching.feature] with x hx
    have hz := (h.constant_on_support hc).mp hh (innovations A x) hx
    simp only [Pi.smul_apply, Pi.zero_apply, innovations] at hz
    have ht := ((A i).ray_law_iff (A j) one_pos ((A i).innovation x) ((A j).innovation x)).mp hz
    have hu := ((A i).cumulant_law_iff (A j) _ _).mpr ht
    have hd := (A i).linear_cumulant ((A i).innovation x)
    rw [hu, (A j).linear_cumulant] at hd
    exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) hd).symm
  have hv := h.necessary_pair hiid (b := fun _ => 1) (fun _ => one_pos)
    ((pair_cancel (A := A) one_pos i j).mpr he)
  rw [show (fun _ : I => (1:ℝ)) = 1 from rfl, mul_one, pair_vanishes] at hv
  exact hv

omit hiid in
theorem deterministic_iff {f : ChartSpace A → ℝ} (hc : Continuous f) (a : ℝ) :
    (∀ᵐ z ∂μ, f z = a) ↔ (∀ᵐ z ∂μ, f z = f 0) ∧ a = f 0 := by
  constructor
  · intro he
    have hz : (0 : ChartSpace A) ∈ μ.support :=
      (h.matching.support_iff _).mpr fun L _ => map_zero L
    have ha : f 0 = a := Measure.support_subset_of_isClosed (t := {z | f z = a})
      (isClosed_eq hc continuous_const) he hz
    exact ⟨ha.symm ▸ he, ha.symm⟩
  exact fun he => he.2.symm ▸ he.1

variable {v : I → ℕ × Ω → ℝ} (hp : ∀ i, 0 < b i)
  (ha : ∀ i n, AEMeasurable (fun ω => v i (n, ω)) P)
  (hv : ∀ i, Tendsto (v i) (inProbability P) (𝓝 (b i)))
include hp ha hv

theorem potential_law (c : I → ℝ) :
    TendstoInDistribution (fun n ω =>
      ∑ i, c i * (D i).residual (v i (n, ω)) Xs (n, ω))
      atTop (potential A b c) (fun _ => P) μ := by
  have ht := (h.joint hiid hp ha hv).continuous_comp
    (show Continuous (fun p : ChartSpace A × (I → ℝ) => ∑ i, c i * p.2 i) by fun_prop)
  exact ht

theorem mean_law (c : I → ℝ) :
    TendstoInDistribution (fun n ω =>
      ∑ i, c i * (D i).training Xs (n, ω) (v i (n, ω)))
      atTop (meanLoss A b c) (fun _ => P) μ := by
  have ht := (h.thermal_joint hiid hp hv ha).continuous_comp
    (show Continuous (fun p : ChartSpace A × (I → ℝ) => ∑ i, c i * p.2 i) by fun_prop)
  exact ht

theorem residual_contrast_iff (c : I → ℝ) (a : ℝ) :
    Tendsto (fun x => ∑ i, c i * (D i).residual (v i x) Xs x) (inProbability P) (𝓝 a) ↔
      Cancels A b c ∧ a = ∑ i, c i * ((D i).lam * log (b i) - log (D i).amplitude) := by
  rw [Blocks.deterministic (h.potential_law hiid hp ha hv c),
    h.deterministic_iff (continuous_potential A hp c) a, h.potential_iff hiid hp c]
  simp only [potential, Pi.zero_apply, fun i => (A i).terminal_zero (hp i)]

theorem training_contrast_iff (c : I → ℝ) (a : ℝ) :
    Tendsto (fun x => ∑ i, c i * (D i).training Xs x (v i x)) (inProbability P) (𝓝 a) ↔
      Cancels A b (c/b) ∧ a = ∑ i, c i * ((D i).lam / b i) := by
  rw [Blocks.deterministic (h.mean_law hiid hp ha hv c),
    h.deterministic_iff (continuous_meanLoss A hp c) a, h.thermal_iff hiid hp c]
  simp only [meanLoss, Pi.zero_apply, fun i => (A i).thermal_zero (hp i)]

end ChartLaw

namespace Atlas
variable {B : Basin q} (A : B.Atlas) {m : ℕ → ℕ} {β : ℝ} {R : BlockQuery X}

theorem pilotReading_iff (hiid : IsIIDSample q Xs P) (hm : Tendsto m atTop atTop)
    (hp : 0 < β) :
    Tendsto (fun x : ℕ × Ω => B.pilotReading Xs m β x.1 x.2 - x.1 * B.fit Xs x)
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ A.pair.trace = 0 := by
  let D : Unit → Basin q := fun _ => B
  let T : ∀ i, (D i).Atlas := fun _ => A
  obtain ⟨_, _, h⟩ := chart_law T hiid
  have he := h.pilot_iff hiid hm (b := fun _ => β) (fun _ => hp) (fun _ => 1)
  simp only [ChartLaw.pilotError, ChartLaw.meanLoss, Fintype.sum_unique, one_mul,
    Pi.zero_apply, PUnit.default_eq_unit] at he
  rw [h.absolute_mean_iff hiid hp ()] at he
  exact he

theorem fiveReading_iff (hiid : IsIIDSample q Xs P) (hm : Tendsto m atTop atTop)
    (hp : 0 < β) (ht : R.Valid q) :
    Tendsto (fun x : ℕ × Ω => B.fiveReading R Xs m β x.1 x.2 - A.quadraticScore Xs x)
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ A.pair.trace = 0 := by
  rw [← A.pilotReading_iff hiid hm hp]
  have he := A.five_expansion hiid m β ht
  constructor
  · intro hu
    simpa only [sub_sub_cancel, sub_zero] using hu.sub he
  intro hu
  simpa only [sub_add_cancel, zero_add] using he.add hu

end Atlas
end Rati.SLT.Phase.Basin
