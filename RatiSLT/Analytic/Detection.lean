/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Readout
import RatiSLT.Analytic.Refinement

/-!
# Detecting empirical selection among population ties

For any finite family, report one noisy symbol per posterior draw,
reusing a hidden training sample throughout the panel. Which terms of
the empirical free energy are visible? Sum each influence against the
centered rows of the sensor. A nonzero linear contrast needs panel
size times β to diverge. If all linear contrasts cancel, a nonzero
quadratic contrast needs panel size times β² to diverge.

The result compares the empirical panel with the panel at its fixed
baseline. It applies to actual fixed priors at an exact population tie
or to fitted-energy calibration on a heterogeneous family. The latter
uses the training sample. Either power may be chosen from that sample.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open Rati.Learning Panel SingularLearningTheory Perturbation

variable {X Ω I Y : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [Fintype I]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {B : Basin q}

/-- The multiplicative change in the excess partition function. -/
def factor (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.relative (b x) Xs x / B.population (x.1 * b x)

theorem Atlas.factor_expansion (A : B.Atlas) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    PartitionExpansion P b (A.score Xs) (fun x => A.radialSquare (A.field Xs x))
      (B.factor Xs b) := by
  refine ⟨hb.pos, hb.zero, A.score_tight hiid, A.radialSquare_tight hiid, ?_⟩
  refine (A.partition hiid hb).expansion.congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1] with x hx
  rw [raw_one, moment_zero, div_div_div_cancel_right₀ (laplaceScale_pos hx).ne']
  rfl

omit [MeasurableSpace Ω] in
theorem Valid.factor_eq {x : ℕ × Ω} (h : B.Valid Xs x) (b : ℕ × Ω → ℝ) :
    B.factor Xs b x = exp (B.fitted Xs x (x.1 * b x) - B.energy (b x) Xs x) := by
  rw [factor, fitted_eq, h.energy_identity, show
    x.1 * b x * B.fit Xs x - log (B.population (x.1 * b x)) -
      (b x * (x.1 * B.fit Xs x) - log (B.relative (b x) Xs x)) =
      log (B.relative (b x) Xs x) - log (B.population (x.1 * b x)) by ring,
    exp_sub, exp_log (h.positive _), exp_log (B.population_pos _)]

/-- At the fitted energies the posterior would have the prescribed
baseline costs a, up to an irrelevant change of origin. -/
structure Balanced (D : I → Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] (b : ℕ × Ω → ℝ) (a : I → ℝ) where
  cost : ℕ × Ω → I → ℝ
  measurable : ∀ n i, AEMeasurable (fun ω => cost (n, ω) i) P
  balance : ∀ᶠ x in inProbability P, ∃ r : ℝ, ∀ i, cost x i = a i + r +
    ((D i).energy (b x) Xs x - (D i).fitted Xs x (x.1 * b x))

namespace Balanced

variable {D : I → Basin q} {a : I → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] [Fintype I] in
private theorem energy_measurable (D : I → Basin q) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (i : I) (n : ℕ) :
    AEMeasurable (fun ω => (D i).energy (b (n, ω)) Xs (n, ω)) P :=
  adaptive_energy_measurable (D i).standing.measurable
    ((D i).prior.continuousOn.integrableOn_compact (D i).standing.compact) hiid (hm n) n

/-- Ordinary empirical posterior with prior weights exp(-aᵢ). -/
def tied [Nonempty I] (a : I → ℝ) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (he : ∀ i j, (D i).PopulationTie (D j)) : Balanced D Xs P b a where
  cost x i := a i + (D i).energy (b x) Xs x
  measurable n i := (energy_measurable D hiid hm i n).const_add _
  balance := by
    let j : I := Classical.arbitrary I
    have hh : ∀ᵐ ω ∂P, ∀ i k, (D i).reference (Xs k ω) = (D j).reference (Xs k ω) :=
      ae_all_iff.mpr fun i => ae_all_iff.mpr fun k =>
        (hiid.measurePreserving k).quasiMeasurePreserving.ae (he i j).common
    refine eventually_of_ae (.of_forall fun n => ?_)
    filter_upwards [hh] with ω hw
    refine ⟨(D j).fitted Xs (n, ω) (n * b (n, ω)), fun i => ?_⟩
    have hf : (D i).fit Xs (n, ω) = (D j).fit Xs (n, ω) :=
      congrArg (fun t : ℝ => -t / n) (Finset.sum_congr (s₁ := Finset.range n) rfl
        fun k _ => hw i k)
    rw [fitted_eq, fitted_eq, hf, (he i j).population]
    ring

/-- Subtracting the fitted curve removes the empirical reference
and the exact population complexity of each component. -/
def calibrated (D : I → Basin q) (a : I → ℝ) (hiid : IsIIDSample q Xs P)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) : Balanced D Xs P b a where
  cost x i := a i + ((D i).energy (b x) Xs x - (D i).fitted Xs x (x.1 * b x))
  measurable n i := by
    have ht := (hm n).const_mul (n : ℝ)
    have hc : Continuous (D i).profileEnergy := continuous_iff_continuousAt.mpr fun t =>
      ((curve_regular (B := D i) (D i).standing.conditionI.continuousOn_K (D i).loss).1 t
        trivial).continuousAt
    have hf := ((D i).measurable_fit hiid n).aemeasurable (μ := P)
    exact ((energy_measurable D hiid hm i n).sub ((hc.measurable.comp_aemeasurable ht).add
      (ht.mul (hf.sub_const _)))).const_add _
  balance := .of_forall fun x => ⟨0, fun i => by rw [add_zero]⟩

variable [Nonempty I] [Fintype Y] (E : Balanced D Xs P b a) (K : Channel I Y ℝ)

/-- A random posterior viewed through a fixed noisy channel. -/
def report (n : ℕ) : Source P Y where
  row ω := (posterior (E.cost (n, ω))).bind K
  measurable y := by
    simp only [ProbDist.bind_apply]
    exact Finset.aemeasurable_fun_sum _ fun i _ =>
      (integrable_posterior P _ (E.measurable n) i).aemeasurable.mul_const _

def baseline (a : I → ℝ) (K : Channel I Y ℝ) := (posterior a).bind K

def contrast (a : I → ℝ) (K : Channel I Y ℝ) (y : Y) (i : I) :=
  posterior a i * (K i y - baseline a K y)

theorem zero_iff (y : Y) : baseline a K y = 0 ↔ ∀ i, K i y = 0 := by
  rw [baseline, ProbDist.bind_apply,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_nonneg (posterior_pos _ _).le
      ((K i).nonneg y))]
  simp [(posterior_pos a _).ne']

omit [IsProbabilityMeasure q] in
theorem support (y : Y) (hy : baseline a K y = 0) (x : ℕ × Ω) :
    (E.report K x.1).row x.2 y = 0 :=
  (zero_iff K y).mpr ((zero_iff K y).mp hy)

theorem contrast_sum (y : Y) : ∑ i, contrast a K y i = 0 := by
  simp only [contrast, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    (posterior a).sum_eq_one, one_mul]
  exact sub_self _

def normalizer (D : I → Basin q) (a : I → ℝ) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ)
    (x : ℕ × Ω) := ∑ i, posterior a i * (D i).factor Xs b x

theorem normalizer_one (A : ∀ i, (D i).Atlas) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (normalizer D a Xs b) (inProbability P) (𝓝 1) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).factor_expansion hiid hb).one.const_mul (posterior a i)
  unfold normalizer
  simpa only [mul_one, (posterior a).sum_eq_one] using ht

theorem mass (hiid : IsIIDSample q Xs P) :
    ∀ᶠ x in inProbability P, ∀ i, posterior (E.cost x) i =
      posterior a i * (D i).factor Xs b x / normalizer D a Xs b x := by
  have hv : ∀ᶠ x in inProbability P, ∀ i, (D i).Valid Xs x :=
    eventually_of_ae (.of_forall fun n => ae_all_iff.mpr fun i =>
      ((D i).ae_valid hiid).mono fun _ he => he n)
  filter_upwards [hv, E.balance] with x hx he i
  obtain ⟨r, hr⟩ := he
  let c := exp (-r) * ∑ j, exp (-a j)
  have hc : 0 < c := mul_pos (exp_pos _) (partition_pos a)
  have hu (j : I) : exp (-E.cost x j) = c * (posterior a j * (D j).factor Xs b x) := by
    rw [posterior_apply, (hx j).factor_eq, hr, ← mul_assoc]
    dsimp only [c]
    rw [mul_assoc (exp (-r)) _ (exp (-a j) / _), mul_div_cancel₀ _ (partition_pos a).ne',
      ← exp_add, ← exp_add]
    congr 1
    ring
  rw [posterior_apply, hu]
  simp_rw [hu]
  rw [← Finset.mul_sum, mul_div_mul_left _ _ hc.ne']
  rfl

theorem centered (hiid : IsIIDSample q Xs P) (s : ℕ × Ω → ℝ) (y : Y) :
    ∀ᶠ x in inProbability P, 0 < normalizer D a Xs b x →
      change (E.report K) (baseline a K) s x y =
        (∑ i, contrast a K y i * (((D i).factor Xs b x - 1) / s x)) /
          normalizer D a Xs b x := by
  filter_upwards [E.mass hiid] with x hx hN
  simp only [change, report, ProbDist.bind_apply, Prod.mk.eta, hx]
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, ← mul_div_assoc, ← Finset.sum_div,
    mul_sub, mul_one, Finset.sum_sub_distrib, contrast_sum, sub_zero]
  rw [div_right_comm]
  apply congrArg (· / s x)
  rw [div_sub' hN.ne', div_left_inj₀ hN.ne']
  simp only [contrast, normalizer, mul_sub, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by ring
  · exact Finset.sum_congr rfl fun i _ => by ring

variable (A : ∀ i, (D i).Atlas)

open ContinuousLinearMap

def first (a : I → ℝ) (K : Channel I Y ℝ) (y : Y) : ChartSpace A →L[ℝ] ℝ :=
  ∑ i, contrast a K y i • ((A i).correction.comp (proj i))

def second (a : I → ℝ) (K : Channel I Y ℝ) (y : Y) :
    ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ :=
  ∑ i, contrast a K y i •
    (((A i).covarianceForm + (2:ℝ) • (A i).correction.smulRight (A i).correction).bilinearComp
      (proj i) (proj i))

theorem first_apply (y : Y) (z : ChartSpace A) :
    first A a K y z = ∑ i, contrast a K y i * (A i).correction (z i) := by
  simp only [first, sum_apply, smul_apply]
  rfl

theorem second_apply (y : Y) (z w : ChartSpace A) :
    second A a K y z w = ∑ i, contrast a K y i * ((A i).covarianceForm (z i) (w i) +
      2 * ((A i).correction (z i) * (A i).correction (w i))) := by
  simp only [second, sum_apply, smul_apply]
  rfl

theorem second_symm (y : Y) (z w : ChartSpace A) :
    second A a K y z w = second A a K y w z := by
  rw [second_apply, second_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(A i).covarianceForm_symm, mul_comm ((A i).correction _)]

theorem second_self (y : Y) (z : ChartSpace A) :
    second A a K y z z = ∑ i, contrast a K y i * (A i).radialSquare (z i) := by
  rw [second_apply]
  simp only [Atlas.covarianceForm_self, Atlas.varianceForm, ← sq, sub_add_cancel]

/-- The linear contrast of the reported symbol. -/
def linear (a : I → ℝ) (K : Channel I Y ℝ) (y : Y) (x : X) :=
  ∑ i, contrast a K y i * (A i).influence x

/-- The second term is a contrast of *evidence* derivatives. The
outer product restores the term lost in passing to log evidence. -/
def quadratic (a : I → ℝ) (K : Channel I Y ℝ) (y : Y) (x : X × X) :=
  ∑ i, contrast a K y i * ((A i).pair.val x.1 x.2 +
    2 * ((A i).influence x.1 * (A i).influence x.2))

theorem first_innovation (y : Y) (x : X) :
    first A a K y (innovations A x) = linear A a K y x :=
  first_apply _ _ _ _

theorem second_innovation (y : Y) (x : X × X) :
    second A a K y (innovations A x.1) (innovations A x.2) = quadratic A a K y x :=
  second_apply _ _ _ _ _

theorem first_cancel (hiid : IsIIDSample q Xs P) (y : Y)
    (hy : linear A a K y =ᵐ[q] 0) :
    ∀ᶠ x in inProbability P, ∑ i, contrast a K y i * (A i).score Xs x = 0 := by
  have he : ∀ᵐ ω ∂P, ∀ j, linear A a K y (Xs j ω) = 0 :=
    ae_all_iff.mpr fun j => (hiid.measurePreserving j).quasiMeasurePreserving.ae hy
  refine eventually_of_ae (.of_forall fun n => ?_)
  filter_upwards [he] with ω hw
  change ∑ i, contrast a K y i * (A i).correction (fields A Xs n ω i) = 0
  rw [← first_apply, fields_eq, map_smul, map_sum]
  simp only [first_innovation, hw, Finset.sum_const_zero, smul_zero]

variable {A} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] (h : ChartLaw A Xs P μ)
  (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b)
  (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)

include h hiid hb

private theorem response {s : ℕ × Ω → ℝ} (hs : ∀ᶠ x in inProbability P, 0 < s x)
    (hz : Tendsto s (inProbability P) (𝓝 0)) (hm : ∀ n, AEMeasurable (fun ω => s (n, ω)) P)
    (L : ChartSpace A → Y → ℝ) (hc : Continuous L)
    (he : ∀ y, Tendsto (fun x => (∑ i, contrast a K y i * (((D i).factor Xs b x - 1) / s x)) -
      L (fields A Xs x.1 x.2) y) (inProbability P) (𝓝 0)) :
    Panel.Response (E.report K) (baseline a K) s μ L ∧
      Tendsto (fun x => change (E.report K) (baseline a K) s x - L (fields A Xs x.1 x.2))
        (inProbability P) (𝓝 0) := by
  have ht : TendstoInDistribution (fun n ω => L (fields A Xs n ω)) atTop L (fun _ => P) μ :=
    h.limit.continuous_comp hc
  let u := change (E.report K) (baseline a K) s
  let Z (x : ℕ × Ω) := L (fields A Xs x.1 x.2)
  have hu : Tendsto (fun x => u x - Z x) (inProbability P) (𝓝 0) := by
    refine tendsto_pi_nhds.mpr fun y => ?_
    have ht' : Tight P (fun x => Z x y) := Tight.of_law (Q := μ) (Z := fun z => L z y)
      (ht.continuous_comp (g := fun v : Y → ℝ => v y) (continuous_apply y))
    have hd := normalizer_one (a := a) A hiid hb
    have hd' := hd.sub_const 1
    rw [sub_self] at hd'
    have hh := ((he y).sub (ht'.mul_vanishing hd')).div hd one_ne_zero
    rw [sub_zero, zero_div] at hh
    refine hh.congr' ?_
    filter_upwards [hd.eventually_const_lt zero_lt_one, E.centered K hiid s y] with x hx he'
    change (_ - Z x y - Z x y * _) / _ = change (E.report K) (baseline a K) s x y - Z x y
    rw [he' hx]
    field_simp
    ring
  refine ⟨⟨hs, hz, hm, fun y hy => .of_forall (E.support K y hy), ?_⟩, hu⟩
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ ht
    ((tendsto_inProbability_iff (f := fun x => u x - Z x)).mp hu) ?_
  intro n
  exact AEMeasurable.of_eval fun y =>
    (((E.report K n).measurable y).sub_const ((baseline a K) y)).div (hm n)

include hm

/-- Joint stochastic first derivatives for every symbol, including
those whose derivative is identically zero. -/
theorem linear_coupling :
    Panel.Response (E.report K) (baseline a K) (fun x => √(b x)) μ
      (fun z y => 2 * first A a K y z) ∧
      Tendsto (fun x => change (E.report K) (baseline a K) (fun x => √(b x)) x -
        (fun y => 2 * first A a K y (fields A Xs x.1 x.2))) (inProbability P) (𝓝 0) := by
  have hs := hb.zero.sqrt
  rw [sqrt_zero] at hs
  refine E.response K h hiid hb (hb.pos.mono fun _ hx => sqrt_pos.mpr hx) hs
    (fun n => (hm n).sqrt) _ (continuous_pi fun y =>
      (first A a K y).continuous.const_mul _) ?_
  intro y
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).factor_expansion hiid hb).linear.const_mul (contrast a K y i)
  simp only [mul_zero, Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib] at ht
  refine ht.congr fun x => ?_
  rw [first_apply, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

theorem linear_response :
    Panel.Response (E.report K) (baseline a K) (fun x => √(b x)) μ
      (fun z y => 2 * first A a K y z) :=
  (E.linear_coupling K h hiid hb hm).1

/-- Cancellation occurs before taking the limit. Individual basins
can have nonzero, different linear effects that cancel at the sensor. -/
theorem quadratic_coupling (hc : ∀ y, linear A a K y =ᵐ[q] 0) :
    Panel.Response (E.report K) (baseline a K) b μ
      (fun z y => second A a K y z z) ∧
      Tendsto (fun x => change (E.report K) (baseline a K) b x -
        (fun y => second A a K y (fields A Xs x.1 x.2) (fields A Xs x.1 x.2)))
        (inProbability P) (𝓝 0) := by
  refine E.response K h hiid hb hb.pos hb.zero hm _
    (continuous_pi fun y => ChartLaw.quadratic_continuous _) ?_
  intro y
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).factor_expansion hiid hb).expansion.const_mul (contrast a K y i)
  simp only [mul_zero, Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib] at ht
  refine ht.congr' ?_
  filter_upwards [first_cancel K A hiid y (hc y)] with x hx
  rw [second_self]
  refine congrArg (· - ∑ i, contrast a K y i * (A i).radialSquare ((A i).field Xs x)) ?_
  simp only [sub_div, mul_sub, Finset.sum_sub_distrib]
  have he : ∑ i, contrast a K y i * (2 * √(b x) * (A i).score Xs x / b x) = 0 := by
    simp_rw [← mul_div_assoc, mul_left_comm (contrast a K y _) (2 * √(b x)),
      ← Finset.sum_div, ← Finset.mul_sum, hx, mul_zero, zero_div]
  rw [he, sub_zero]

theorem quadratic_response (hc : ∀ y, linear A a K y =ᵐ[q] 0) :
    Panel.Response (E.report K) (baseline a K) b μ
      (fun z y => second A a K y z z) :=
  (E.quadratic_coupling K h hiid hb hm hc).1

omit hiid hb hm in
theorem linear_detected {y : Y} (hy : ¬ linear A a K y =ᵐ[q] 0) :
    ∀ᵐ z ∂μ, 0 < information (baseline a K) (fun y => 2 * first A a K y z) := by
  let L := first A a K y
  have hp : 0 < baseline a K y := by
    refine ((baseline a K).nonneg y).lt_of_ne fun hz => hy ?_
    exact .of_forall fun _ => by simp [linear, contrast, ← hz, (zero_iff K y).mp hz.symm]
  have ha : Rotation.AlongArcs L := fun x y t _ =>
    (L.analyticAt _).comp (Rotation.analytic_arc x y t)
  have hd : μ.map L ≪ volume := by
    refine (h.density_iff L.continuous ha).mpr ?_
    by_contra! he
    apply hy
    filter_upwards [h.matching.feature] with x hx
    change linear A a K y x = 0
    rw [← first_innovation, show first A a K y = L from rfl, he _ hx, map_zero]
  have hh : ∀ᵐ z ∂μ, L z ≠ 0 := by
    have ht : μ.map L {0} = 0 := hd (measure_singleton _)
    rw [Measure.map_apply L.continuous.measurable (measurableSet_singleton _)] at ht
    simpa [ae_iff, Set.preimage] using ht
  exact hh.mono fun z hz => information_pos hp (mul_ne_zero two_ne_zero hz)

omit hb hm in
theorem quadratic_detected {y : Y} (hy : ¬ quadratic A a K y =ᵐ[q.prod q] 0) :
    ∀ᵐ z ∂μ, 0 < information (baseline a K) (fun y => second A a K y z z) := by
  let L := second A a K y
  have hp : 0 < baseline a K y := by
    refine ((baseline a K).nonneg y).lt_of_ne fun hz => hy ?_
    exact .of_forall fun _ => by simp [quadratic, contrast, ← hz, (zero_iff K y).mp hz.symm]
  have hd : μ.map (fun z => L z z) ≪ volume := by
    refine (h.density_iff_kernel hiid L (second_symm K A y)).mpr ?_
    exact fun he => hy (he.mono fun x hx => (second_innovation K A y x).symm.trans hx)
  have hh : ∀ᵐ z ∂μ, L z z ≠ 0 := by
    have ht : μ.map (fun z => L z z) {0} = 0 := hd (measure_singleton _)
    rw [Measure.map_apply (ChartLaw.quadratic_continuous L).measurable
      (measurableSet_singleton _)] at ht
    simpa [ae_iff, Set.preimage] using ht
  exact hh.mono fun z hz => information_pos hp hz

/-- The first nonzero sensor contrast. If both vanish there is no
claim about the eventual threshold at a higher order. -/
def Visible (A : ∀ i, (D i).Atlas) (a : I → ℝ) (K : Channel I Y ℝ) (k : ℕ) :=
  (k = 1 ∧ ∃ y, ¬ linear A a K y =ᵐ[q] 0) ∨
  (k = 2 ∧ (∀ y, linear A a K y =ᵐ[q] 0) ∧ ∃ y, ¬ quadratic A a K y =ᵐ[q.prod q] 0)

omit h in
/-- The sharp panel-size threshold for observing empirical selection
against the fixed baseline. Neither the power nor the measured response
has to be independent of the unobserved data. -/
theorem detection_iff {k : ℕ} (hv : Visible A a K k) (N : ℕ → ℕ) :
    Separates (E.report K) (fixed P (fun _ => baseline a K)) N ↔
      Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) atTop := by
  obtain ⟨μ, hμ, H⟩ := chart_law A hiid
  rcases hv with ⟨rfl, y, hy⟩ | ⟨rfl, he, y, hy⟩
  · rw [(E.linear_response K H hiid hb hm).separates_iff (linear_detected K H hy)]
    exact tendsto_congr' (hb.pos.mono fun x hx => by simp only [sq_sqrt hx.le, pow_one])
  exact (E.quadratic_response K H hiid hb hm he).separates_iff
    (quadratic_detected K H hiid hy)

omit h in
theorem invisible_iff {k : ℕ} (hv : Visible A a K k) (N : ℕ → ℕ) :
    Tendsto (fun n => tvDist (observations (E.report K) N n)
      (observations (fixed P (fun _ => baseline a K)) N n)) atTop (𝓝 0) ↔
    Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) (𝓝 0) := by
  obtain ⟨μ, hμ, H⟩ := chart_law A hiid
  rcases hv with ⟨rfl, y, hy⟩ | ⟨rfl, he, y, hy⟩
  · rw [(E.linear_response K H hiid hb hm).invisible_iff (linear_detected K H hy)]
    exact tendsto_congr' (hb.pos.mono fun x hx => by simp only [sq_sqrt hx.le, pow_one])
  exact (E.quadratic_response K H hiid hb hm he).invisible_iff
    (quadratic_detected K H hiid hy)

end Balanced

namespace Balanced

variable {D : I → Basin q} [Nonempty I] {a : I → ℝ}

open Rati.Condensation.CommonRecovery

/-- Every reader can decode whether the posterior fluctuates
exactly when every required reader receives enough reports at its own
first visible order. Different readers can have different alphabets,
temperatures, prior weights and sampling schedules. -/
theorem learns_iff {R : Type} {Y : R → Type} [∀ i, Fintype (Y i)] (S : Finset R)
    (A : ∀ i, (D i).Atlas) {u : R → ℕ × Ω → ℝ} {v : R → I → ℝ}
    (E : ∀ i, Balanced D Xs P (u i) (v i)) (K : ∀ i, Channel I (Y i) ℝ)
    (k : R → ℕ) (N : R → ℕ → ℕ) (hiid : IsIIDSample q Xs P)
    (hb : ∀ i ∈ S, ResponseWindow (inProbability P) (u i))
    (hm : ∀ i ∈ S, ∀ n, AEMeasurable (fun ω => u i (n, ω)) P)
    (hv : ∀ i ∈ S, Visible A (v i) (K i) (k i)) :
    Learns S (Hidden.experiment (Hidden.comparison (fun i => (E i).report (K i))
      (fun i => fixed P (fun _ => baseline (v i) (K i)))) N) id ↔
    ∀ i ∈ S, Tendsto (fun x => N i x.1 * u i x ^ k i) (inProbability P) atTop := by
  rw [Hidden.binary]
  exact forall_congr' fun i => forall_congr' fun hi =>
    (E i).detection_iff (K i) hiid (hb i hi) (hm i hi) (hv i hi) (N i)

section Two

variable [Fintype Y] {C : Bool → Basin q} (A : ∀ i, (C i).Atlas)
  (a : Bool → ℝ) {K : Channel Bool Y ℝ}

private theorem contrast_nonzero (hK : K false ≠ K true) :
    ∃ y, contrast a K y false ≠ 0 := by
  by_contra! he
  apply hK
  refine ProbDist.ext (funext fun y => ?_)
  have h := contrast_sum (a := a) K y
  rw [Fintype.sum_bool, he, add_zero] at h
  have hc (i) : contrast a K y i = 0 ↔ K i y = baseline a K y := by
    simp [contrast, (posterior_pos a i).ne', sub_eq_zero]
  exact ((hc _).mp (he _)).trans ((hc _).mp h).symm

private theorem split (y : Y) (t : Bool → ℝ) :
    ∑ i, contrast a K y i * t i = contrast a K y false * (t false - t true) := by
  have h := contrast_sum (a := a) K y
  rw [Fintype.sum_bool] at h ⊢
  linear_combination t true * h

theorem linear_cancel_iff (hK : K false ≠ K true) :
    (∀ y, linear A a K y =ᵐ[q] 0) ↔ (A false).influence =ᵐ[q] (A true).influence := by
  constructor
  · obtain ⟨y, hy⟩ := contrast_nonzero a hK
    intro h
    filter_upwards [h y] with x hx
    have hu := split (K := K) a y (fun i => (A i).influence x)
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hu.symm.trans hx)).resolve_left hy)
  intro h y
  filter_upwards [h] with x hx
  rw [linear, split (K := K) a y (fun i => (A i).influence x), hx, sub_self, mul_zero]
  rfl

theorem quadratic_cancel_iff (hK : K false ≠ K true)
    (he : (A false).influence =ᵐ[q] (A true).influence) :
    (∀ y, quadratic A a K y =ᵐ[q.prod q] 0) ↔
      uncurry (A false).pair.val =ᵐ[q.prod q] uncurry (A true).pair.val := by
  have hv (y : Y) : ∀ᵐ z ∂q.prod q, quadratic A a K y z = contrast a K y false *
      (uncurry (A false).pair.val z - uncurry (A true).pair.val z) := by
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
      Measure.quasiMeasurePreserving_snd.ae he] with z hx hy
    rw [quadratic, split (K := K) a y (fun i => (A i).pair.val z.1 z.2 +
      2 * ((A i).influence z.1 * (A i).influence z.2)), hx, hy, add_sub_add_right_eq_sub]
    rfl
  constructor
  · obtain ⟨y, hy⟩ := contrast_nonzero a hK
    intro h
    filter_upwards [h y, hv y] with x hx hz
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hz.symm.trans hx)).resolve_left hy)
  intro h y
  filter_upwards [h, hv y] with x hx hz
  rw [hz, hx, sub_self, mul_zero]
  rfl

/-- Any informative noisy readout of a two-basin choice has the
same first visible order as direct observation of the basin label. -/
theorem visible_two (hK : K false ≠ K true) (k : ℕ) :
    Visible A a K k ↔
    (k = 1 ∧ ¬ (A false).influence =ᵐ[q] (A true).influence) ∨
    (k = 2 ∧ (A false).influence =ᵐ[q] (A true).influence ∧
      ¬ uncurry (A false).pair.val =ᵐ[q.prod q] uncurry (A true).pair.val) := by
  rw [Visible, ← not_forall, ← not_forall, linear_cancel_iff A a hK]
  by_cases h : (A false).influence =ᵐ[q] (A true).influence
  · rw [quadratic_cancel_iff A a hK h]
  simp [h]

end Two
end Balanced
namespace Copies

open Basin.Balanced

theorem linear_iff (A : B.Atlas) (F : (first B).Atlas) (G : (second B).Atlas) :
    F.influence =ᵐ[q.prod q] G.influence ↔ A.influence =ᵐ[q] 0 := by
  refine ⟨fun h => ?_, linear_zero A F G⟩
  have he := ((left B).influence A F).symm.trans (h.trans ((right B).influence A G))
  filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
  have h' : (∫ _ : X, A.influence x ∂q) = ∫ y, A.influence y ∂q :=
    integral_congr_ae hx
  simpa only [integral_const, probReal_univ, one_smul, A.mean_influence, Pi.zero_apply] using h'

def family (B : Basin q) : Bool → Basin (q.prod q) :=
  Bool.rec (first B) (second B)

theorem population (B : Basin q) (i j : Bool) :
    (family B i).PopulationTie (family B j) := by
  cases i <;> cases j
  · exact ⟨.rfl, fun _ => rfl⟩
  · exact tied B
  · exact ⟨(tied B).common.symm, fun t => ((tied B).population t).symm⟩
  · exact ⟨.rfl, fun _ => rfl⟩

variable [Fintype Y] {K : Channel Bool Y ℝ} {Z : ℕ → Ω → X × X}

/-- No assumptions on the noise beyond distinct conditional rows.
The order is intrinsic to the original model. -/
theorem visible (A : B.Atlas) (G : ∀ i, (family B i).Atlas) (a : Bool → ℝ)
    (hK : K false ≠ K true) (k : ℕ) :
    Balanced.Visible G a K k ↔
      (k = 1 ∧ ¬ A.influence =ᵐ[q] 0) ∨
      (k = 2 ∧ A.influence =ᵐ[q] 0 ∧ ¬ uncurry A.pair.val =ᵐ[q.prod q] 0) := by
  have hl : (G false).influence =ᵐ[q.prod q] (G true).influence ↔ A.influence =ᵐ[q] 0 :=
    linear_iff A (G false) (G true)
  have hq : uncurry (G false).pair.val =ᵐ[(q.prod q).prod (q.prod q)]
      uncurry (G true).pair.val ↔ uncurry A.pair.val =ᵐ[q.prod q] 0 :=
    kernel_iff A (G false) (G true)
  rw [visible_two G a hK, hl, hq]

/-- Both ends of the detection window, for independent sufficient
statistics on the same observations. -/
theorem window (A : B.Atlas) (a : Bool → ℝ) (hK : K false ≠ K true)
    (hiid : IsIIDSample (q.prod q) Z P)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    {k : ℕ} (hk : (k = 1 ∧ ¬ A.influence =ᵐ[q] 0) ∨
      (k = 2 ∧ A.influence =ᵐ[q] 0 ∧ ¬ uncurry A.pair.val =ᵐ[q.prod q] 0))
    (N : ℕ → ℕ) :
    let E := Balanced.tied a hiid hm (population B)
    let v (n : ℕ) := tvDist (observations (E.report K) N n)
      (observations (fixed P (fun _ => baseline a K)) N n)
    (Tendsto v atTop (𝓝 0) ↔
      Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) (𝓝 0)) ∧
    (Tendsto v atTop (𝓝 1) ↔
      Tendsto (fun x => N x.1 * b x ^ k) (inProbability P) atTop) := by
  intro E v
  let G (i : Bool) := (family B i).has_atlas.some
  have hv := (visible A G a hK k).mpr hk
  exact ⟨E.invisible_iff K hiid hb hm hv N, E.detection_iff K hiid hb hm hv N⟩

end Copies
end Rati.SLT.Phase.Basin
