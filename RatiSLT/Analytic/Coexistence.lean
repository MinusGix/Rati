/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.ArcIntegral

/-!
# What fluctuates on a face of coexisting singularities?

For a fixed face the limiting posterior is a normalized vector of
positive radial transforms. A coarse observable has deterministic
posterior mean exactly when a signed sum of the radial **moments**
vanishes on the span of the observation directions, in every order.
These are moments because evidence adds across basins. In contrast,
the free energy test in TerminalOrder uses cumulants.

Outside this kernel, the limiting posterior mean has a density. For
the entire posterior vector the degeneracy condition simplifies to
pairwise equality of the radial laws among the surviving basins.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Coexistence
open Filter Topology MeasureTheory ProbabilityTheory Real Set Function SingularLearningTheory

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} [Fintype I] {D : I → Basin q} (A : ∀ i, (D i).Atlas)
  {S : Set I} {β : ℝ} (v u : I → ℝ)

/-- The finite log charges v enter with a minus sign. -/
def score (β : ℝ) (v : I → ℝ) (z : ChartSpace A) (i : I) :=
  -v i - (A i).terminal β (z i)

def split (S : Set I) (β : ℝ) (v : I → ℝ) (z : ChartSpace A) :=
  Gibbs.law S (score A β v z)

def read (u p : I → ℝ) := ∑ i, u i * p i

def report (S : Set I) (β : ℝ) (v u : I → ℝ) (z : ChartSpace A) :=
  read u (split A S β v z)

/-- Each baseline weight comes from the temperature, prior charge,
learning coefficient and volume amplitude. -/
def base (D : I → Basin q) (S : Set I) (β : ℝ) (v : I → ℝ) :=
  Gibbs.weight S (fun i => -v i - ((D i).lam * log β - log (D i).amplitude))

def center (D : I → Basin q) (S : Set I) (β : ℝ) (v u : I → ℝ) :=
  read u (Gibbs.law S (fun i => -v i - ((D i).lam * log β - log (D i).amplitude)))

def centered (D : I → Basin q) (S : Set I) (β : ℝ) (v u : I → ℝ) (i : I) :=
  (u i - center D S β v u) * base D S β v i

/-- On each finite combination of innovations, the moment identities
use the thermodynamic weights at the zero field. -/
def Invariant (S : Set I) (β : ℝ) (v u : I → ℝ) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
    ∀ (w : Fin n → ℝ) (k : ℕ),
    let z := ∑ j, w j • innovations A (x j)
    ∑ i, centered D S β v u i * (A i).radialMoment (z i) k = 0

omit [IsProbabilityMeasure q] [Fintype I] in
theorem continuous_score (hp : 0 < β) : Continuous (score A β v) :=
  continuous_pi fun i => continuous_const.sub
    (((A i).terminal_continuous hp).comp (continuous_apply i))

omit [IsProbabilityMeasure q] in
theorem continuous_split (hs : S.Nonempty) (hp : 0 < β) :
    Continuous (split A S β v) := (Gibbs.continuous hs).comp (continuous_score A v hp)

theorem continuous_read : Continuous (read u) := by unfold read; fun_prop

omit [IsProbabilityMeasure q] in
theorem continuous_report (hs : S.Nonempty) (hp : 0 < β) :
    Continuous (report A S β v u) :=
  (continuous_read u).comp (continuous_split A v hs hp)

theorem weight_arc (S : Set I) (hp : 0 < β) (i : I) :
    Rotation.AlongArcs (fun z => Gibbs.weight S (score A β v z) i) := by
  intro x y t ht
  by_cases hi : i ∈ S
  · simp only [Gibbs.weight, ite_eq_left hi, score, ChartLaw.point_arc]
    exact (analyticAt_const.sub ((A i).arc_energy hp (x i) (y i) t ht)).rexp
  simp only [Gibbs.weight, ite_eq_right hi]
  exact analyticAt_const

theorem report_arc (hs : S.Nonempty) (hp : 0 < β) :
    Rotation.AlongArcs (report A S β v u) := by
  intro x y t ht
  have ha := weight_arc A v S hp
  have hd := Finset.analyticAt_fun_sum Finset.univ fun i _ => ha i x y t ht
  exact Finset.analyticAt_fun_sum Finset.univ fun i _ =>
    analyticAt_const.mul ((ha i x y t ht).div hd (Gibbs.total_pos hs _).ne')

omit [Fintype I] in
theorem score_zero (hp : 0 < β) :
    score A β v 0 = fun i => -v i - ((D i).lam * log β - log (D i).amplitude) := by
  ext i
  rw [score, Pi.zero_apply, (A i).terminal_zero hp]

theorem report_zero (S : Set I) (hp : 0 < β) :
    report A S β v u 0 = center D S β v u := by
  rw [report, split, score_zero A v hp, center]

omit [Fintype I] in
theorem ray_weight (S : Set I) (hp : 0 < β) (z : ChartSpace A) (s : ℝ) (i : I) :
    Gibbs.weight S (score A β v (s • z)) i =
      base D S β v i * mgf ((A i).mark (z i)) (A i).referenceCone (√β*s) := by
  by_cases hi : i ∈ S
  swap
  · simp [Gibbs.weight, base, hi]
  rw [Gibbs.weight, ite_eq_left hi, score, Pi.smul_apply, (A i).terminal_formula hp,
    (A i).cumulant_smul, sub_sub_eq_add_sub]
  rw [show -v i + (A i).cumulant (z i) (√β*s) - ((D i).lam * log β - log (D i).amplitude) =
    -v i - ((D i).lam * log β - log (D i).amplitude) + (A i).cumulant (z i) (√β*s) by ring,
    exp_add, Atlas.cumulant, cgf, exp_log (mgf_pos ((A i).mark_exp _ _))]
  simp only [base, Gibbs.weight, ite_eq_left hi]

/-- The unnormalised, centered numerator on a ray. -/
def transform (c : I → ℝ) (z : ChartSpace A) (s : ℝ) :=
  ∑ i, c i * mgf ((A i).mark (z i)) (A i).referenceCone s

theorem transform_zero_iff (c : I → ℝ) (z : ChartSpace A) :
    transform A c z = 0 ↔ ∀ k, ∑ i, c i * (A i).radialMoment (z i) k = 0 := by
  let f (i : I) := mgf ((A i).mark (z i)) (A i).referenceCone
  have hf (i : I) (s : ℝ) : AnalyticAt ℝ (f i) s := analyticAt_mgf ((A i).mark_interior _ s)
  have hg : AnalyticOnNhd ℝ (transform A c z) univ := fun s _ =>
    Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hf i s)
  have hh (k : ℕ) : iteratedDeriv k (transform A c z) 0 =
      ∑ i, c i * (A i).radialMoment (z i) k := by
    change iteratedDeriv k (fun s => ∑ i, c i * f i s) 0 = _
    rw [iteratedDeriv_fun_sum (f := fun i s => c i * f i s)
      (fun i _ => (analyticAt_const.mul (hf i 0)).contDiffAt)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [iteratedDeriv_const_mul _ (hf i 0).contDiffAt, (A i).radialMoment_eq]
  simp only [← hh]
  constructor
  · intro h k
    simp [h]
  intro h
  have hs := (hg 0 trivial).hasFPowerSeriesAt
  have he : AnalyticOnNhd ℝ (0 : ℝ → ℝ) univ := fun _ _ => analyticAt_const
  have ht := (he 0 trivial).hasFPowerSeriesAt
  simp only [h] at hs
  simp only [iteratedDeriv_const_zero] at ht
  have hu : transform A c z =ᶠ[𝓝 0] 0 := by
    filter_upwards [hs.eventually_hasSum_sub, ht.eventually_hasSum_sub] with s hx hy
    exact hx.unique hy
  exact funext fun _ => hg.eqOn_of_preconnected_of_eventuallyEq he isPreconnected_univ trivial hu
    trivial

theorem ray_report (hs : S.Nonempty) (hp : 0 < β) (z : ChartSpace A) (s : ℝ) :
    report A S β v u (s • z) - center D S β v u =
      transform A (centered D S β v u) z (√β*s) /
        ∑ i, Gibbs.weight S (score A β v (s • z)) i := by
  have he := Gibbs.total hs (score A β v (s • z))
  rw [report, read, split, ← mul_one (center D S β v u), ← he, Finset.mul_sum,
    ← Finset.sum_sub_distrib, transform, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sub_mul, Gibbs.law, ← mul_div_assoc, centered, mul_assoc,
    ← ray_weight A v S hp z s]

theorem ray_report_iff (hs : S.Nonempty) (hp : 0 < β) (z : ChartSpace A) :
    (∀ t : ℝ, report A S β v u (t • z) = report A S β v u 0) ↔
      ∀ k, ∑ i, centered D S β v u i * (A i).radialMoment (z i) k = 0 := by
  rw [← transform_zero_iff]
  have ht (s : ℝ) : report A S β v u (s • z) = report A S β v u 0 ↔
      transform A (centered D S β v u) z (√β*s) = 0 := by
    rw [report_zero A v u S hp, ← sub_eq_zero, ray_report A v u hs hp,
      div_eq_zero_iff, or_iff_left (Gibbs.total_pos hs _).ne']
  simp only [ht]
  constructor
  · intro he
    ext t
    have hu := he (t / √β)
    rwa [mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne'] at hu
  exact fun he t => congrFun he _

variable {A} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
include h hiid

/-- Exact criterion for a nonrandom limiting posterior average.
It only uses finite sums, the original observations, and face moments. -/
theorem report_iff (hs : S.Nonempty) (hp : 0 < β) :
    (∀ᵐ z ∂μ, report A S β v u z = report A S β v u 0) ↔ Invariant A S β v u := by
  rw [h.test_on_rays hiid (continuous_report A v u hs hp)]
  simp only [ray_report_iff A v u hs hp, Invariant]

theorem report_density (hs : S.Nonempty) (hp : 0 < β) :
    μ.map (report A S β v u) ≪ volume ↔ ¬ Invariant A S β v u := by
  rw [h.density_iff_nonconstant (continuous_report A v u hs hp) (report_arc A v u hs hp),
    report_iff v u h hiid hs hp]

omit h hiid [IsProbabilityMeasure q] in
/-- The score difference of two active states is their limiting log
odds, regardless of how many other states survive. -/
theorem odds (A : ∀ i, (D i).Atlas) {i j : I} (hi : i ∈ S) (hj : j ∈ S)
    (z : ChartSpace A) (β : ℝ) :
    log (split A S β v z i / split A S β v z j) = v j - v i +
      ((A j).terminal β (z j) - (A i).terminal β (z i)) := by
  rw [split, Gibbs.log_odds hi hj, score, score]
  ring

theorem odds_iff (hp : 0 < β) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    (∀ᵐ z ∂μ, log (split A S β v z i / split A S β v z j) =
      log (split A S β v 0 i / split A S β v 0 j)) ↔ ChartLaw.EqualMoments A i j := by
  rw [← h.gap_iff hiid hp]
  apply eventually_congr
  filter_upwards with z
  simp only [odds v A hi hj, Pi.zero_apply, add_right_inj]
  constructor <;> intro e <;> linarith

theorem odds_density (hp : 0 < β) {i j : I} (hi : i ∈ S) (hj : j ∈ S) :
    μ.map (fun z => log (split A S β v z i / split A S β v z j)) ≪ volume ↔
      ¬ ChartLaw.EqualMoments A i j := by
  rw [← odds_iff v h hiid hp hi hj]
  apply h.density_iff_nonconstant
  · simp only [odds v A hi hj]
    exact continuous_const.add ((((A j).terminal_continuous hp).comp (continuous_apply j)).sub
      (((A i).terminal_continuous hp).comp (continuous_apply i)))
  intro x y t ht
  simp only [odds v A hi hj, ChartLaw.point_arc]
  exact analyticAt_const.add (((A j).arc_energy hp _ _ _ ht).sub
    ((A i).arc_energy hp _ _ _ ht))

/-- Every coordinate is deterministic precisely when all surviving
basins have identical radial laws on the joint field directions. -/
theorem split_iff (hs : S.Nonempty) (hp : 0 < β) :
    (∀ᵐ z ∂μ, split A S β v z = split A S β v 0) ↔
      ∀ i ∈ S, ∀ j ∈ S, ChartLaw.EqualMoments A i j := by
  constructor
  · intro he i hi j hj
    refine (odds_iff v h hiid hp hi hj).mp ?_
    filter_upwards [he] with z hz
    rw [hz]
  intro he
  have he' : ∀ᵐ z ∂μ, ∀ i ∈ S, ∀ j ∈ S,
      log (split A S β v z i / split A S β v z j) =
        log (split A S β v 0 i / split A S β v 0 j) := by
    refine (eventually_all_finite S.toFinite).mpr fun i hi =>
      (eventually_all_finite S.toFinite).mpr fun j hj => ?_
    exact (odds_iff v h hiid hp hi hj).mpr (he i hi j hj)
  filter_upwards [he'] with z hz
  let p := split A S β v z
  let p₀ := split A S β v 0
  have hc (i j : I) : p i * p₀ j = p₀ i * p j := by
    by_cases hi : i ∈ S
    swap
    · simp only [p, p₀, split, Gibbs.zero hi, zero_mul]
    by_cases hj : j ∈ S
    swap
    · simp only [p, p₀, split, Gibbs.zero hj, mul_zero]
    have hu : 0 < p i / p j := div_pos (Gibbs.pos hi _) (Gibbs.pos hj _)
    have hv : 0 < p₀ i / p₀ j := div_pos (Gibbs.pos hi _) (Gibbs.pos hj _)
    have heq := Real.log_injOn_pos hu hv (hz i hi j hj)
    exact (div_eq_div_iff (Gibbs.pos hj _).ne' (Gibbs.pos hj _).ne').mp heq
  funext i
  have ht := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hc i j)
  simpa only [← Finset.mul_sum, p, p₀, split, Gibbs.total hs, mul_one] using ht

theorem all_reports_iff (hs : S.Nonempty) (hp : 0 < β) :
    (∀ u, Invariant A S β v u) ↔ ∀ i ∈ S, ∀ j ∈ S, ChartLaw.EqualMoments A i j := by
  classical
  rw [← split_iff v h hiid hs hp]
  constructor
  · intro he
    have hu (i : I) := (report_iff v (Pi.single i 1) h hiid hs hp).mpr (he _)
    filter_upwards [ae_all_iff.mpr hu] with z hz
    ext i
    simpa only [report, read, Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true] using hz i
  intro he u
  refine (report_iff v u h hiid hs hp).mp ?_
  filter_upwards [he] with z hz
  rw [report, hz, report]

omit hiid in
/-- All relative open intervals between attained support levels
receive positive probability, with domination of Lebesgue measure. -/
theorem interior_density (hs : S.Nonempty) (hp : 0 < β)
    {x y : ChartSpace A} (hx : x ∈ μ.support) (hy : y ∈ μ.support)
    {a b : ℝ} (hl : report A S β v u x < a) (hr : b < report A S β v u y) :
    volume.restrict (Icc a b) ≪ μ.map (report A S β v u) := by
  have hc := continuous_report A v u hs hp
  refine h.matching.invariant.interval hc.measurable (report_arc A v u hs hp) ?_ ?_
  · exact ((Measure.mem_support_iff_forall x).mp hx _
      (hc.continuousAt.eventually (ge_mem_nhds hl))).ne'
  exact ((Measure.mem_support_iff_forall y).mp hy _
    (hc.continuousAt.eventually (le_mem_nhds hr))).ne'

end Rati.SLT.Phase.Basin.Coexistence
