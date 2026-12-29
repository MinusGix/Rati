/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreTail
import Rati.Math.ScalarRecovery
import RatiSLT.WeakPanel

/-! # Estimating a population mean by scoring one record

A finite experiment identifies a population mean exactly when some
statistic of one record is unbiased at every parameter. The robust
version allows both deterministic frequency noise and bias.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {W A : Type*} [MeasurableSpace W] [Fintype A] {P : LawFamily W A}
    {g : W → ℝ} {r ε : ℝ}

def populationMean (g : W → ℝ) (μ : ProbabilityMeasure W) : ℝ :=
  ∫ w, g w ∂(μ : Measure W)

def feasible (P : LawFamily W A) (g : W → ℝ) : Set ((A → ℝ) × ℝ) :=
  range fun μ => ((P.population μ).prob, populationMean g μ)

/-- Mix two populations with nonnegative weights summing to one. -/
def populationMix (μ ν : ProbabilityMeasure W) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) : ProbabilityMeasure W :=
  ⟨ENNReal.ofReal u • (μ : Measure W) + ENNReal.ofReal v • (ν : Measure W), ⟨by
    simp only [add_apply, smul_apply, smul_eq_mul, measure_univ, mul_one]
    rw [← ENNReal.ofReal_add hu hv, hs, ENNReal.ofReal_one]⟩⟩

theorem populationMean_mix (μ ν : ProbabilityMeasure W) {u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hs : u + v = 1) (hμ : Integrable g (μ : Measure W))
    (hν : Integrable g (ν : Measure W)) :
    populationMean g (populationMix μ ν hu hv hs) =
      u * populationMean g μ + v * populationMean g ν := by
  change (∫ w, g w ∂(ENNReal.ofReal u • (μ : Measure W) +
    ENNReal.ofReal v • (ν : Measure W))) = _
  rw [integral_add_measure (hμ.smul_measure ENNReal.ofReal_ne_top)
    (hν.smul_measure ENNReal.ofReal_ne_top), integral_smul_measure, integral_smul_measure,
    ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hv]
  rfl

/-- On probability vectors, absorb the affine offset into each score. -/
theorem affine_statistic (L : (A → ℝ) →L[ℝ] ℝ) (c : ℝ) :
    ∃ t : A → ℝ, ∀ p : ProbDist A ℝ, p.expect t = L p.prob + c := by
  classical
  refine ⟨fun a => L (Pi.single a 1) + c, fun p => ?_⟩
  rw [ProbDist.expect_add, ProbDist.expect_const]
  congr 1
  conv => rhs; rw [pi_eq_sum_univ' p.prob]
  simp only [ProbDist.expect, map_sum, map_smul, smul_eq_mul]

/-- A uniform bias bound at individual parameters transfers to
every population with integrable target. -/
theorem score_bias (μ : ProbabilityMeasure W) {t : A → ℝ} {b : ℝ}
    (hg : Integrable g (μ : Measure W)) (hb : ∀ w, |(P.law w).expect t - g w| ≤ b) :
    |(P.population μ).expect t - populationMean g μ| ≤ b := by
  have hi : Integrable (fun w => (P.law w).expect t) (μ : Measure W) :=
    integrable_finsetSum _ fun a _ => (P.integrable _ a).mul_const _
  rw [population, average_expect, populationMean, ← integral_sub hi hg, ← Real.norm_eq_abs]
  have hh : ∀ᵐ w ∂(μ : Measure W), ‖(P.law w).expect t - g w‖ ≤ b :=
    .of_forall fun w => (Real.norm_eq_abs _).trans_le (hb w)
  simpa using norm_integral_le_of_norm_le_const hh

/-- A finite-sample guarantee using the range of the chosen table.
The bound is independent of the size of the observation alphabet. -/
theorem score_confidence (μ : ProbabilityMeasure W) (N : ℕ) [NeZero N]
    {t : A → ℝ} {l R b : ℝ} (hg : Integrable g (μ : Measure W))
    (hb : ∀ w, |(P.law w).expect t - g w| ≤ b) (hR : 0 < R)
    (ht : ∀ a, t a ∈ Icc l (l + R)) (hε : b ≤ ε) :
    ((P.population μ).iid N).chance (fun w =>
      ε ≤ |(N : ℝ)⁻¹ * ∑ i, t (w i) - populationMean g μ|) ≤
        2 * Real.exp (-2 * N * ((ε - b) / R) ^ 2) := by
  simpa only [ProbDist.empirical_expect] using
    (P.population μ).score_tail N hR ht (score_bias μ hg hb) hε

variable [MetricSpace W] [CompactSpace W] [BorelSpace W]

/-- Even a two-point population gives infinitely many different means
whenever the score distinguishes the two points. -/
theorem infinite_means {x y : W} (hg : Continuous g) (hne : g x ≠ g y) :
    (range (populationMean g)).Infinite := by
  let f (a : ℝ) := a * g x + (1 - a) * g y
  have hinj : Function.Injective f := by
    intro a b e
    unfold f at e
    exact sub_eq_zero.mp ((mul_eq_zero.mp (show (a - b) * (g x - g y) = 0 by
      linarith only [e])).resolve_right (sub_ne_zero.mpr hne))
  refine ((Icc_infinite (show (0 : ℝ) < 1 from zero_lt_one)).image hinj.injOn).mono ?_
  rintro _ ⟨a, ha, rfl⟩
  let δ (z : W) : ProbabilityMeasure W := ⟨Measure.dirac z, inferInstance⟩
  have hm (z : W) : populationMean g (δ z) = g z := integral_dirac g z
  have hi (z : W) : Integrable g (δ z : Measure W) :=
    hg.integrable_of_hasCompactSupport (.of_compactSpace _)
  have u := populationMean_mix (δ x) (δ y) ha.1 (sub_nonneg.mpr ha.2)
    (show a + (1 - a) = 1 by ring) (hi x) (hi y)
  rw [hm, hm] at u
  exact ⟨_, u⟩

theorem continuous_populationMean (hg : Continuous g) : Continuous (populationMean g) :=
  ProbabilityMeasure.continuous_integral_boundedContinuousFunction
    (BoundedContinuousFunction.mkOfCompact ⟨_, hg⟩)

theorem compact_feasible (hc : ∀ a, Continuous fun w => P.law w a)
    (hg : Continuous g) : IsCompact (P.feasible g) := by
  have hp : Continuous fun μ => (P.population μ).prob :=
    continuous_pi fun a => ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨_, hc a⟩)
  exact isCompact_range (hp.prodMk (continuous_populationMean hg))

theorem convex_feasible (P : LawFamily W A) (hg : Continuous g) :
    Convex ℝ (P.feasible g) := by
  rintro _ ⟨μ, rfl⟩ _ ⟨ν, rfl⟩ u v hu hv hs
  refine ⟨populationMix μ ν hu hv hs, Prod.ext ?_ ?_⟩
  · funext a
    exact populationMean_mix μ ν hu hv hs (P.integrable _ a) (P.integrable _ a)
  exact populationMean_mix μ ν hu hv hs
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))
    (hg.integrable_of_hasCompactSupport (.of_compactSpace _))

/-- The mean can vary by less than twice the tolerance whenever
the observed laws are at distance at most twice the noise level. -/
def Resolved (P : LawFamily W A) (g : W → ℝ) (r ε : ℝ) : Prop :=
  ∀ μ ν, dist (P.population μ).prob (P.population ν).prob ≤ 2 * r →
    |populationMean g μ - populationMean g ν| < 2 * ε

omit [MetricSpace W] [CompactSpace W] [BorelSpace W] in
theorem resolved_of_decoder {G : ProbDist A ℝ → ℝ}
    (h : ∀ μ q, dist q.prob (P.population μ).prob ≤ r → |G q - populationMean g μ| < ε) :
    P.Resolved g r ε := by
  intro μ ν hd
  let p := P.population μ
  let q := P.population ν
  let m := ProbDist.mix (1/2) (by norm_num) (by norm_num) p q
  have he : m.prob = midpoint ℝ p.prob q.prob := by
    funext a
    simp only [m, ProbDist.mix, midpoint_eq_smul_add, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      invOf_eq_inv]
    ring
  have h₁ := h μ m (by
    rw [he, dist_midpoint_left, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change dist p.prob q.prob ≤ 2 * r at hd
    linarith)
  have h₂ := h ν m (by
    rw [he, dist_midpoint_right, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    change dist p.prob q.prob ≤ 2 * r at hd
    linarith)
  rw [abs_lt] at h₁ h₂ ⊢
  constructor <;> linarith

/-- No nonlinear processing of frequencies can beat the optimal
single-record score in this deterministic worst-case guarantee. -/
theorem robust_statistic_iff (hc : ∀ a, Continuous fun w => P.law w a)
    (hg : Continuous g) (hε : 0 < ε) :
    (∃ t : A → ℝ, ∀ μ (q : ProbDist A ℝ), dist q.prob (P.population μ).prob ≤ r →
      |q.expect t - populationMean g μ| < ε) ↔ P.Resolved g r ε := by
  refine ⟨fun ⟨t, ht⟩ => resolved_of_decoder (G := fun q => q.expect t) ht, fun h => ?_⟩
  obtain ⟨L, c, hl⟩ := (Math.ScalarRecovery.robust_iff (r := r)
    (P.convex_feasible hg) (compact_feasible hc hg) hε).mpr (by
      rintro _ _ _ _ ⟨μ, he⟩ ⟨ν, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      exact h μ ν)
  obtain ⟨t, ht⟩ := affine_statistic L c
  refine ⟨t, fun μ q hq => ?_⟩
  rw [ht]
  exact hl _ _ ⟨μ, rfl⟩ _ hq

/-- Exact identification of a population average by a finite law is
equivalent to an unbiased statistic at every individual parameter. -/
theorem unbiased_iff (hc : ∀ a, Continuous fun w => P.law w a)
    (hg : Continuous g) :
    (∃ t : A → ℝ, ∀ w, (P.law w).expect t = g w) ↔
      ∀ μ ν, P.population μ = P.population ν → populationMean g μ = populationMean g ν := by
  constructor
  · rintro ⟨t, ht⟩ μ ν he
    have hh := congrArg (fun p : ProbDist A ℝ => p.expect t) he
    simpa only [population, average_expect, ht, populationMean] using hh
  intro h
  obtain ⟨L, c, hl⟩ := Math.ScalarRecovery.affine_exact
    (P.convex_feasible hg) (compact_feasible hc hg) (by
      rintro _ _ _ ⟨μ, he⟩ ⟨ν, he'⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      obtain ⟨hh, rfl⟩ := Prod.mk.inj he'
      exact h μ ν (by ext a; exact congrFun hh.symm a))
  obtain ⟨t, ht⟩ := affine_statistic L c
  refine ⟨t, fun w => ?_⟩
  have he := hl _ _ ⟨(⟨Measure.dirac w, inferInstance⟩ : ProbabilityMeasure W), rfl⟩
  rw [← ht] at he
  change (P.average (Measure.dirac w)).expect t = ∫ x, g x ∂Measure.dirac w at he
  simpa only [average_expect, integral_dirac] using he

end Rati.SLT.LawFamily
