/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Universal
import RatiSLTExamples.ValueBias
import Rati.LogicalInduction.UniversalPrior
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Rational universal prediction with singular likelihoods

Every normal crossing with arbitrary powers and analytic monomial
prior admits an exact rational prefix law. The existing UniversalPrior
dyadic mixture, including its unallocated tail budget, is the truncation
of an empirical singular catalogue. Positive rescaling leaves both
local exponents unchanged. Nevertheless the full code can be made
arbitrarily slow, and each fixed finite group can lose its share.
-/

noncomputable section
namespace Rati.SLT.SingularPrior

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Phase Signal NormalCrossing Rati.LogicalInduction.UniversalPrior

/-- The observed symbol is the second coordinate of a draw. -/
def likelihood (M : Model) (s : BitStr) (w : Fin M.d → ℝ) :=
  (s.map fun b => p M.u 0 w (true, b)).prod

/-- Rational recursion on the moments of the signal. -/
def compute (m : ℕ → ℚ) : BitStr → ℕ → ℚ
  | [], j => m j
  | b :: s, j => compute m s j / 2 + (if b then 1 else -1) * compute m s (j + 1) / 4

/-- Any analytic signal model with rational normalized prior moments.
The sequence m is data for the recursion, so it can be supplied by a
closed formula without computing a real integral at run time. -/
structure Law where
  M : Model
  m : ℕ → ℚ
  moment : ∀ j, (m j : ℝ) = (M.basin 0).mass⁻¹ *
    ∫ w, M.u w ^ j ∂priorMeasure M.φ M.W

namespace Law

variable (D : Law)

local notation "B" => D.M.basin 0
local notation "μ" => priorMeasure D.M.φ D.M.W

theorem continuous (s : BitStr) : Continuous (likelihood D.M s) := by
  have hu := D.M.geometry.continuous
  induction s with
  | nil => exact continuous_const
  | cons b s ih =>
    have he : likelihood D.M (b :: s) = fun w =>
        p D.M.u 0 w (true, b) * likelihood D.M s w := rfl
    rw [he]
    cases b <;> simp only [p, Bool.false_eq_true, ↓reduceIte] <;> fun_prop

theorem integrable (s : BitStr) (j : ℕ) :
    Integrable (fun w => D.M.u w ^ j * likelihood D.M s w) μ :=
  (B).integrable_prior ((D.M.geometry.continuous.pow j).mul (D.continuous s)).continuousOn

theorem integral (s : BitStr) (j : ℕ) :
    (compute D.m s j : ℝ) = (B).mass⁻¹ *
      ∫ w, D.M.u w ^ j * likelihood D.M s w ∂μ := by
  induction s generalizing j with
  | nil => simpa [compute, likelihood] using D.moment j
  | cons b s ih =>
    have he (w : Fin D.M.d → ℝ) :
        D.M.u w ^ j * likelihood D.M (b :: s) w =
          D.M.u w ^ j * likelihood D.M s w / 2 +
          (if b then (1 : ℝ) else -1) * (D.M.u w ^ (j + 1) * likelihood D.M s w) / 4 := by
      cases b <;> simp [likelihood, p, pow_succ] <;> ring
    rw [compute, Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_mul, ih, ih]
    simp_rw [he]
    rw [integral_add ((D.integrable s j).div_const _)
      (((D.integrable s _).const_mul _).div_const _),
      integral_div, integral_div, integral_const_mul]
    cases b <;> norm_num <;> ring

theorem split (s : BitStr) (j : ℕ) :
    compute D.m (s ++ [false]) j + compute D.m (s ++ [true]) j = compute D.m s j := by
  induction s generalizing j with
  | nil => simp [compute]; ring
  | cons b s ih =>
    simp only [List.cons_append, compute]
    linear_combination (ih j) / 2 + (if b then (1 : ℚ) else -1) / 4 * (ih (j+1))

theorem law_empty : compute D.m [] 0 = 1 := by
  apply Rat.cast_inj (α := ℝ) |>.mp
  rw [D.integral]
  have hm : (μ).real univ = (B).mass := (B).mass_eq_prior.symm
  simp [likelihood, hm, (B).mass_pos.ne']

theorem likelihood_nonneg (s : BitStr) {w : Fin D.M.d → ℝ} (hw : w ∈ D.M.W) :
    0 ≤ likelihood D.M s w := by
  refine List.prod_nonneg fun a ha => ?_
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  exact Signal.nonneg le_rfl (D.M.geometry.bounded w hw) _

/-- A rational probability measure in the original induction API. -/
def law : Semimeasure where
  prob s := compute D.m s 0
  nonneg s := by
    apply Rat.cast_nonneg (K := ℝ) |>.mp
    rw [D.integral]
    refine mul_nonneg (inv_nonneg.mpr (B).mass_pos.le) (integral_nonneg_of_ae ?_)
    have he : ∀ᵐ w ∂μ, w ∈ D.M.W := ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (ae_iff.mp (ae_restrict_mem D.M.geometry.compact.measurableSet)))
    filter_upwards [he] with w hw
    simpa using D.likelihood_nonneg s hw
  empty_le_one := D.law_empty.le
  superadd s := (D.split s 0).le

theorem proper : D.law.IsProbMeasure :=
  ⟨D.law_empty, fun s => D.split s 0⟩

/-- At zero offset the benchmark is the true log density on its support. -/
def benchmark (_ : Observation) := Real.log (1/2)

theorem calibrated : (B).LikelihoodBound benchmark := by
  refine ⟨measurable_const, fun w hw => ⟨Integrable.of_finite, ?_⟩⟩
  have hp (b : Bool) := Signal.pos (D.M.geometry.subset hw) 0 b
  change (∫ x, exp (log (p D.M.u 0 w x) - log (1 / 2)) ∂q) ≤ 1
  rw [integral_q, exp_sub, exp_sub, exp_log (hp true), exp_log (hp false),
    exp_log (by norm_num : (0 : ℝ) < 1 / 2)]
  simp [p]
  linarith

theorem fit : (B).reference =ᵐ[q] benchmark := by
  filter_upwards [ae_first] with x he
  obtain ⟨b, c⟩ := x
  change b = true at he
  subst b
  change log (p D.M.u 0 D.M.w₀ (true, c)) = log (1 / 2)
  rw [Signal.reference D.M.geometry.zero]
  simp

def word (ω : ℕ → Bool) (n : ℕ) : BitStr := List.ofFn fun i : Fin n => ω i

theorem factor (n : ℕ) (ω : ℕ → Bool) {w : Fin D.M.d → ℝ} (hw : w ∈ D.M.W) :
    Sequential.product (fun x => exp (1 * (log (p D.M.u 0 w x) - benchmark x)))
      sample n ω = 2 ^ n * likelihood D.M (word ω n) w := by
  have he (i : ℕ) : exp (1 * (log (p D.M.u 0 w (sample i ω)) - benchmark (sample i ω))) =
      2 * p D.M.u 0 w (true, ω i) := by
    rw [sample, one_mul, exp_sub, exp_log (Signal.pos (D.M.geometry.subset hw) 0 (ω i)),
      benchmark, exp_log (by norm_num : (0 : ℝ) < 1/2)]
    ring
  simp only [Sequential.product, he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    likelihood, word, List.map_ofFn, List.prod_ofFn, comp_apply]
  rw [← Fin.prod_univ_eq_prod_range (fun i => p D.M.u 0 w (true, ω i)) n]

/-- Equality at every prefix, not just almost surely. -/
theorem identity (n : ℕ) (ω : ℕ → Bool) :
    (B).ratio benchmark 1 sample n ω = 2 ^ n * (D.law.prob (word ω n) : ℝ) := by
  have he : ∀ᵐ w ∂μ, w ∈ D.M.W := ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (ae_restrict_mem D.M.geometry.compact.measurableSet)))
  rw [Basin.ratio, show D.law.prob (word ω n) = compute D.m (word ω n) 0 from rfl, D.integral]
  have h0 : ∀ w : Fin D.M.d → ℝ, D.M.u w ^ 0 = 1 := fun _ => pow_zero _
  simp only [h0, one_mul]
  rw [← mul_assoc, mul_comm _ (B).mass⁻¹, mul_assoc, ← integral_const_mul ((2 : ℝ) ^ n)]
  have heq := integral_congr_ae (he.mono fun _ hw => D.factor n ω hw)
  simp only [one_mul] at heq
  exact congrArg ((B).mass⁻¹ * ·) heq

theorem floor : (B).LossFloor benchmark 1 (log 2) := by
  filter_upwards [ae_first] with x he w hw
  obtain ⟨b, c⟩ := x
  change b = true at he
  subst b
  have hp : 1 / 4 ≤ p D.M.u 0 w (true, c) := by
    obtain ⟨h₁, h₂⟩ := abs_le.mp (D.M.geometry.bounded w hw)
    cases c <;> simp [p] <;> linarith
  change -log 2 ≤ 1 * (log (p D.M.u 0 w (true, c)) - log (1 / 2))
  have hl := log_le_log (by norm_num : (0 : ℝ) < 1/4) hp
  rw [show (1/4 : ℝ) = (1/2) * (1/2) by norm_num, log_mul (by norm_num) (by norm_num),
    one_div, log_inv] at hl
  rw [one_div, log_inv]
  linarith

end Law

section Monomials

open Monomial

variable {d : ℕ} (k r : Fin (d + 2) → ℕ)

/-- The unnormalized integral of the jth signal power, with
independent signal and prior orders on all coordinates. -/
def raw (j : ℕ) : ℚ :=
  ∏ i, let z := (k i + 1) * j + 2 * r i
       (1 - (-1) ^ (z + 1)) / (z + 1 : ℚ)

theorem raw_cast (j : ℕ) :
    (raw k r j : ℝ) = ∫ w in cube d, signal k w ^ j * density r w := by
  have he (z : ℕ) : (∫ t in Icc (-1 : ℝ) 1, t ^ z) =
      (1 - (-1) ^ (z + 1)) / (z + 1 : ℝ) := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num),
      integral_pow, one_pow]
  rw [NormalCrossing.cube, volume_pi, Measure.restrict_pi_pi]
  simp only [signal, density, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← pow_mul, ← pow_add]
  rw [integral_fintype_prod_eq_prod (fun i : Fin (d + 2) => fun t : ℝ =>
    t ^ ((k i + 1) * j + 2 * r i))]
  simp [he, raw]

/-- An exact rational law for every crossing dimension, signal power
and prior order in the analytic family. -/
def crossing : Law where
  M := model k r
  m j := (raw k r 0)⁻¹ * raw k r j
  moment j := by
    let B := (model k r).basin 0
    have he (i : ℕ) : (∫ w : Fin B.d → ℝ, signal k w ^ i
        ∂priorMeasure B.φ B.W) = (raw k r i : ℝ) := by
      rw [B.prior_integral, raw_cast]
      rfl
    have hmass : B.mass = (raw k r 0 : ℝ) := by
      simpa only [pow_zero, integral_const, smul_eq_mul, mul_one, ← B.mass_eq_prior] using he 0
    rw [Rat.cast_mul, Rat.cast_inv, ← hmass, ← he]
    rfl

end Monomials

/-- Every strictly positive scaling retains the local loss geometry. -/
def shrink (M : Model) (c : ℚ) (hc : c ∈ Ioc (0 : ℚ) 1) : Model where
  d := M.d
  u w := (c : ℝ) * M.u w
  W := M.W
  w₀ := M.w₀
  φ := M.φ
  lam := M.lam
  m := M.m
  geometry := by
    have h0 : 0 < (c : ℝ) := by exact_mod_cast hc.1
    have h1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc.2
    refine ⟨analyticOnNhd_const.mul M.geometry.analytic, ?_, ?_, M.geometry.compact,
      M.geometry.semi, M.geometry.mem, by simp [M.geometry.zero]⟩
    · obtain ⟨w, hw⟩ := M.geometry.nontrivial
      exact ⟨w, mul_ne_zero h0.ne' hw⟩
    · intro w hw
      rw [abs_mul, abs_of_pos h0]
      exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans (M.geometry.bounded _ hw)
  prior := M.prior
  germ := M.germ
  scaling := by
    have h0 : 0 < (c : ℝ) := by exact_mod_cast hc.1
    have hp : 0 < (c : ℝ) ^ 2 := by positivity
    simpa only [mul_pow] using M.scaling.mul_unit' (u := fun _ => (c : ℝ) ^ 2)
      hp hp (fun _ _ => ⟨le_rfl, le_rfl⟩)

def Law.scale (D : Law) (c : ℚ) (hc : c ∈ Ioc (0 : ℚ) 1) : Law where
  M := shrink D.M c hc
  m j := c ^ j * D.m j
  moment j := by
    rw [Rat.cast_mul, Rat.cast_pow, D.moment]
    change _ = (D.M.basin 0).mass⁻¹ *
      ∫ w, ((c : ℝ) * D.M.u w) ^ j ∂priorMeasure D.M.φ D.M.W
    simp_rw [mul_pow, integral_const_mul]
    ring

theorem dyadic_sum : HasSum (fun i => (dyadicWeight i : ℝ)) 1 := by
  have he := (hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num)).mul_right (1/2)
  norm_num [dyadicWeight, pow_succ] at he ⊢
  exact he

variable (D : ℕ → Law)

/-- The universal library uses the original dyadic weights. -/
def library : Basin.Catalogue q Law.benchmark ℕ where
  model i := (D i).M.basin 0
  a i := dyadicWeight i
  β _ := 1
  calibrated i := (D i).calibrated
  temp _ := ⟨one_pos, le_rfl⟩
  positive i := Rat.cast_pos.mpr (dyadicWeight_pos i)
  budget := dyadic_sum.summable

/-- The likelihood ratio of the rational truncation against the fair
prefix probability. The omitted dyadic budget is not renormalized. -/
def truncation (N n : ℕ) (ω : ℕ → Bool) :=
  2 ^ n * ((univMixN (fun i => (D i).law) N).prob (Law.word ω n) : ℝ)

theorem exact_prefix (N n : ℕ) (ω : ℕ → Bool) :
    truncation D N n ω = ∑ i ∈ Finset.range N, (library D).entry sample i n ω := by
  simp only [truncation, univMixN, Rat.cast_sum, Rat.cast_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = (dyadicWeight i : ℝ) * ((D i).M.basin 0).ratio Law.benchmark 1 sample n ω
  rw [(D i).identity, mul_left_comm]

theorem dyadic_dominance {N i : ℕ} (hi : i < N) (n : ℕ) (ω : ℕ → Bool) :
    (library D).entry sample i n ω ≤ truncation D N n ω := by
  change (dyadicWeight i : ℝ) * ((D i).M.basin 0).ratio Law.benchmark 1 sample n ω ≤ _
  rw [(D i).identity, mul_left_comm, truncation]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  exact_mod_cast univMixN_dominates (fun i => (D i).law) hi (Law.word ω n)

/-- A single truncation works at every date on almost every stream.
This is absolute error on likelihood ratios, not a relative error bound. -/
theorem uniform_prefix :
    ∀ᵐ ω ∂P, TendstoUniformly (fun N n => truncation D N n ω)
      (fun n => (library D).total sample n ω) atTop := by
  have hp := (library D).portfolio iid
  filter_upwards [hp.summable, hp.uniform_tail, (library D).positive_entries iid] with ω hs ht hz
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  obtain ⟨s, hh⟩ := ht ε hε
  filter_upwards [tendsto_finset_range.eventually (eventually_ge_atTop s)] with N hN n
  rw [exact_prefix, Real.dist_eq, Basin.Catalogue.total,
    abs_of_nonneg (sub_nonneg.mpr ((hs n).sum_le_tsum _ (fun i _ => (hz i n).le)))]
  have he := (hs n).sum_add_tsum_compl (s := s)
  rw [← he]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg
    (show s ⊆ Finset.range N from hN) (f := fun i => (library D).entry sample i n ω)
      (fun i _ _ => (hz i n).le)
  exact lt_of_le_of_lt (sub_le_iff_le_add'.mpr (add_le_add_left hle _)) (hh n)

/-- Even a path-dependent truncation cannot rescue the competitors' total
ratio. No growth rate of the cutoff is needed. -/
theorem all_cutoffs :
    ∀ᵐ ω ∂P, ∀ N : ℕ → ℕ, Tendsto (fun n => truncation D (N n) n ω) atTop (𝓝 0) := by
  filter_upwards [(library D).vanishes iid, ((library D).portfolio iid).summable,
    (library D).positive_entries iid] with ω ht hs hp N
  refine squeeze_zero (fun n => ?_) (fun n => ?_) ht
  · rw [exact_prefix]
    exact Finset.sum_nonneg fun i _ => (hp i _).le
  · rw [exact_prefix]
    exact (hs n).sum_le_tsum _ fun i _ => (hp i n).le

namespace Law

variable (L : Law) {c : ℚ} (hc : c ∈ Ioc (0 : ℚ) 1)
local notation "Lc" => L.scale c hc

private theorem small_likelihood (s : BitStr) {w : Fin L.M.d → ℝ} (hw : w ∈ L.M.W) :
    ((1 + -((c : ℝ) / 2)) / 2) ^ s.length ≤ likelihood (Lc).M s w := by
  have h0 : 0 < (c : ℝ) := by exact_mod_cast hc.1
  have h1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc.2
  have hl : 0 ≤ (1 + -((c : ℝ) / 2)) / 2 := by linarith
  induction s with
  | nil => simp [likelihood]
  | cons b s ih =>
    rw [List.length_cons, pow_succ']
    change _ ≤ p (fun w => (c : ℝ) * L.M.u w) 0 w (true, b) * likelihood (Lc).M s w
    refine mul_le_mul ?_ ih (pow_nonneg hl _) (Signal.nonneg le_rfl
      ((Lc).M.geometry.bounded _ hw) _)
    have hy := L.M.geometry.bounded w hw
    have he := mul_le_mul_of_nonneg_left hy h0.le
    rw [mul_one, ← abs_of_pos h0, ← abs_mul] at he
    have he' := abs_le.mp he
    rw [abs_of_pos h0] at he'
    cases b <;> simp [p] <;> linarith

/-- For every data word, a sufficiently weak signal loses at most a
factor of two. All parameter integrals retain full prior normalization. -/
theorem small_ratio {n : ℕ} (hn : (n : ℝ) * c ≤ 1) (ω : ℕ → Bool) :
    1/2 ≤ ((Lc).M.basin 0).ratio benchmark 1 sample n ω := by
  let H := L.scale c hc
  let B := H.M.basin 0
  let ν := priorMeasure H.M.φ H.M.W
  let z := (1 + -((c : ℝ) / 2)) / 2
  have h1 : (c : ℝ) ≤ 1 := by exact_mod_cast hc.2
  have ht : 1/2 ≤ (2 : ℝ) ^ n * z ^ n := by
    rw [← mul_pow, show 2 * z = 1 + -((c : ℝ) / 2) by unfold z; ring]
    apply le_trans _ (one_add_mul_le_pow (by linarith) n)
    nlinarith
  have hm : ν.real univ = B.mass := B.mass_eq_prior.symm
  have he : ∀ᵐ w ∂ν, w ∈ H.M.W := ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (ae_restrict_mem H.M.geometry.compact.measurableSet)))
  let : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  have hle : (∫ _w, z ^ n ∂ν) ≤ ∫ w, likelihood H.M (word ω n) w ∂ν := by
    refine integral_mono_ae (integrable_const _) (B.integrable_prior
      (H.continuous _).continuousOn) ?_
    filter_upwards [he] with w hw
    simpa only [word, List.length_ofFn] using L.small_likelihood hc (word ω n) hw
  rw [integral_const, hm, smul_eq_mul] at hle
  have hx : z ^ n ≤ B.mass⁻¹ * ∫ w, likelihood H.M (word ω n) w ∂ν :=
    (le_inv_mul_iff₀ B.mass_pos).mpr hle
  rw [H.identity, show H.law.prob (word ω n) = compute H.m (word ω n) 0 from rfl, H.integral]
  simp only [pow_zero, one_mul]
  exact ht.trans (mul_le_mul_of_nonneg_left hx (by positivity))

end Law

/-- Every fixed nonempty truncation has the minimum exponent of its members. -/
theorem fixed :
    ∀ᵐ ω ∂P, ∀ (N : ℕ) (hN : (Finset.range N).Nonempty),
      Tendsto (fun n => -log (truncation D N n ω) / log n) atTop
        (𝓝 ((Finset.range N).inf' hN fun i => (D i).M.lam)) := by
  filter_upwards [(library D).finite_rate iid] with ω ht N hN
  have hx := (ht (Finset.range N) hN (fun i _ => (D i).fit)).neg
  rw [neg_neg] at hx
  refine hx.congr' (Eventually.of_forall fun n => ?_)
  simp only [exact_prefix, neg_div]

/-- A pathwise cost scale and posterior-share rate for an evidence
sequence Y. The nats lost relative to fair data diverge arbitrarily
slowly on the prescribed scale u. -/
structure Slow (u : ℕ → ℝ) (ω : ℕ → Bool) (Y : ℕ → ℝ) : Prop where
  positive : ∀ᶠ n in atTop, 0 < Y n
  diverges : Tendsto (fun n => -log (Y n)) atTop atTop
  small : Tendsto (fun n => -log (Y n) / u n) atTop (𝓝 0)
  sublog : Tendsto (fun n => -log (Y n) / log n) atTop (𝓝 0)
  rates : ∀ i, Tendsto (fun n => -log ((library D).entry sample i n ω / Y n) / log n)
    atTop (𝓝 (D i).M.lam)

namespace Law

variable (L : Law)

/-- In the ith model the signal is reduced by a rational factor depending
on a chosen budget of observations. -/
def libraryAt (H : ℕ → ℕ) (i : ℕ) :=
  L.scale ((H i + 1 : ℚ)⁻¹) ⟨by positivity, inv_le_one_of_one_le₀ (by simp)⟩

theorem local_type (H : ℕ → ℕ) (i : ℕ) :
    let B := (library (L.libraryAt H)).model i
    B.loss = (L.M.basin 0).loss ∧ B.lam = L.M.lam ∧ B.m = L.M.m := by
  refine ⟨?_, rfl, rfl⟩
  change ((L.libraryAt H i).M.basin 0).loss = _
  rw [Model.loss, Model.loss]

/-- Finite-horizon lower bound on every possible word. -/
theorem horizon (H : ℕ → ℕ) {N i n : ℕ} (hi : i < N) (hn : n ≤ H i) (ω : ℕ → Bool) :
    exp (-(((i : ℝ) + 2) * log 2)) ≤ truncation (L.libraryAt H) N n ω := by
  have hx : (n : ℝ) * (((H i + 1 : ℚ)⁻¹ : ℚ) : ℝ) ≤ 1 := by
    push_cast
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    exact le_trans (Nat.cast_le.mpr hn) (le_add_of_nonneg_right zero_le_one)
  have hy : 1 / 2 ≤ (((L.libraryAt H i).M.basin 0).ratio benchmark 1 sample n ω) :=
    L.small_ratio _ hx ω
  have he : exp (-(((i : ℝ) + 2) * log 2)) = (dyadicWeight i : ℝ) * (1/2) := by
    rw [exp_neg, show (i : ℝ) + 2 = ((i+2 : ℕ) : ℝ) by push_cast; ring,
      exp_nat_mul, exp_log (by norm_num : (0 : ℝ) < 2)]
    simp [dyadicWeight, one_div, pow_succ]
    ring
  rw [he]
  exact (mul_le_mul_of_nonneg_left hy (Rat.cast_pos.mpr (dyadicWeight_pos i)).le).trans
    (dyadic_dominance _ hi n ω)

end Law

private theorem small_code {u Y : ℕ → ℝ} {j : ℕ → ℕ} (hu : Tendsto u atTop atTop)
    (hj : ∀ᶠ n in atTop, (j n : ℝ) ≤ √(u n))
    (hl : ∀ᶠ n in atTop, exp (-(((j n : ℝ) + 2) * log 2)) ≤ Y n)
    (hv : Tendsto Y atTop (𝓝 0)) :
    Tendsto (fun n => -log (Y n) / u n) atTop (𝓝 0) := by
  have ht : Tendsto (fun n => (√(u n) + 2) * log 2 / u n) atTop (𝓝 0) := by
    have he := ((tendsto_sqrt_atTop.comp hu).inv_tendsto_atTop.add
      ((tendsto_const_nhds (x := 2)).div_atTop hu)).mul_const (log 2)
    rw [zero_add, zero_mul] at he
    refine he.congr (fun n => ?_)
    simp only [Pi.inv_apply, comp_apply, mul_div_right_comm, add_div, sqrt_div_self]
  refine squeeze_zero' ?_ ?_ ht
  · filter_upwards [hu.eventually_gt_atTop 0, hv.eventually (gt_mem_nhds one_pos),
      hl] with n hp hb he
    exact div_nonneg (neg_nonneg.mpr (log_nonpos ((exp_pos _).le.trans he) hb.le)) hp.le
  · filter_upwards [hu.eventually_gt_atTop 0, hj, hl] with n hp hj' he
    refine div_le_div_of_nonneg_right ?_ hp.le
    have hz := log_le_log (exp_pos _) he
    rw [log_exp] at hz
    exact (neg_le.mp hz).trans (mul_le_mul_of_nonneg_right
      (add_le_add_left hj' _) (log_pos (by norm_num : (1 : ℝ) < 2)).le)

private theorem slow_of_bounds {u Y : ℕ → ℝ} {j : ℕ → ℕ} {ω : ℕ → Bool}
    (hu : Tendsto u atTop atTop)
    (hj : ∀ᶠ n in atTop, (j n : ℝ) ≤ √(u n))
    (hj' : ∀ᶠ n in atTop, (j n : ℝ) ≤ √(log n))
    (hl : ∀ᶠ n in atTop, exp (-(((j n : ℝ) + 2) * log 2)) ≤ Y n)
    (hv : Tendsto Y atTop (𝓝 0))
    (hp : ∀ i n, 0 < (library D).entry sample i n ω)
    (hr : ∀ i, Tendsto (fun n => log ((library D).entry sample i n ω) / log n)
      atTop (𝓝 (-(D i).M.lam))) :
    Slow D u ω Y := by
  have ht := small_code Profile.log_top hj' hl hv
  have hy : ∀ᶠ n in atTop, 0 < Y n := hl.mono fun n hn => (exp_pos _).trans_le hn
  have he : Tendsto Y atTop (𝓝[>] 0) := tendsto_inf.mpr ⟨hv, tendsto_principal.mpr hy⟩
  refine ⟨hy, tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp he),
    small_code hu hj hl hv, ht, fun i => ?_⟩
  have h := (hr i).neg.sub ht
  rw [neg_neg, sub_zero] at h
  refine h.congr' ?_
  filter_upwards [hy] with n hn
  rw [log_div (hp i n).ne' hn.ne']
  ring

/-- For any divergent cost scale and divergent floor on the truncation
size, choose a *single* family of positive rational scalings. Every
fixed truncation still pays the original coefficient. Simultaneously
the full mixture and all sufficiently large growing truncations pay
arbitrarily slow divergent costs. The cutoffs can depend on the path. -/
theorem Law.slow (L : Law) {u : ℕ → ℝ} {s : ℕ → ℕ}
    (hu : Tendsto u atTop atTop) (hs : Tendsto s atTop atTop) :
    ∃ H : ℕ → ℕ, ∀ᵐ ω ∂P, let F := L.libraryAt H
      Slow F u ω (fun n => (library F).total sample n ω) ∧
      ∀ N : ℕ → ℕ, (∀ᶠ n in atTop, s n < N n) →
        Slow F u ω (fun n => truncation F (N n) n ω) := by
  let j (n : ℕ) := min (s n) (min ⌊√(u n)⌋₊ ⌊√(log n)⌋₊)
  have ht : Tendsto j atTop atTop := by
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hs.eventually_ge_atTop a,
      (tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp hu)).eventually_ge_atTop a,
      (tendsto_nat_floor_atTop.comp (tendsto_sqrt_atTop.comp
        Profile.log_top)).eventually_ge_atTop a]
      with n h₁ h₂ h₃ using le_min h₁ (le_min h₂ h₃)
  have hj (n : ℕ) : j n ≤ s n := min_le_left _ _
  have hju : ∀ᶠ n in atTop, (j n : ℝ) ≤ √(u n) :=
    Eventually.of_forall fun n => le_trans (Nat.cast_le.mpr
      ((min_le_right _ _).trans (min_le_left _ _))) (Nat.floor_le (sqrt_nonneg _))
  have hjl : ∀ᶠ n in atTop, (j n : ℝ) ≤ √(log n) :=
    Eventually.of_forall fun n => le_trans (Nat.cast_le.mpr
      ((min_le_right _ _).trans (min_le_right _ _))) (Nat.floor_le (sqrt_nonneg _))
  choose H hH using fun i => eventually_atTop.1 (ht.eventually_gt_atTop i)
  have he (n : ℕ) : n ≤ H (j n) := le_of_not_gt fun h => (lt_irrefl _) (hH _ _ h.le)
  refine ⟨H, ?_⟩
  let F := L.libraryAt H
  let C := library F
  filter_upwards [C.vanishes iid, all_cutoffs F, C.entry_rates iid, C.positive_entries iid,
    (C.portfolio iid).summable] with ω hv hc hr hp hsum
  have hh (n : ℕ) := L.horizon H (Nat.lt_succ_of_le (hj n)) (he n) ω
  have hrate (i : ℕ) := hr i ((F i).fit)
  refine ⟨slow_of_bounds F hu hju hjl ?_ hv hp hrate, fun N hN =>
    slow_of_bounds F hu hju hjl ?_ (hc N) hp hrate⟩
  · refine Eventually.of_forall fun n => (hh n).trans ?_
    rw [exact_prefix]
    exact (hsum n).sum_le_tsum _ fun i _ => (hp i n).le
  · filter_upwards [hN] with n hn
    exact L.horizon H ((hj n).trans_lt hn) (he n) ω

/-- The full or growing posterior loses every fixed finite subset, with
every polynomial bound strictly below that subset's smallest coefficient. -/
theorem Slow.escape {D : ℕ → Law} {u Y : ℕ → ℝ} {ω : ℕ → Bool} (h : Slow D u ω Y)
    (s : Finset ℕ) {a : ℝ} (ha : ∀ i ∈ s, a < (D i).M.lam) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ a *
      ∑ i ∈ s, (library D).entry sample i n ω / Y n) atTop (𝓝 0) := by
  suffices ∀ i ∈ s, Tendsto (fun n : ℕ =>
      (n : ℝ) ^ a * ((library D).entry sample i n ω / Y n)) atTop (𝓝 0) by
    simpa only [Finset.mul_sum, Finset.sum_const_zero] using tendsto_finsetSum s this
  intro i hi
  have ht := (h.rates i).neg
  simp only [neg_div, neg_neg] at ht
  have hx := Profile.log_top.atTop_mul_neg (show a + -(D i).M.lam < 0 by linarith [ha i hi])
    (ht.const_add a)
  refine squeeze_zero' ?_ ?_ (tendsto_exp_atBot.comp hx)
  · filter_upwards [h.positive] with n hn
    exact mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (div_nonneg (((library D).portfolio iid).entry i |>.nonneg _ _) hn.le)
  · filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hl hn
    simp only [comp_apply, mul_add, mul_div_cancel₀ _ hl.ne', exp_add,
      Real.rpow_def_of_pos (Nat.cast_pos.mpr hn : 0 < (n : ℝ))]
    refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
    exact Real.le_exp_log _

/-- Tabulate adjacent moments in a shrinking row. Updating n entries
only requires one row of n+1, shared by the whole calculation. -/
def table (m : ℕ → ℚ) : BitStr → ℕ → List ℚ
  | [], n => List.ofFn fun i : Fin n => m i
  | b :: s, n =>
    let v := table m s (n+1)
    List.zipWith (fun a c => a/2 + (if b then 1 else -1) * c/4) v v.tail

theorem table_eq (m : ℕ → ℚ) (s : BitStr) (n : ℕ) :
    table m s n = List.ofFn fun i : Fin n => compute m s i := by
  induction s generalizing n with
  | nil => rfl
  | cons b s ih =>
    rw [table, ih]
    apply List.ext_getElem
    · simp
    · intro i hi hi'
      simp only [List.getElem_zipWith, List.getElem_tail, List.getElem_ofFn, compute]

def evaluate (m : ℕ → ℚ) (w : BitStr) : ℚ := (table m w 1).headD 0

theorem evaluate_eq (m : ℕ → ℚ) (w : BitStr) :
    evaluate m w = compute m w 0 := by
  rw [evaluate, table_eq, List.ofFn_succ]
  rfl

variable {d : ℕ} (k r : Fin (d + 2) → ℕ) (H : ℕ → ℕ)

def moments (i j : ℕ) := ((H i + 1 : ℚ)⁻¹) ^ j *
  ((raw k r 0)⁻¹ * raw k r j)

/-- Executable rational code for the scaled crossing. No model-space
integrals are evaluated by this program. -/
def rationalCode (i : ℕ) : Semimeasure where
  prob := evaluate (moments k r H i)
  nonneg w := by
    rw [evaluate_eq]
    exact ((crossing k r).libraryAt H i).law.nonneg w
  empty_le_one := by
    rw [evaluate_eq]
    exact ((crossing k r).libraryAt H i).law.empty_le_one
  superadd w := by
    simp only [evaluate_eq]
    exact ((crossing k r).libraryAt H i).law.superadd w

theorem program (i : ℕ) :
    rationalCode k r H i = ((crossing k r).libraryAt H i).law := by
  have he : evaluate (moments k r H i) = fun w => compute (moments k r H i) w 0 :=
    funext (evaluate_eq _)
  unfold rationalCode
  congr

/-- The program is exactly the empirical likelihood truncation for the
singular family, including the countable prior's dyadic allocation. -/
theorem rationalCode_exact (N n : ℕ) (ω : ℕ → Bool) :
    2 ^ n * ((univMixN (rationalCode k r H) N).prob (Law.word ω n) : ℝ) =
      ∑ i ∈ Finset.range N, (library ((crossing k r).libraryAt H)).entry sample i n ω := by
  rw [show rationalCode k r H = _ from funext (program k r H)]
  exact exact_prefix ((crossing k r).libraryAt H) N n ω

open Sequential

theorem limited : Limited (past iid) P ((library D).total sample) (log 2) :=
  (library D).limited iid dyadic_sum.tsum_eq (log_nonneg (by norm_num)) (fun i => (D i).floor)

/-- One prior separates the cumulative predictive risk of every
individual model from that of the countable mixture. -/
theorem Law.slow_prediction (L : Law) {u : ℕ → ℝ} (hu : Tendsto u atTop atTop) :
    ∃ H : ℕ → ℕ, ∀ᵐ ω ∂P, let F := L.libraryAt H
      let D := risk (past iid) P ((library F).total sample)
      Tendsto (fun n => D n ω) atTop atTop ∧
      Tendsto (fun n => D n ω / u n) atTop (𝓝 0) ∧
      Tendsto (fun n => D n ω / log n) atTop (𝓝 0) ∧
      ∀ i, Tendsto (fun n => risk (past iid) P
        (((F i).M.basin 0).ratio benchmark 1 sample) n ω / log n) atTop (𝓝 L.M.lam) := by
  obtain ⟨H, hH⟩ := L.slow hu (s := id) tendsto_id
  let F := L.libraryAt H
  have ht (i : ℕ) := (F i).calibrated.risk_rate iid (F i).fit
    ⟨one_pos, le_rfl⟩ (log_nonneg (by norm_num)) (F i).floor
  refine ⟨H, ?_⟩
  filter_upwards [hH, (limited F).tracks, ae_all_iff.mpr ht] with ω hs h₁ h₂
  exact ⟨h₁.diverges.mp hs.1.diverges, h₁.transfer hu hs.1.small,
    h₁.transfer Profile.log_top hs.1.sublog, h₂⟩

end Rati.SLT.SingularPrior
