/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LogChart
import RatiSLT.Analytic.Moments

/-!
# All coefficients at the leading pole

Transfer the chart expansion through resolution. At order m all m
logarithmic coefficients are canonical. The first is the Watanabe
trace. The rest can see charts of strictly lower multiplicity at the
same RLCT. Bounds hold simultaneously on every ball of chartwise
Lipschitz functions, compact in the uniform topology. The off-chart
error is exponentially small in physical time.

The final formula concerns signed insertions in the original parameter
space. It gives coefficientwise invariance under changing the atlas.
-/

noncomputable section
namespace Rati.SLT.Phase.Radial

open Filter Topology MeasureTheory Real Set SingularLearningTheory Function LogPolynomial

variable {d : ℕ} {K φ : (Fin d → ℝ) → ℝ} {W : Set (Fin d → ℝ)}
  {R : ResolutionAtlas K φ W} {p M N : ℝ}

/-- Bounds on the entire chart. The field central limit theorem uses
the topology of uniform convergence, without any derivative terms. -/
structure Lip (R : ResolutionAtlas K φ W) (M : ℝ) (a : R.ChartFunctions) : Prop where
  nonneg : 0 ≤ M
  norm : ∀ α, ‖a α‖ ≤ M
  dist : ∀ α, ∀ u v : cube d (R.b α), |a α u - a α v| ≤ M * Dist.dist u v

namespace Lip

variable {a c : R.ChartFunctions}

theorem value (h : Lip R M a) (α) (u : cube d (R.b α)) : |a α u| ≤ M :=
  (norm_eq_abs _).symm.le.trans ((ContinuousMap.norm_coe_le_norm _ u).trans (h.norm α))

theorem mono (h : Lip R M a) (hle : M ≤ N) : Lip R N a :=
  ⟨h.nonneg.trans hle, fun α => (h.norm α).trans hle, fun α u v =>
    (h.dist α u v).trans (mul_le_mul_of_nonneg_right hle dist_nonneg)⟩

theorem bound (h : Lip R M a) : Bound R M a :=
  ⟨h.nonneg, h.norm, fun α u => (h.dist α u _).trans
    (mul_le_mul_of_nonneg_left (R.dist_primaryZero_le α u) h.nonneg)⟩

theorem one (R : ResolutionAtlas K φ W) : Lip R 1 1 := by
  refine ⟨zero_le_one, (one_bound R).norm, fun α u v => ?_⟩
  simp

theorem mul (ha : Lip R M a) (hc : Lip R N c) : Lip R (N*M+M*N) (a*c) where
  nonneg := add_nonneg (mul_nonneg hc.nonneg ha.nonneg) (mul_nonneg ha.nonneg hc.nonneg)
  norm := (ha.bound.mul hc.bound).norm
  dist α u v := by
    simp only [Pi.mul_apply, ContinuousMap.mul_apply, add_mul]
    refine (abs_sub_le _ (a α v * c α u) _).trans (add_le_add ?_ ?_)
    · rw [← sub_mul, abs_mul, mul_comm, mul_assoc]
      exact mul_le_mul (hc.value α u) (ha.dist α u v) (abs_nonneg _) hc.nonneg
    · rw [← mul_sub, abs_mul, mul_assoc]
      exact mul_le_mul (ha.value α v) (hc.dist α u v) (abs_nonneg _) ha.nonneg

theorem power (R : ResolutionAtlas K φ W) (M : ℝ) (j : ℕ) :
    ∃ N : ℝ, 0 ≤ N ∧ ∀ a, Lip R M a → Lip R N (a^j) := by
  induction j with
  | zero =>
    exact ⟨1, zero_le_one, fun _ _ => by rw [pow_zero]; exact one R⟩
  | succ j ih =>
    obtain ⟨N, hn, h⟩ := ih
    refine ⟨|M*N+N*M|, abs_nonneg _, fun a ha => ?_⟩
    rw [pow_succ]
    exact ((h a ha).mul ha).mono (le_abs_self _)

theorem weight (R : ResolutionAtlas K φ W) : ∃ M, Lip R M R.chartWeightCM := by
  choose L hL using R.exists_lipschitzOnWith_weight
  let M (α : R.ι) := ‖R.chartWeightCM α‖ + L α
  have hp (α) : 0 ≤ M α := by unfold M; positivity
  have hs (α) := Finset.single_le_sum (f := M) (fun j _ => hp j) (Finset.mem_univ α)
  refine ⟨∑ α, M α, Finset.sum_nonneg fun α _ => hp α, fun α => ?_, fun α u v => ?_⟩
  · exact (le_add_of_nonneg_right (NNReal.coe_nonneg (L α))).trans (hs α)
  rw [ResolutionAtlas.chartWeightCM_apply, ResolutionAtlas.chartWeightCM_apply, ← Real.dist_eq]
  exact ((hL α).dist_le_mul _ u.2 _ v.2).trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left (norm_nonneg _)).trans (hs α)) dist_nonneg)

private theorem compact_chart (X : Type*) [MetricSpace X] [CompactSpace X] (hm : 0 ≤ M) :
    IsCompact {f : C(X, ℝ) | ‖f‖ ≤ M ∧ ∀ u v, |f u - f v| ≤ M * Dist.dist u v} := by
  have hl {g : X → ℝ} (h : ∀ u v, |g u - g v| ≤ M * Dist.dist u v) :
      LipschitzWith ⟨M, hm⟩ g :=
    lipschitzWith_iff_dist_le_mul.mpr fun u v => by rw [Real.dist_eq]; exact h _ _
  refine ArzelaAscoli.isCompact_of_equicontinuous _ ?_
    (LipschitzWith.uniformEquicontinuous _ ⟨M, hm⟩ fun f => hl f.2.2).equicontinuous
  have he : ContinuousMap.toFun ''
        {f : C(X, ℝ) | ‖f‖ ≤ M ∧ ∀ u v, |f u - f v| ≤ M * Dist.dist u v} =
      {g : X → ℝ | (∀ u, |g u| ≤ M) ∧ ∀ u v, |g u - g v| ≤ M * Dist.dist u v} := by
    ext g
    constructor
    · rintro ⟨f, ⟨h, h'⟩, rfl⟩
      exact ⟨fun u => (ContinuousMap.norm_le _ hm).mp h u, h'⟩
    rintro ⟨h, h'⟩
    exact ⟨⟨g, (hl h').continuous⟩, ⟨(ContinuousMap.norm_le _ hm).mpr h, h'⟩, rfl⟩
  rw [he]
  refine IsCompact.of_isClosed_subset
    (isCompact_univ_pi fun _ : X => isCompact_Icc (a := -M) (b := M)) ?_ ?_
  · simp only [ofPred_and, ofPred_forall]
    exact (isClosed_iInter fun _ => isClosed_le (continuous_apply _).abs continuous_const).inter
      (isClosed_iInter fun u => isClosed_iInter fun v =>
        isClosed_le (show Continuous (fun f : X → ℝ => |f u - f v|) by fun_prop) continuous_const)
  exact fun _ h u _ => abs_le.mp (h.1 u)

/-- Compactness in the topology of the chart process. -/
theorem compact (R : ResolutionAtlas K φ W) (M : ℝ) :
    IsCompact {a : R.ChartFunctions | Lip R M a} := by
  by_cases hm : 0 ≤ M
  · convert isCompact_univ_pi (fun α : R.ι => compact_chart (cube d (R.b α)) hm) using 1
    ext a
    exact ⟨fun h α _ => ⟨h.norm α, h.dist α⟩, fun h =>
      ⟨hm, fun α => (h α (mem_univ _)).1, fun α => (h α (mem_univ _)).2⟩⟩
  rw [show {a : R.ChartFunctions | Lip R M a} = ∅ from
    eq_empty_of_forall_notMem fun _ h => hm h.nonneg]
  exact isCompact_empty

end Lip

variable (R)

/-- Time is s = log t and the exponential decay is factored out. -/
def lift (p s : ℝ) (a : R.ChartFunctions) :=
  exp ((R.rlct+p)*s) * ∑ α, R.chartRadialInsertion α 1 p (exp s) 0 (R.chartWeightCM α * a α)

private theorem lift_eq (p s : ℝ) (a : R.ChartFunctions) :
    lift R p s a = ∑ α, Cube.curve (R.k α) (R.h α) (R.b α) R.rlct p
      (fun u => (R.chartWeightCM * a) α (R.clamp α u)) s := by
  simp only [lift, Finset.mul_sum, Cube.curve, Cube.kernel,
    ResolutionAtlas.chartRadialInsertion, ContinuousMap.zero_apply, Pi.mul_apply,
    mul_zero, add_zero, mul_one]
  rfl

theorem scaled (p s : ℝ) (a : R.ChartFunctions) :
    lift R p s a / s^(R.mult-1) =
      sum R 1 p (exp s) 0 (R.chartWeightCM * a) := by
  rw [lift, sum, factor, log_exp, mul_comm (R.rlct + p), exp_mul, div_mul_eq_mul_div]
  rfl

variable {U : Type*} [TopologicalSpace U] [FirstCountableTopology U]

omit [FirstCountableTopology U] in
private theorem family {a : U → R.ChartFunctions} (hc : Continuous a) (ha : ∀ x, Lip R M (a x))
    (hm : 0 ≤ M) (α : R.ι) :
    Cube.Family (R.b α) M (R.primary α) (fun x u => a x α (R.clamp α u)) where
  nonneg := hm
  mark x := ((a x α).continuous.comp (R.continuous_clamp α)).continuousOn
  parameter u _ := by fun_prop
  norm x u _ := (ha x).value α _
  variation x u hu i _ := by
    refine ((ha x).dist α _ _).trans (mul_le_mul_of_nonneg_left ?_ hm)
    rw [R.clamp_of_mem hu, R.clamp_of_mem (Cube.freeze_mem (R.b_pos α) i hu),
      Subtype.dist_eq, dist_pi_le_iff (hu.1 i)]
    intro j
    by_cases hj : j = i
    · subst j
      simp [abs_of_nonneg (show 0 ≤ u i from hu.1 i)]
    simpa [hj] using (show 0 ≤ u i from hu.1 i)

/-- The entire leading-pole polynomial for a resolved atlas. A chart
of smaller multiplicity still affects lower coefficients. This estimate
is uniform in the family, even for a noncompact parameter space. -/
theorem log_expansion (hp : 0 ≤ p) {a : U → R.ChartFunctions} (hc : Continuous a)
    (hm : 0 ≤ M) (ha : ∀ x, Lip R M (a x)) :
    LogPolynomial.Expansion R.mult (fun s x => lift R p s (a x)) := by
  obtain ⟨N, hn⟩ := Lip.weight R
  have hN := hn.nonneg
  simp only [lift_eq]
  apply LogPolynomial.Expansion.sum
  intro α _
  exact Cube.expansion _ _ (R.active α) (R.b_pos α) hp
    (family R (continuous_const.mul hc) (fun x => hn.mul (ha x)) (by positivity) α)
    (R.rlct_le_chartRlct α) fun he => R.chartMult_le_mult he

/-- Descending log powers. Zero denotes the leading term. -/
def pole (p : ℝ) (j : ℕ) (a : R.ChartFunctions) :=
  if j < R.mult then coeff R.mult (fun s => lift R p s a) (R.mult-1-j) else 0

/-- The polynomial after dividing by the leading log power.
Its variable is 1 / log t. -/
def principalPart (p : ℝ) (a : R.ChartFunctions) (v : ℝ) :=
  ∑ j ∈ Finset.range R.mult, pole R p j a * v^j

theorem continuous_pole (hp : 0 ≤ p) (M : ℝ) (j : ℕ) :
    ContinuousOn (pole R p j) {a | Lip R M a} := by
  by_cases hm : 0 ≤ M
  · rw [continuousOn_iff_continuous_domRestrict]
    change Continuous (fun a : {a | Lip R M a} => pole R p j a)
    by_cases hj : j < R.mult
    · have h := (log_expansion R hp continuous_subtype_val hm
        (fun x : {a | Lip R M a} => x.2)).canonical.1 (R.mult-1-j) (by omega)
      simpa only [pole, ite_eq_left hj] using! h
    simp only [pole, ite_eq_right hj]
    exact continuous_const
  exact fun _ ha => (hm ha.nonneg).elim

theorem pole_bound (hp : 0 ≤ p) (M : ℝ) (j : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a, Lip R M a → |pole R p j a| ≤ C := by
  obtain ⟨C, hc⟩ := (Lip.compact R M).exists_bound_of_continuousOn (continuous_pole R hp M j)
  exact ⟨|C|, abs_nonneg _, fun a ha =>
    ((norm_eq_abs _).symm.le.trans (hc a ha)).trans (le_abs_self _)⟩

theorem primary (hp : 0 ≤ p) {a : R.ChartFunctions} (h : Lip R M a) :
    pole R p 0 a = Gamma (R.rlct+p) * projection R a := by
  have ht := (log_expansion R hp continuous_subtype_val h.nonneg
    (fun x : {a | Lip R M a} => x.2)).canonical.2.eval (fun _ => ⟨a, h⟩)
  let c := coeff R.mult (fun s => lift R p s a)
  have hm := R.mult_pos
  have hfit : Fits (R.mult-1+1) (fun s => lift R p s a) c := by
    rw [Nat.sub_add_cancel hm]
    exact ht
  rw [pole, ite_eq_left (show 0 < R.mult from hm), Nat.sub_zero]
  refine tendsto_nhds_unique hfit.leading ?_
  simp_rw [scaled]
  exact (tendsto_continuous R hp a).comp tendsto_exp_atTop

private theorem reflect (p : ℝ) (a : R.ChartFunctions) {s : ℝ} (hs : 0 < s) :
    principalPart R p a (1/s) =
      (∑ j ∈ Finset.range R.mult,
        coeff R.mult (fun r => lift R p r a) j * s^j) / s^(R.mult-1) := by
  rw [Finset.sum_div, ← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := Finset.mem_range.mp hj
  rw [pole, ite_eq_left hj', one_div, inv_pow, ← div_eq_mul_inv,
    div_eq_div_iff (by positivity) (by positivity), mul_assoc, ← pow_add,
    Nat.sub_add_cancel (by omega)]

/-- The full expansion has a power saving at physical time t,
uniformly over all the bounded Lipschitz marks. -/
theorem principal_rate (hp : 0 ≤ p) (hm : 0 ≤ M) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ a, Lip R M a →
      |sum R 1 p t 0 (R.chartWeightCM * a) - principalPart R p a (1/log t)| ≤ C / t^δ := by
  obtain ⟨δ, hd, C, hc, h⟩ := (log_expansion R hp continuous_subtype_val hm
    (fun x : {a | Lip R M a} => x.2)).canonical.2
  refine ⟨δ, hd, C, hc, ?_⟩
  filter_upwards [tendsto_log_atTop.eventually h, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with t ht ht' hs a ha
  have hh := ht ⟨a, ha⟩
  rw [exp_neg, mul_comm δ, exp_mul, exp_log (zero_lt_one.trans ht'), ← div_eq_mul_inv] at hh
  have he := scaled R p (log t) a
  rw [exp_log (zero_lt_one.trans ht')] at he
  rw [← he, reflect R p a (log_pos ht'), ← sub_div, abs_div, abs_of_pos (pow_pos (log_pos ht') _)]
  exact (div_le_self (abs_nonneg _) (one_le_pow₀ hs)).trans hh

end Rati.SLT.Phase.Radial

namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set SingularLearningTheory Function LogPolynomial Radial

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q) {p M D L : ℝ}

/-- A coefficient defined using only the original parameter space. -/
def momentPole (p : ℝ) (g : (Fin B.d → ℝ) → ℝ) (j : ℕ) :=
  if j < B.m then coeff B.m (fun s => B.moment p (exp s) g * s^(B.m-1))
    (B.m-1-j) else 0

variable {B}

namespace Atlas

variable (A : B.Atlas)

local notation "R" => A.R.toResolutionAtlas

/-- Uniform over the original insertions as well as the charts. -/
theorem moment_expansion (hp : 0 ≤ p) (hd : 0 ≤ D) (hl : 0 ≤ L) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ M g a, A.Mark p M D g a → Lip R L a →
        |B.moment p t g - principalPart R p a (1/log t)| ≤ C / t^δ := by
  obtain ⟨δ, hδ, C, hc, h⟩ := principal_rate R hp hl
  refine ⟨δ, hδ, 1+C, by positivity, ?_⟩
  filter_upwards [h, A.power_tail p D δ hd] with t ht ht' M g a hg ha
  rw [add_div]
  exact (abs_sub_le _ (Radial.sum R 1 p t 0 (A.R.chartWeightCM * a)) _).trans
    (add_le_add (ht' M g a hg) (ht a ha))

variable {A} {a : A.R.ChartFunctions} {g : (Fin B.d → ℝ) → ℝ}

/-- Pullback through any admissible resolution gives exactly the
same coefficients, including the signed subleading terms. -/
theorem Mark.pole_eq (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D)
    (ha : Lip R L a) (j : ℕ) : pole R p j a = B.momentPole p g j := by
  let F (s : ℝ) := B.moment p (exp s) g * s^(A.R.mult-1)
  let c := coeff A.R.mult (fun s => Radial.lift R p s a)
  have hfit : Fits A.R.mult (fun s => Radial.lift R p s a) c :=
    (log_expansion R hp continuous_subtype_val ha.nonneg
      (fun x : {a | Lip R L a} => x.2)).canonical.2.eval (fun _ => ⟨a, ha⟩)
  have he : Tendsto (fun s => F s - Radial.lift R p s a) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (isLittleO_pow_exp_atTop (n := A.R.mult-1)).tendsto_div_nhds_zero
    filter_upwards [tendsto_exp_atTop.eventually (A.power_tail p D 1 hd),
      eventually_gt_atTop 0] with s hs hs'
    have hb := hs M g a h
    rw [rpow_one, ← scaled] at hb
    have hs'' : 0 < s^(A.R.mult-1) := by positivity
    have ht := mul_le_mul_of_nonneg_right hb hs''.le
    rw [← abs_of_pos hs'', ← abs_mul, sub_mul, abs_of_pos hs'',
      div_mul_cancel₀ _ hs''.ne', div_mul_eq_mul_div, one_mul] at ht
    rw [Real.norm_eq_abs]
    exact ht
  have hf : Fits A.R.mult F c := by
    have ht := he.add hfit
    rw [add_zero] at ht
    exact ht.congr fun s => sub_add_sub_cancel _ _ _
  rw [momentPole, pole, ← A.exponents.2]
  split
  · exact (hf.coeff_eq _ (by omega)).symm
  rfl

/-- The leading trace is the zeroth member of the intrinsic expansion. -/
theorem Mark.leading (h : A.Mark p M D g a) (hp : 0 ≤ p) (hd : 0 ≤ D)
    (ha : Lip R L a) :
    B.momentPole p g 0 = Gamma (B.lam+p) * projection R a := by
  rw [← h.pole_eq hp hd ha, primary R hp ha, A.exponents.1]

end Atlas

/-- Expansion of unmarked evidence in the original coordinates.
The same coefficients also occur in empirical normalization. -/
theorem population_expansion (B : Basin q) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      |B.population t / laplaceScale B.lam B.m t -
        ∑ j ∈ Finset.range B.m, B.momentPole 0 1 j * (1/log t)^j| ≤ C / t^δ := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨δ, hδ, C, hc, h⟩ := A.moment_expansion le_rfl zero_le_one zero_le_one
  refine ⟨δ, hδ, C, hc, ?_⟩
  filter_upwards [h] with t ht
  have he : B.moment 0 t 1 = B.population t / laplaceScale B.lam B.m t := by
    rw [moment, B.population_eq, B.prior_integral]
    simp only [Pi.one_apply, one_mul, rpow_zero, mul_one, div_eq_inv_mul]
  have hl := Lip.one A.R.toResolutionAtlas
  simpa only [he, principalPart, A.exponents.2, A.unit.pole_eq le_rfl zero_le_one hl] using
    ht 1 1 1 A.unit hl

theorem momentPole_zero (B : Basin q) : B.momentPole 0 1 0 = B.amplitude := by
  obtain ⟨A⟩ := B.has_atlas
  rw [A.unit.leading le_rfl zero_le_one (Lip.one _), add_zero, A.amplitude_eq]

end Rati.SLT.Phase.Basin
