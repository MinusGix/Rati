/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Detection
import RatiSLTExamples.ValueBias

/-!
# Sign symmetry and sharp crossing fluctuations

On the value–bias models of arbitrary dimension and coordinate powers,
one odd effective power cancels the WBIC correction by an exact
reflection. If all powers are even the quotient has the same signed
limit on every face of every resolution. The variance then attains
the realizable Gamma-ratio bound. This dichotomy persists even with
an additional positive loss on the observed support.

The distinction can be invisible to both the RLCT and pole order.
A pair with the same type exhibits the second crossing scale by
itself, with no reference fluctuation. When the linear responses
agree, the first random shift can instead be a signed chi-square
at the third scale.
-/

noncomputable section
namespace Rati.SLT

open Phase Basin Basin.Atlas Filter MeasureTheory ProbabilityTheory Real Set
open SingularLearningTheory Topology

namespace Signal

theorem at_support {p : Observation → Prop} (h : ∀ᵐ x ∂q, p x) (b : Bool) :
    p (true, b) := by
  apply ae_iff_of_countable.mp h
  rw [q, Measure.map_apply (measurable_of_countable _) (measurableSet_singleton _)]
  cases b <;> simp [fair]

variable {M : Model} {c : ℝ} (A : (M.basin c).Atlas)

theorem Model.exp_ratio {w : Fin M.d → ℝ} (hw : w ∈ M.W) (c : ℝ) (b : Bool) :
    exp (-logDensityRatio (M.basin c).p (M.basin c).w₀ (true, b) w) =
      1 + if b then M.u w / 2 else -(M.u w / 2) := by
  have h := abs_le.mp (M.geometry.bounded w hw)
  change exp (-logDensityRatio (p M.u c) M.w₀ (true, b) w) = _
  rw [ratio M.geometry.zero, neg_neg, exp_log]
  split <;> linarith

theorem Model.ratio_bound (M : Model) (c : ℝ) : (M.basin c).RatioBound := by
  intro w hw
  refine ⟨Integrable.of_finite, ?_⟩
  rw [integral_q, Model.exp_ratio (M := M) hw, Model.exp_ratio (M := M) hw]
  norm_num
  linarith

private theorem face_factor (α : A.R.ι) (u : cube (M.basin c).d (A.R.b α)) (b : Bool) :
    logDensityRatio (M.basin c).p (M.basin c).w₀ (true, b) (A.R.g α u) =
      A.R.chartMonomial α u * A.L.a α (true, b) u :=
  at_support (A.L.factor α) b u

private theorem face_sum (α : A.R.ι) (u : cube (M.basin c).d (A.R.b α)) :
    A.L.a α (true, true) u + A.L.a α (true, false) u = 2 * A.R.chartMonomial α u := by
  have ht := A.L.mean α u
  rw [integral_q] at ht
  change _ = A.R.chartMonomial α u at ht
  linarith

private theorem exact_remainder {z s t : ℝ} (hp : 0 < z) (hs : s + t = 2 * z)
    (he : exp (-(z * s)) + exp (-(z * t)) = 2) :
    Likelihood.remainder z s + Likelihood.remainder z t = 2 := by
  rw [Likelihood.remainder, Likelihood.remainder, ← add_div, div_eq_iff (by positivity : z^2 ≠ 0)]
  linear_combination he + z * hs

private theorem face_remainder (α : A.R.ι) (u : cube (M.basin c).d (A.R.b α))
    (hp : 0 < A.R.chartMonomial α u) :
    Likelihood.remainder (A.R.chartMonomial α u) (A.L.a α (true, true) u) +
    Likelihood.remainder (A.R.chartMonomial α u) (A.L.a α (true, false) u) = 2 := by
  apply exact_remainder hp (face_sum A α u)
  rw [← face_factor A, ← face_factor A, Model.exp_ratio (M := M) (A.R.g_mapsTo α u.2),
    Model.exp_ratio (M := M) (A.R.g_mapsTo α u.2)]
  norm_num
  ring

/-- At every zero of a resolved half-monomial the two possible
quotients have opposite sign and exact magnitude √2. -/
theorem face_square (α : A.R.ι) (v : cube (M.basin c).d (A.R.b α))
    (hv : A.R.chartMonomial α v = 0) :
    A.L.a α (true, true) v ^ 2 = 2 := by
  obtain ⟨u, hu, ht⟩ := cube_approach (A.R.b_pos α) v
  let z := fun n => A.R.chartMonomial α (u n)
  have hz : Tendsto z atTop (𝓝 0) := hv ▸ ((A.R.chartMonomial α).continuous.tendsto v).comp ht
  have hp : ∀ n, 0 < z n := fun n =>
    Finset.prod_pos (s := Finset.univ) fun j _ => pow_pos (hu n j) (A.R.k α j)
  have ha (b : Bool) := Likelihood.limit hz hp
    (((A.L.a α (true, b)).continuous.tendsto v).comp ht)
  have he := tendsto_nhds_unique ((ha true).add (ha false))
    ((tendsto_const_nhds (x := (2:ℝ))).congr fun n => (face_remainder A α _ (hp n)).symm)
  have hh := face_sum A α v
  rw [hv, mul_zero] at hh
  rw [eq_neg_of_add_eq_zero_right hh, neg_sq] at he
  linarith

theorem face_value (h : ∀ w ∈ M.W, 0 ≤ M.u w)
    (α : A.R.ι) (v : cube (M.basin c).d (A.R.b α)) (hv : A.R.chartMonomial α v = 0) :
    A.innovation (true, true) α v = √2 := by
  have hn : A.L.a α (true, true) v ≤ 0 := by
    obtain ⟨u, hu, ht⟩ := cube_approach (A.R.b_pos α) v
    refine le_of_tendsto (((A.L.a α (true, true)).continuous.tendsto v).comp ht)
      (Eventually.of_forall fun n => ?_)
    have hp : 0 < A.R.chartMonomial α (u n) :=
      Finset.prod_pos (s := Finset.univ) fun j _ => pow_pos (hu n j) (A.R.k α j)
    apply nonpos_of_mul_nonpos_right _ hp
    rw [Function.comp_apply, ← face_factor]
    change logDensityRatio (p M.u c) M.w₀ (true, true) _ ≤ 0
    erw [ratio M.geometry.zero, ite_eq_left rfl]
    exact neg_nonpos.mpr (log_nonneg (le_add_of_nonneg_right (div_nonneg
      (h _ (A.R.g_mapsTo α (u n).2)) (by norm_num))))
  rw [innovation, ContinuousMap.sub_apply, hv, zero_sub, ← abs_of_nonpos hn,
    ← sqrt_sq_eq_abs, face_square A α v hv]

open Phase.Radial

/-- The absolute signal on the low-loss region survives at order √ε
for *every* such model, including those with zero WBIC fluctuation. -/
theorem absolute_signal :
    Tendsto (fun ε => (M.basin c).sublevelMean |(M.basin c).centeredLog (true, true)| ε / √ε)
      (𝓝[>] 0) (𝓝 (M.lam / (M.lam + 1/2) * √2)) := by
  obtain ⟨A⟩ := (M.basin c).has_atlas
  obtain ⟨N, D, hd, h⟩ := at_support A.mark_ae true
  have ht := h.absolute.sublevel_mean (by norm_num) hd
  have he (α : A.R.ι) (v : Fin (M.basin c).d → ℝ) :
      |A.innovation (true, true)| α (A.R.primaryZero α v) =
        (√2 • (1 : A.R.ChartFunctions)) α (A.R.primaryZero α v) := by
    have hv : A.R.chartMonomial α (A.R.primaryZero α v) = 0 :=
      A.R.monomial_primaryZero_eq_zero α v
    simp only [Pi.abs_apply, ContinuousMap.abs_apply, innovation, ContinuousMap.sub_apply,
      hv, zero_sub, abs_neg, Pi.smul_apply, Pi.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    rw [← sqrt_sq_eq_abs, face_square A α _ hv]
  have hT : projection A.R.toResolutionAtlas |A.innovation (true, true)| =
      projection A.R.toResolutionAtlas (√2 • (1 : A.R.ChartFunctions)) :=
    le_antisymm (projection_mono _ fun α v => (he α v).le)
      (projection_mono _ fun α v => (he α v).ge)
  rw [hT, map_smul, smul_eq_mul, mul_div_cancel_right₀ _ A.mass_pos.ne'] at ht
  simp only [sqrt_eq_rpow] at ht ⊢
  exact ht

/-- Every nonnegative analytic signal gives the same signed influence
at a fixed RLCT. The prior may vanish on the optimum. -/
theorem influence_positive (h : ∀ w ∈ M.W, 0 ≤ M.u w) :
    A.influence (true, true) = gain M.lam * √2 := by
  have he (α : A.R.ι) (v : Fin (M.basin c).d → ℝ) :
      A.innovation (true, true) α (A.R.primaryZero α v) =
        (√2 • (1 : A.R.ChartFunctions)) α (A.R.primaryZero α v) := by
    simpa only [Pi.smul_apply, Pi.one_apply, ContinuousMap.smul_apply,
        ContinuousMap.one_apply, smul_eq_mul, mul_one] using
      face_value A h α _ (A.R.monomial_primaryZero_eq_zero α v)
  have hp := A.mass_pos
  have he' : projection A.R.toResolutionAtlas (A.innovation (true, true)) =
      projection A.R.toResolutionAtlas (√2 • (1 : A.R.ChartFunctions)) :=
    le_antisymm (projection_mono _ fun α v => (he α v).le)
      (projection_mono _ fun α v => (he α v).ge)
  rw [influence, correction_formula, he', map_smul, smul_eq_mul]
  change gain M.lam / _ * _ = _
  field_simp

theorem influence_negative (h : ∀ w ∈ M.W, 0 ≤ M.u w) :
    A.influence (true, false) = -(gain M.lam * √2) := by
  have hm := A.mean_influence
  rw [integral_q, influence_positive A h] at hm
  linarith

theorem sharp_variance (h : ∀ w ∈ M.W, 0 ≤ M.u w) :
    Var[A.influence; q] = gain M.lam ^ 2 * 2 := by
  rw [variance_of_integral_eq_zero A.measurable_influence.aemeasurable A.mean_influence,
    integral_q, influence_positive A h, influence_negative A h, neg_sq, mul_pow,
    sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

/-- Any sign-reversing parameter symmetry suffices. It need not
exchange the two outcomes outside the support of the sampling law. -/
theorem sign_symmetry (T : (Fin M.d → ℝ) → Fin M.d → ℝ)
    (ht : MeasurePreserving T) (hw : T ⁻¹' M.W = M.W)
    (hφ : ∀ w ∈ M.W, M.φ (T w) = M.φ w) (hu : ∀ w ∈ M.W, M.u (T w) = -M.u w) :
    A.influence =ᵐ[q] 0 := by
  let B := M.basin c
  let S (b : Bool) (w : Fin M.d → ℝ) := if b then T w else w
  let K := excessLoss q (p M.u c) M.w₀
  have hk (w) (h : w ∈ M.W) : K (T w) = K w := by
    have hh : T w ∈ M.W := show w ∈ T ⁻¹' M.W from hw.symm ▸ h
    unfold K
    rw [excess M.geometry.zero (M.geometry.subset hh),
      excess M.geometry.zero (M.geometry.subset h), hu w h, neg_div (2:ℝ) (M.u w), neg_sq]
  have ho : B.Orbit S := by
    constructor
    · intro b
      cases b
      · exact MeasurePreserving.id _
      · exact B.prior_preserving (T := T) ht hw hφ
    · intro b
      filter_upwards [B.prior_mem] with w h
      cases b
      · rfl
      · exact hk w h
  apply ho.cancellation A
  filter_upwards [ae_first] with x hx
  refine ⟨0, ?_⟩
  obtain ⟨a, b⟩ := x
  change a = true at hx
  subst a
  suffices hh : ∀ w : Fin M.d → ℝ, w ∈ M.W →
      |∑ i, B.centeredLog (true, b) (S i w)| ≤ 0 * K w from B.prior_mem.mono hh
  intro w h
  have he : K w = logDensityRatio (p M.u c) M.w₀ (true, true) w / 2 +
      logDensityRatio (p M.u c) M.w₀ (true, false) w / 2 := integral_q _
  rw [Fintype.sum_bool, zero_mul, abs_nonpos_iff]
  change K (T w) - logDensityRatio (p M.u c) M.w₀ (true, b) (T w) +
      (K w - logDensityRatio (p M.u c) M.w₀ (true, b) w) = 0
  rw [hk w h, he]
  cases b <;> simp only [ratio M.geometry.zero, hu w h, ite_true, Bool.false_eq_true, ite_false,
      neg_div, neg_neg] <;> ring

namespace Reentry

/-- Sign of a vote in favor of b. -/
def vote (b : Bool) (x : Observation) : ℝ := if x.2 = b then 1 else -1

def balance (b : Bool) (n : ℕ) (ω : ℕ → Bool) :=
  ∑ i ∈ Finset.range n, vote b (sample i ω)

theorem balance_flip (b : Bool) (n : ℕ) (ω : ℕ → Bool) :
    balance (!b) n ω = -balance b n ω := by
  rw [balance, balance, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  unfold vote
  cases b <;> cases (sample i ω).2 <;> norm_num

theorem vote_mean (b : Bool) : ∫ x, vote b x ∂q = 0 := by
  rw [integral_q]
  cases b <;> norm_num [vote]

theorem vote_clt (b : Bool) :
    TendstoInDistribution (fun (n : ℕ) ω => (√n)⁻¹ * balance b n ω) atTop id (fun _ => P)
      (gaussianReal 0 1) := by
  have hv : Var[vote b; q] = 1 := by
    rw [variance_of_integral_eq_zero (measurable_of_countable _).aemeasurable
      (vote_mean b), integral_q]
    cases b <;> norm_num [vote]
  simpa only [vote_mean, hv, mul_zero, sub_zero, toNNReal_one, balance] using
    centered_clt (measurable_of_countable _) (Signal.memLp (vote b) 2) iid

end Reentry

open Reentry

/-- The sampled chart field has only one direction. This holds
even off the exceptional divisor, at every horizon. -/
theorem single_direction (b : Bool) :
    A.innovation (true, b) = vote true (true, b) • A.innovation (true, true) := by
  cases b
  · simp only [vote, Bool.false_eq_true, ite_false, neg_smul, one_smul]
    funext α
    ext u
    simp only [innovation, Pi.neg_apply, ContinuousMap.neg_apply, ContinuousMap.sub_apply]
    linarith [face_sum A α u]
  simp [vote]

theorem field_line (n : ℕ) (ω : ℕ → Bool) :
    A.field sample (n, ω) = ((√n)⁻¹ * Reentry.balance true n ω) •
      A.innovation (true, true) := by
  rw [field_eq, Reentry.balance, mul_smul, Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => single_direction A (ω i)

private theorem variance_signal :
    Var[A.influence; q] = A.influence (true, true) ^ 2 := by
  have h := A.mean_influence
  rw [integral_q] at h
  have hh : A.influence (true, false) = -A.influence (true, true) := by linarith
  rw [variance_of_integral_eq_zero A.measurable_influence.aemeasurable A.mean_influence,
    integral_q, hh]
  ring

/-- Saturation of the trace bound for every analytic signed signal.
The linear influence may be zero, but the quadratic response never is. -/
theorem quadratic_coefficient :
    A.pair.val (true, true) (true, true) = M.lam - 2 * Var[A.influence; q] := by
  have he (α : A.R.ι) (v : Fin (M.basin c).d → ℝ) :
      (A.innovation (true, true) ^ 2) α (A.R.primaryZero α v) =
        ((2:ℝ) • (1 : A.R.ChartFunctions)) α (A.R.primaryZero α v) := by
    have hv : A.R.chartMonomial α (A.R.primaryZero α v) = 0 :=
      A.R.monomial_primaryZero_eq_zero α v
    simp only [Pi.pow_apply, ContinuousMap.pow_apply, innovation, ContinuousMap.sub_apply,
      hv, zero_sub, neg_sq, Pi.smul_apply, Pi.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one]
    exact face_square A α _ hv
  have hT : projection A.R.toResolutionAtlas (A.innovation (true, true) ^ 2) =
      projection A.R.toResolutionAtlas ((2:ℝ) • (1 : A.R.ChartFunctions)) :=
    le_antisymm (projection_mono _ fun α v => (he α v).le)
      (projection_mono _ fun α v => (he α v).ge)
  rw [A.pair_self, varianceForm, A.radialSquare_eq, hT, map_smul,
    smul_eq_mul, mul_div_cancel_right₀ _ A.mass_pos.ne', variance_signal]
  change M.lam / 2 * 2 - 2 * A.influence (true, true) ^ 2 = _
  ring

theorem coefficient_pos : 0 < M.lam - 2 * Var[A.influence; q] := by
  have h : Var[A.influence; q] < M.lam / 2 :=
    (A.variance_realizable (M.ratio_bound c)).1.trans_lt
      (A.variance_realizable (M.ratio_bound c)).2
  linarith

/-- An exact kernel on the supported observations, fully determined
by the linear variance and learning coefficient. -/
theorem pair_signal (a b : Bool) :
    A.pair.val (true, a) (true, b) =
      vote true (true, a) * vote true (true, b) * (M.lam - 2 * Var[A.influence; q]) := by
  change A.covarianceForm (A.innovation (true, a)) (A.innovation (true, b)) = _
  rw [single_direction A a, single_direction A b, A.covarianceForm.map_smul, smul_apply,
    map_smul, smul_eq_mul, smul_eq_mul, ← quadratic_coefficient A, mul_assoc]
  rfl

theorem trace_signal : A.pair.trace = M.lam - 2 * Var[A.influence; q] := by
  rw [PairKernel.trace, integral_q, pair_signal, pair_signal]
  norm_num [vote]

theorem quadratic_signal (n : ℕ) (ω : ℕ → Bool) :
    A.quadraticScore sample (n, ω) =
      (M.lam - 2 * Var[A.influence; q]) * ((√n)⁻¹ * Reentry.balance true n ω) ^ 2 := by
  rw [quadraticScore, ← A.covarianceForm_self, field_line, A.covarianceForm.map_smul,
    smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← quadratic_coefficient A]
  change _ * (_ * A.pair.val (true, true) (true, true)) = _
  ring

/-- The nondegenerate chi-squared fluctuation, without a sign
or parity hypothesis and with any prior satisfying the signal conditions. -/
theorem quadratic_law :
    TendstoInDistribution (fun n ω => A.quadraticScore sample (n, ω)) atTop
      (fun z => (M.lam - 2 * Var[A.influence; q]) * z^2) (fun _ => P) (gaussianReal 0 1) := by
  exact ((vote_clt true).continuous_comp
    (g := fun z => (M.lam - 2 * Var[A.influence; q]) * z^2) (by fun_prop)).congr
    (fun n => .of_forall fun ω => (quadratic_signal A n ω).symm) .rfl

/-- If the linear coefficients match, the same random sign balance
determines the whole quadratic displacement. No monomial form or
symmetry of either prior is required. -/
theorem signal_crossing {N : Model} {a : ℝ} (F : (N.basin a).Atlas)
    (ha : a < c) (he : A.influence =ᵐ[q] F.influence)
    {s : ℕ × (ℕ → Bool) → ℝ}
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1))
    (hm : ∀ n, AEMeasurable (fun ω => s (n, ω)) P) :
    let B := M.basin c
    let C := N.basin a
    (∀ᶠ x in inProbability P, Diagram.Global (B.sampleDiagram C sample x) (s x)
      (B.empiricalRoot C sample s x)) ∧
    TendstoInDistribution (fun n ω => B.fineMove C sample s (n, ω))
      atTop (fun z => (M.lam - N.lam) * z^2) (fun _ => P) (gaussianReal 0 1) := by
  intro B C
  have hc : B.Contest C sample P := by
    refine ⟨iid, ?_, Integrable.of_finite, Integrable.of_finite, Signal.memLp _ _⟩
    dsimp only [B, C]
    rw [Model.loss, Model.loss]
    exact add_lt_add_right ha _
  obtain ⟨u, hu⟩ := global_switch iid hc.left hc.right hc.gap
  refine ⟨?_, ?_⟩
  · filter_upwards [hu, (hs.effective horizon).eventually_ge_atTop u] with x hx hu
    exact hx _ hu
  have ht := hc.pair_move A F hs he
  have hQ (n : ℕ) (ω : ℕ → Bool) :
      A.quadraticScore sample (n, ω) - F.quadraticScore sample (n, ω) =
      (M.lam - N.lam) * ((√n)⁻¹ * Reentry.balance true n ω) ^ 2 := by
    rw [quadratic_signal A, quadratic_signal F, variance_congr he]
    ring
  have hV : TendstoInDistribution
      (fun n ω => A.quadraticScore sample (n, ω) - F.quadraticScore sample (n, ω))
      atTop (fun z => (M.lam - N.lam) * z^2) (fun _ => P) (gaussianReal 0 1) :=
    ((vote_clt true).continuous_comp (g := fun z => (M.lam - N.lam) * z^2)
      (by fun_prop)).congr (fun n => .of_forall fun ω => (hQ n ω).symm) .rfl
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hV
    (tendsto_inProbability_iff.mp ht) (fun n => hc.measurable_fineMove (hm n))

/-- Every analytic signal has a nontrivial quadratic kernel on two
independent observations, even when the linear influence vanishes. -/
theorem pair_nonzero : ¬ Function.uncurry A.pair.val =ᵐ[q.prod q] 0 := by
  intro h
  have hh := at_support (Measure.ae_ae_of_ae_prod h) true
  have hz : A.pair.val (true, true) (true, true) = 0 := at_support hh true
  rw [quadratic_coefficient A] at hz
  exact (coefficient_pos A).ne' hz

end Signal

namespace NormalCrossing.Monomial

open Signal

variable {d : ℕ} (k r : Fin (d + 2) → ℕ) {c : ℝ} (A : ((model k r).basin c).Atlas)

theorem nonnegative_signal (h : ∀ i, Even (k i + 1)) (w : Fin (d + 2) → ℝ) :
    0 ≤ signal k w := Finset.prod_nonneg fun i _ => (h i).pow_nonneg (w i)

theorem odd_cancellation {i : Fin (d + 2)} (hi : Odd (k i + 1)) :
    A.influence =ᵐ[q] 0 := by
  let e (j) : ℝ := if j = i then -1 else 1
  have he (j) : |e j| = 1 := by by_cases h : j = i <;> simp [e, h]
  have hp : Symmetry (fun _ => 1) e := by
    refine ⟨he, Finset.prod_eq_one fun j _ => ?_⟩
    change (e j)^2 = 1
    rw [← sq_abs, he, one_pow]
  have hs : signal k e = -1 := by
    rw [signal, Finset.prod_eq_single i]
    · simp only [e, ite_true, hi.neg_pow, one_pow]
    · intro j _ hj
      simp only [e, hj, ite_false, one_pow]
    · simp
  let T (w : Fin (d + 2) → ℝ) := e * w
  have hm : T ⁻¹' NormalCrossing.cube d = NormalCrossing.cube d := Set.ext (hp.mem)
  have hd (w : Fin (d + 2) → ℝ) : density r (T w) = density r w := by
    unfold T
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [Pi.mul_apply, mul_pow, ← sq_abs (e j), he, one_pow, one_mul]
  have hu (w : Fin (d + 2) → ℝ) : signal k (T w) = -signal k w := by
    unfold T
    rw [signal_mul, hs, neg_one_mul]
  exact sign_symmetry A T hp.preserves hm (fun w _ => hd w) (fun w _ => hu w)

/-- Exact variance dichotomy. The parity test here is specific to
this observation map and its full reflection symmetry. -/
theorem variance_formula :
    Var[A.influence; q] = if ∀ i, Even (k i + 1) then gain (lam k r) ^ 2 * 2 else 0 := by
  split
  next h => exact sharp_variance A fun w _ => nonnegative_signal k h w
  next h =>
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact A.zero_iff.mpr (odd_cancellation k r A hi)

theorem wbic_variance_zero_iff : Var[A.influence; q] = 0 ↔ ∃ i, Odd (k i + 1) := by
  rw [variance_formula]
  split
  next h =>
    have hh := gain_pos (lam_pos k r)
    exact iff_of_false (by positivity) (by rintro ⟨i, hi⟩; exact Nat.not_even_iff_odd.mpr hi (h i))
  next h =>
    push Not at h
    exact iff_of_true rfl h

/-- A change at a noncritical coordinate preserves every leading
pole contributor. It can change the Gaussian fluctuation. -/
theorem linearize_noncritical {i : Fin (d + 2)} (hi : i ∉ critical k r) :
    lam (Function.update k i 0) r = lam k r ∧
      critical (Function.update k i 0) r = critical k r := by
  let k' := Function.update k i 0
  have he (j : Fin (d + 2)) (hj : j ≠ i) : exponent k' r j = exponent k r j := by
    simp only [exponent, k', Function.update_of_ne hj]
  have hm (j : Fin (d + 2)) : exponent k r j ≤ exponent k' r j := by
    by_cases h : j = i
    · subst j
      unfold exponent
      apply div_le_div_of_nonneg_left (by positivity) (by positivity)
      simp [k']
    exact (he j h).ge
  have ht : lam k' r = lam k r := by
    apply le_antisymm
    · obtain ⟨j, hj⟩ := critical_nonempty k r
      exact (lam_le k' r j).trans_eq ((he j (fun h => hi (h ▸ hj))).trans
        ((mem_critical _ _).mp hj))
    obtain ⟨j, hj⟩ := critical_nonempty k' r
    exact ((lam_le k r j).trans (hm j)).trans_eq ((mem_critical _ _).mp hj)
  refine ⟨ht, Finset.ext fun j => ?_⟩
  rw [mem_critical, mem_critical, ht]
  constructor
  · intro h
    exact (lam_le k r j).antisymm' ((hm j).trans_eq h)
  · intro h
    have hj : j ≠ i := fun hh => hi (hh ▸ (mem_critical k r).mpr h)
    exact (he j hj).trans h

/-- The variance change occurs in otherwise identical singularity
types, with the full weighted prior unchanged. -/
theorem same_type_separation (hk : ∀ j, Even (k j + 1))
    {i : Fin (d + 2)} (hi : i ∉ critical k r)
    (F : ((model (Function.update k i 0) r).basin c).Atlas) :
    (model (Function.update k i 0) r).lam = (model k r).lam ∧
    (model (Function.update k i 0) r).m = (model k r).m ∧
    Var[A.influence; q] = gain (lam k r) ^ 2 * 2 ∧
    0 < Var[A.influence; q] ∧ Var[F.influence; q] = 0 := by
  obtain ⟨hl, he⟩ := linearize_noncritical k r hi
  have hv : Var[F.influence; q] = 0 :=
    (wbic_variance_zero_iff _ _ F).mpr ⟨i, by simp⟩
  rw [variance_formula, ite_eq_left hk]
  have hp := gain_pos (lam_pos k r)
  exact ⟨hl, congrArg Finset.card he, rfl, by positivity, hv⟩

variable {b : ℕ × (ℕ → Bool) → ℝ}

/-- An even-power basin and its linearized partner have an exact
tie of all displayed log terms. Each still wins half the time in
the limit under inverse-amplitude prior weights. -/
theorem balanced_pair (hk : ∀ j, Even (k j + 1))
    {i : Fin (d + 2)} (hi : i ∉ critical k r) (c : ℝ)
    (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hp : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 < b (n, ω)) :
    let B := (model k r).basin c
    let C := (model (Function.update k i 0) r).basin c
    Tendsto (fun n => P.real {ω |
      B.energy (b (n, ω)) sample (n, ω) + log B.amplitude <
      C.energy (b (n, ω)) sample (n, ω) + log C.amplitude}) atTop (𝓝 (1/2)) := by
  intro B C
  obtain ⟨L⟩ := B.has_atlas
  obtain ⟨F⟩ := C.has_atlas
  obtain ⟨hl, he, _, hv, hz⟩ := same_type_separation k r L hk hi F
  apply L.tie_half F iid hb hm hp _ hl.symm he.symm
  · intro h
    exact hv.ne' ((variance_congr h).trans hz)
  filter_upwards [ae_first] with x hx
  obtain ⟨a, z⟩ := x
  change a = true at hx
  subst a
  have h (M : Model) : (M.basin c).reference (true, z) = log (exp (-c) / 2) :=
    congrArg log (Signal.reference M.geometry.zero c z)
  exact (h _).trans (h _).symm

/-- These references have a deterministic loss gap, so the first
displacement vanishes on every sample. -/
theorem no_fit_noise (M N : Model) (c a : ℝ) (x : ℕ × (ℕ → Bool)) :
    (M.basin c).fitNoise (N.basin a) sample x = 0 := by
  obtain ⟨n, ω⟩ := x
  rcases n.eq_zero_or_pos with rfl|hn
  · simp [fitNoise]
  have hs (M : Model) (c : ℝ) : (M.basin c).fit sample (n, ω) = log 2 + c :=
    sample_loss M.geometry.zero c hn ω
  rw [fitNoise, hs, hs, Model.loss, Model.loss, sub_self, mul_zero]

/-- A genuine random temperature threshold with only the smaller of
the two Gaussian shifts. The left basin may have an arbitrary even
power profile, the right basin any sign symmetry, and both can be
strictly misspecified. -/
theorem singular_crossing (hk : ∀ j, Even (k j + 1))
    {e : ℕ} (l s : Fin (e + 2) → ℕ) {i : Fin (e + 2)} (hi : Odd (l i + 1))
    {a c : ℝ} (ha : a < c)
    (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    let B := (model k r).basin c
    let C := (model l s).basin a
    (∀ᶠ x in inProbability P, Crossing.Switch (B.balance C sample b 0 x) (b x)) ∧
    0 < gain (lam k r) ^ 2 * 2 ∧
    TendstoInDistribution
      (fun n ω => (n * (c - a) * (B.switchingPower C sample b 0 (n, ω) - b (n, ω))) /
        (2 * √(b (n, ω)))) atTop id (fun _ => P)
      (gaussianReal 0 (gain (lam k r) ^ 2 * 2).toNNReal) := by
  intro B C
  have hl : B.loss - C.loss = c - a := by
    dsimp only [B, C]
    rw [Model.loss, Model.loss, add_sub_add_left_eq_sub]
  have h : B.Contest C sample P :=
    ⟨iid, sub_pos.mp (hl.symm ▸ sub_pos.mpr ha : 0 < B.loss - C.loss),
      Integrable.of_finite, Integrable.of_finite, Signal.memLp _ _⟩
  have hz : Tight P (fun x => (0 : ℝ) / (b x * √x.1)) :=
    Tight.of_tendsto_zero (by simp only [zero_div]; exact tendsto_const_nhds)
  have hp := gain_pos (lam_pos k r)
  refine ⟨(h.locate (η := 0) hb hz).switch, by positivity, ?_⟩
  obtain ⟨L⟩ := B.has_atlas
  obtain ⟨F⟩ := C.has_atlas
  have hv : Var[fun x => L.influence x - F.influence x; q] = gain (lam k r) ^ 2 * 2 := by
    have he : (fun x => L.influence x - F.influence x) =ᵐ[q] L.influence := by
      filter_upwards [odd_cancellation l s F hi] with x hx
      change F.influence x = 0 at hx
      rw [hx, sub_zero]
    rw [variance_congr he]
    exact sharp_variance L fun w _ => nonnegative_signal k hk w
  have ht := h.crossing_clt L F (η := 0) hb hz hm (fun _ => aemeasurable_const) 0 1
  have hf : ∀ x, B.fitNoise C sample x = 0 := no_fit_noise _ _ _ _
  simpa only [zero_mul, zero_add, one_mul, hv, fine, displacement, hf, mul_zero, Pi.zero_apply,
    sub_zero, hl] using ht

/-! ## Both noise scales with misspecified reference distributions -/

variable {δ γ : Bool → ℝ}

/-- On this two-point support a centered score is determined by its
value on the positive outcome. -/
def coefficient := if ∀ i, Even (k i + 1) then gain (lam k r) * √2 else 0

theorem coefficient_eq : A.influence (true, true) = coefficient k r := by
  unfold coefficient
  split
  next h => exact influence_positive A fun w _ => nonnegative_signal k h w
  next h =>
    push Not at h
    exact at_support (A.zero_iff.mp ((wbic_variance_zero_iff k r A).mpr h)) true

/-- Dependence of the misspecification cost on the observation can
alter the reference fluctuations while leaving the influence intact. -/
theorem biased_coefficient (hδ : ∀ z, 0 < δ z) (L : ((model k r).biased hδ).Atlas) :
    L.influence (true, true) = coefficient k r ∧
    L.influence (true, false) = -coefficient k r := by
  obtain ⟨F⟩ := ((model k r).basin 1).has_atlas
  have he : L.influence =ᵐ[q] F.influence := by
    apply (L.population_iff F).mp
    exact ae_of_all q fun x => by
      have ht (M : Model) (t : ℝ) :
          (M.biased hδ).populationScore t x = (M.basin 1).populationScore t x := by
        simp only [populationScore, centeredLog, population, Model.biased, Model.basin,
          conditional_excess hδ, conditional_ratio hδ]
        rfl
      simp only [ht, sub_self]
      exact tendsto_const_nhds
  have ht := (at_support he true).trans (coefficient_eq k r F)
  have hm := L.mean_influence
  rw [integral_q, ht] at hm
  exact ⟨ht, by linarith⟩

private theorem two_point_var (f : Observation → ℝ) :
    Var[f; q] = ((f (true, true) - f (true, false)) / 2)^2 := by
  rw [variance_eq_sub (Signal.memLp f 2), integral_q, integral_q, Pi.pow_apply, Pi.pow_apply]
  ring

/-- Reference and singular shifts need not be independent. Here
their joint law is supported on a line of explicitly computable
slope. All four sign-dependent offsets can be strictly positive. -/
theorem biased_crossing {e : ℕ} (l s : Fin (e + 2) → ℕ)
    (hδ : ∀ z, 0 < δ z) (hγ : ∀ z, 0 < γ z)
    (hg : γ true + γ false < δ true + δ false)
    (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (u v : ℝ) :
    let B := (model k r).biased hδ
    let C := (model l s).biased hγ
    let y := ((γ true - δ true) - (γ false - δ false)) / 2
    let a := coefficient k r - coefficient l s
    TendstoInDistribution
      (fun n ω => u * B.coarse C sample b 0 (n, ω) + v * B.fine C sample b 0 (n, ω))
      atTop id (fun _ => P) (gaussianReal 0 ((u * y + v * a)^2).toNNReal) := by
  intro B C y a
  have h : B.Contest C sample P := by
    refine ⟨iid, ?_, Integrable.of_finite, Integrable.of_finite, Signal.memLp _ _⟩
    dsimp only [B, C]
    rw [Model.biased_loss, Model.biased_loss]
    linarith
  obtain ⟨L⟩ := B.has_atlas
  obtain ⟨F⟩ := C.has_atlas
  have hz : Tight P (fun x => (0 : ℝ) / (b x * √x.1)) :=
    Tight.of_tendsto_zero (by simp only [zero_div]; exact tendsto_const_nhds)
  have hv : Var[fun x => u * B.contrast C x + v * (L.influence x - F.influence x); q] =
      (u * y + v * a)^2 := by
    rw [two_point_var, (biased_coefficient k r hδ L).1, (biased_coefficient k r hδ L).2,
      (biased_coefficient l s hγ F).1, (biased_coefficient l s hγ F).2]
    simp only [contrast, B, C, Pi.sub_apply, Model.biased_reference, y, a]
    ring
  have ht := h.crossing_clt L F (η := 0) hb hz hm (fun _ => aemeasurable_const) u v
  rwa [hv] at ht

/-- Here the fitted and population predictions coincide identically,
including the entire deterministic temperature correction. -/
theorem fitted_exact (M N : Model) (c a : ℝ) (s : ℕ × (ℕ → Bool) → ℝ)
    {n : ℕ} (hn : 0 < n) (ω : ℕ → Bool) :
    (M.basin c).fittedRoot (N.basin a) sample s (n, ω) =
      (M.basin c).populationRoot (N.basin a) (s (n, ω)) := by
  have h (M : Model) (c : ℝ) :
      (M.basin c).fitted sample (n, ω) = (M.basin c).profileEnergy := by
    have he : (M.basin c).fit sample (n, ω) = log 2 + c :=
      sample_loss M.geometry.zero c hn ω
    funext t
    rw [fitted, he, Model.loss, sub_self, mul_zero, add_zero]
  rw [fittedRoot, populationRoot, fittedDiagram, diagram, h, h]

/-- Neither the fit nor the linear score moves the root. The first
random displacement is a signed chi-square with an explicit multiplier.
The direction depends only on the two learning coefficients. -/
theorem quadratic_crossing {i : Fin (d + 2)} (hi : Odd (k i + 1))
    {e : ℕ} (l t : Fin (e + 2) → ℕ) {j : Fin (e + 2)} (hj : Odd (l j + 1))
    {a c : ℝ} (ha : a < c) {s : ℕ × (ℕ → Bool) → ℝ}
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1))
    (hm : ∀ n, AEMeasurable (fun ω => s (n, ω)) P) :
    let B := (model k r).basin c
    let C := (model l t).basin a
    (∀ᶠ x in inProbability P, Diagram.Global (B.sampleDiagram C sample x) (s x)
      (B.empiricalRoot C sample s x)) ∧
    TendstoInDistribution (fun n ω => B.fineMove C sample s (n, ω))
      atTop (fun z => (lam k r - lam l t) * z^2) (fun _ => P) (gaussianReal 0 1) := by
  intro B C
  obtain ⟨E⟩ := B.has_atlas
  obtain ⟨F⟩ := C.has_atlas
  exact signal_crossing E F ha
    ((odd_cancellation k r E hi).trans (odd_cancellation l t F hj).symm) hs hm

/-- A genuine quadratic tie-breaker between normalized singular models.
The same posterior experiment using the same coordinate twice ties exactly
at all temperatures. Using separate coordinates gives a fair asymptotic
race even after an adaptive temperature choice. -/
theorem independent_half {i : Fin (d + 2)} (hi : Odd (k i + 1))
    (hc : 0 ≤ c) {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Z : ℕ → Ω → Observation × Observation} (hiid : IsIIDSample (q.prod q) Z ν)
    {u : ℕ × Ω → ℝ} (hu : ResponseWindow (inProbability ν) u)
    (hm : ∀ n, AEMeasurable (fun ω => u (n, ω)) ν) :
    let B := (model k r).basin c
    let D := Copies.first B
    let E := Copies.second B
    (∀ w ∈ B.W, ((∀ x, 0 ≤ D.p w x) ∧ ∑ x, D.p w x = 1) ∧
      ((∀ x, 0 ≤ E.p w x) ∧ ∑ x, E.p w x = 1)) ∧
    D.PopulationTie E ∧ Tendsto (fun n => ν.real {ω | D.energy (u (n, ω)) Z (n, ω) <
      E.energy (u (n, ω)) Z (n, ω)}) atTop (𝓝 (1 / 2)) := by
  intro B D E
  obtain ⟨L⟩ := B.has_atlas
  exact ⟨Copies.statistical B fun w hw =>
    ⟨Signal.nonneg hc ((model k r).geometry.bounded w hw), normalized _ _ _⟩,
    Copies.tied B, Copies.wins_half L (odd_cancellation k r L hi) (pair_nonzero L) hiid hu hm⟩

open Panel Rati.Learning

/-- The number of reports needed by a hidden observer is decided
by parity, even with arbitrary noise and unequal fixed priors. A
change away from the critical coordinates can square this budget. -/
theorem panel_window (c : ℝ) (a : Bool → ℝ)
    {Y : Type*} [Fintype Y] {K : Channel Bool Y ℝ} (hK : K false ≠ K true)
    {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω} [IsProbabilityMeasure ν]
    {Z : ℕ → Ω → Observation × Observation} (hiid : IsIIDSample (q.prod q) Z ν)
    {u : ℕ × Ω → ℝ} (hu : ResponseWindow (inProbability ν) u)
    (hm : ∀ n, AEMeasurable (fun ω => u (n, ω)) ν) (N : ℕ → ℕ) :
    let B := (model k r).basin c
    let E := Balanced.tied a hiid hm (Copies.population B)
    let v (n : ℕ) := tvDist (observations (E.report K) N n)
      (observations (fixed ν (fun _ => Balanced.baseline a K)) N n)
    let l : ℕ := if ∀ i, Even (k i + 1) then 1 else 2
    (Tendsto v atTop (𝓝 0) ↔
      Tendsto (fun x => N x.1 * u x ^ l) (inProbability ν) (𝓝 0)) ∧
    (Tendsto v atTop (𝓝 1) ↔
      Tendsto (fun x => N x.1 * u x ^ l) (inProbability ν) atTop) := by
  intro B E v l
  obtain ⟨F⟩ := B.has_atlas
  refine Copies.window F a hK hiid hu hm (k := l) ?_ N
  unfold l
  split
  · next he =>
    refine .inl ⟨rfl, fun eq => ?_⟩
    obtain ⟨i, hi⟩ := (wbic_variance_zero_iff k r F).mp (F.zero_iff.mpr eq)
    exact Nat.not_even_iff_odd.mpr hi (he i)
  · next he =>
    push Not at he
    obtain ⟨i, hi⟩ := he
    exact .inr ⟨rfl, odd_cancellation k r F hi, pair_nonzero F⟩

end NormalCrossing.Monomial
end Rati.SLT
