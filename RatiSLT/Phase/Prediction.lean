/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Sequential
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen

/-!
# Cumulative conditional log loss from empirical evidence

A normalized nonnegative test process whose one-step log losses are
bounded above can have arbitrarily large gains. On this one-sided
domain a second-derivative comparison controls the conditional mgf by
the conditional loss itself. The resulting two test processes give
time-uniform error bounds, and identify cumulative predictive risk
on every divergent scale simultaneously.

For ordinary likelihoods, the predictable term is the next-observation
KL loss. For subprobabilities it includes the cost of missing mass.
-/

noncomputable section
namespace Rati.SLT.Phase.Sequential

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {ℱ : Filtration ℕ m} {M : ℕ → Ω → ℝ} {L t : ℝ}

/-- Unit initial wealth and one-sided protection against bankruptcy.
There is no upper bound on the multiplicative gains. -/
structure Limited (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (L : ℝ) : Prop
    extends Capital ℱ P M where
  bound : 0 ≤ L
  unit : ∀ ω, M 0 ω = 1
  step : ∀ n, ∀ᵐ ω ∂P, exp (-L) * M n ω ≤ M (n + 1) ω

/-- Log evidence gain during the next observation. -/
def gain (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) := log (M (n + 1) ω) - log (M n ω)

/-- Cumulative conditional loss of the successive predictions. -/
def risk (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, -(P[gain M i | ℱ i] ω)

/-- Arbitrarily small relative error up to a fixed additive cost. -/
structure Tracks (F D : ℕ → ℝ) : Prop where
  nonneg : ∀ n, 0 ≤ D n
  errors : ∀ ε : ℝ, 0 < ε → ∃ b ≥ (0 : ℝ), ∀ n, |F n - D n| ≤ ε * D n + b

namespace Tracks

variable {F D : ℕ → ℝ} (h : Tracks F D)
include h

theorem diverges : Tendsto F atTop atTop ↔ Tendsto D atTop atTop := by
  obtain ⟨b, _, hb⟩ := h.errors (1/2) (by norm_num)
  constructor
  · intro ht
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [ht.eventually_ge_atTop (2*x+b)] with n hn
    linarith [(abs_le.mp (hb n)).2, h.nonneg n]
  · intro ht
    refine tendsto_atTop.2 fun x => ?_
    filter_upwards [ht.eventually_ge_atTop (2*(x+b))] with n hn
    linarith [(abs_le.mp (hb n)).1]

theorem equivalent (ht : Tendsto F atTop atTop) :
    Tendsto (fun n => D n / F n) atTop (𝓝 1) := by
  have hd := h.diverges.mp ht
  have he : Tendsto (fun n => F n / D n) atTop (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨b, _, hb⟩ := h.errors (ε/2) (by positivity)
    have hu := (tendsto_const_nhds (x := b)).div_atTop hd
    filter_upwards [hd.eventually_gt_atTop 0, hu.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))] with n hn hl
    rw [Real.dist_eq, div_sub_one hn.ne', abs_div, abs_of_pos hn, div_lt_iff₀ hn]
    linarith [(div_lt_iff₀ hn).mp hl, hb n]
  simpa only [inv_div, inv_one, Pi.inv_def] using he.inv₀ one_ne_zero

/-- One path event works for all diverging reference scales, even those
chosen after seeing the sample. The limiting coefficient may be zero. -/
theorem transfer {u : ℕ → ℝ} {r : ℝ} (hu : Tendsto u atTop atTop)
    (hf : Tendsto (fun n => F n / u n) atTop (𝓝 r)) :
    Tendsto (fun n => D n / u n) atTop (𝓝 r) := by
  let K := 2 * (|r| + 2)
  have hp : 0 < K := by unfold K; positivity
  obtain ⟨b, _, hb⟩ := h.errors (1/2) (by norm_num)
  have hK : ∀ᶠ n in atTop, D n / u n ≤ K := by
    filter_upwards [hf.eventually (gt_mem_nhds (show r < |r|+1 by linarith [le_abs_self r])),
      hu.eventually_gt_atTop b, hu.eventually_gt_atTop 0] with n he hm hn
    rw [div_le_iff₀ hn]
    dsimp [K]
    linarith [(div_lt_iff₀ hn).mp he, (abs_le.mp (hb n)).1]
  have hx : Tendsto (fun n => (F n - D n) / u n) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.mpr fun ε hε => ?_
    obtain ⟨c, _, hc⟩ := h.errors (ε / 2 / K) (by positivity)
    have ht := (tendsto_const_nhds (x := c)).div_atTop hu
    filter_upwards [hu.eventually_gt_atTop 0, hK, ht.eventually
      (gt_mem_nhds (show (0 : ℝ) < ε/2 by positivity))] with n hn he hv
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn]
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right (hc n) hn.le) ?_
    rw [add_div, mul_div_assoc]
    have ht' := mul_le_mul_of_nonneg_left he (show 0 ≤ ε / 2 / K by positivity)
    rw [div_mul_cancel₀ _ hp.ne'] at ht'
    linarith
  simpa only [sub_div, Pi.sub_apply, sub_sub_cancel, sub_zero] using hf.sub hx

end Tracks

namespace Limited

def charge (L t : ℝ) := t^2 * exp (2*L)

private theorem tangent (hL : 0 ≤ L) (ht : |t| ≤ 1) {y : ℝ} (hy : -L ≤ y) :
    exp (t * y) ≤ (1 - charge L t) + (t - charge L t) * y + charge L t * exp y := by
  let c := charge L t
  let f (x : ℝ) := c * exp x - exp (t*x)
  let F (x : ℝ) := c * exp x - exp (t*x) * t
  have he (x : ℝ) : HasDerivAt (fun x => exp (t*x)) (exp (t*x)*t) x := by
    simpa using ((hasDerivAt_id' x).const_mul t).exp
  have hf (x) : HasDerivAt f (F x) x := ((hasDerivAt_exp x).const_mul c).sub (he x)
  have hd : deriv f = F := funext fun x => (hf x).deriv
  have hf' : Differentiable ℝ f := fun x => (hf x).differentiableAt
  have hc : ConvexOn ℝ (Ici (-L)) f := by
    refine convexOn_of_deriv2_nonneg (convex_Ici _) hf'.continuous.continuousOn
      hf'.differentiableOn ?_ ?_
    · rw [hd]
      unfold F
      fun_prop
    intro x hx
    have ha : -L ≤ x := interior_subset hx
    have hb : t*x ≤ 2*L + x := by
      obtain ⟨ht₁, ht₂⟩ := abs_le.mp ht
      nlinarith [mul_nonneg (sub_nonneg.mpr ht₂) (show 0 ≤ L+x by linarith)]
    rw [iterate_succ_apply', iterate_one, hd]
    have hder : HasDerivAt F (c * exp x - exp (t*x) * t * t) x :=
      ((hasDerivAt_exp x).const_mul c).sub ((he x).mul_const _)
    rw [hder.deriv, sub_nonneg]
    have h := mul_le_mul_of_nonneg_left (exp_le_exp.mpr hb) (sq_nonneg t)
    rw [exp_add] at h
    dsimp [c, charge]
    linarith
  have h₀ : (0 : ℝ) ∈ Ici (-L) := neg_nonpos.mpr hL
  have hs : f 0 + F 0 * y ≤ f y := by
    rcases lt_trichotomy 0 y with h | rfl | h
    · have hh := hc.le_slope_of_hasDerivAt h₀ hy h (hf 0)
      rw [slope_def_field, sub_zero, le_div_iff₀ h] at hh
      linarith
    · simp
    · have hh := hc.slope_le_of_hasDerivAt hy h₀ h (hf 0)
      rw [slope_def_field, div_le_iff₀ (sub_pos.mpr h)] at hh
      linarith
  simp only [f, F, mul_zero, exp_zero, mul_one, one_mul, c] at hs
  linarith

variable (h : Limited ℱ P M L)
include h

omit [IsProbabilityMeasure P] in
theorem lower (n : ℕ) : ∀ᵐ ω ∂P, exp (-((n : ℝ) * L)) ≤ M n ω := by
  induction n with
  | zero => simp [h.unit]
  | succ n ih =>
    filter_upwards [ih, h.step n] with ω hn hs
    rw [Nat.cast_succ, add_mul, one_mul, add_comm, neg_add, exp_add]
    exact (mul_le_mul_of_nonneg_left hn (exp_pos _).le).trans hs

omit [IsProbabilityMeasure P] in
theorem positive (n : ℕ) : ∀ᵐ ω ∂P, 0 < M n ω :=
  (h.lower n).mono fun _ hx => (exp_pos _).trans_le hx

omit [IsProbabilityMeasure P] in
theorem gain_floor (n : ℕ) : ∀ᵐ ω ∂P, -L ≤ gain M n ω := by
  filter_upwards [h.positive n, h.step n] with ω hn hs
  have ht := log_le_log (mul_pos (exp_pos _) hn) hs
  rw [log_mul (exp_pos _).ne' hn.ne', log_exp] at ht
  exact le_sub_iff_add_le.mpr ht

omit [IsProbabilityMeasure P] in
theorem exp_gain (n : ℕ) : ∀ᵐ ω ∂P, exp (gain M n ω) = M (n + 1) ω / M n ω := by
  filter_upwards [h.positive n, h.positive (n + 1)] with ω hn hn'
  rw [gain, exp_sub, exp_log hn', exp_log hn]

omit [IsProbabilityMeasure P] in
theorem gain_measurable (n : ℕ) : Measurable (gain M n) :=
  (((h.safe.stronglyMeasurable _).mono (ℱ.le _)).measurable.log).sub
    (((h.safe.stronglyMeasurable _).mono (ℱ.le _)).measurable.log)

omit [IsProbabilityMeasure P] in
theorem exp_integrable (n : ℕ) : Integrable (fun ω => exp (gain M n ω)) P := by
  refine ((h.safe.integrable (n + 1)).div_const (exp (-((n : ℝ) * L)))).mono_nonneg
    (h.gain_measurable n).exp.aestronglyMeasurable (.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [h.exp_gain n, h.lower n] with ω he hl
  rw [he]
  exact div_le_div_of_nonneg_left (h.nonneg _ _) (exp_pos _) hl

theorem gain_integrable (n : ℕ) : Integrable (gain M n) P :=
  integrable_of_le_of_le (h.gain_measurable n).aestronglyMeasurable (h.gain_floor n)
    (.of_forall fun _ => (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
    (integrable_const _) (h.exp_integrable n)

omit [IsProbabilityMeasure P] in
theorem exp_bound (n : ℕ) :
    ∀ᵐ ω ∂P, P[fun z => exp (gain M n z) | ℱ n] ω ≤ 1 := by
  let g (ω : Ω) := exp (gain M n ω)
  have he : M n * g =ᵐ[P] M (n + 1) := by
    filter_upwards [h.exp_gain n, h.positive n] with ω ht hp
    rw [Pi.mul_apply, show g ω = _ from ht, mul_div_cancel₀ _ hp.ne']
  have hi := (h.safe.integrable _).congr he.symm
  have hx := condExp_mul_of_stronglyMeasurable_left (h.safe.stronglyMeasurable n) hi
    (h.exp_integrable n)
  filter_upwards [hx, condExp_congr_ae (m := ℱ n) he, h.safe.condExp_ae_le
    (Nat.le_succ n), h.positive n] with ω h₁ h₂ h₃ h₄
  apply le_of_mul_le_mul_left _ h₄
  rw [mul_one, ← Pi.mul_apply, ← h₁, h₂]
  exact h₃

theorem conditional (n : ℕ) :
    ∀ᵐ ω ∂P, -P[gain M n | ℱ n] ω ∈ Icc (0 : ℝ) L := by
  have hz := condExp_mono (m := ℱ n) (integrable_const (-L)) (h.gain_integrable n)
    (h.gain_floor n)
  have h1 : Integrable (fun _ : Ω => (1 : ℝ)) P := integrable_const _
  have ht := condExp_mono (m := ℱ n) ((h.gain_integrable n).add h1) (h.exp_integrable n)
    (.of_forall fun _ => add_one_le_exp _)
  have hd := condExp_add (h.gain_integrable n) h1 (ℱ n)
  rw [condExp_const (ℱ.le _)] at hz hd
  filter_upwards [hz, ht, hd, h.exp_bound n] with ω h₁ h₂ h₃ h₄
  rw [h₃, Pi.add_apply] at h₂
  exact ⟨by linarith, by linarith⟩

theorem risk_bounds (n : ℕ) : ∀ᵐ ω ∂P, risk ℱ P M n ω ∈ Icc (0 : ℝ) (n * L) := by
  filter_upwards [ae_all_iff.mpr h.conditional] with ω hω
  refine ⟨Finset.sum_nonneg fun i _ => (hω i).1, ?_⟩
  simpa [risk] using Finset.sum_le_sum (s := Finset.range n) fun i _ => (hω i).2

omit h [IsProbabilityMeasure P] in
theorem risk_adapted : StronglyAdapted ℱ (risk ℱ P M) := by
  intro n
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  exact (stronglyMeasurable_condExp.mono (ℱ.mono (Finset.mem_range.mp hi).le)).neg

private theorem conditional_mgf (n : ℕ) (ht : |t| ≤ 1) :
    Integrable (fun z => exp (t * gain M n z)) P ∧
    ∀ᵐ ω ∂P, P[fun z => exp (t * gain M n z) | ℱ n] ω ≤
      exp ((t - charge L t) * P[gain M n | ℱ n] ω) := by
  let c := charge L t
  let w (ω : Ω) := exp (gain M n ω)
  let u (ω : Ω) := exp (t * gain M n ω)
  let v := (fun _ : Ω => 1 - c) + (t-c) • gain M n + c • w
  have h0 := integrable_const (μ := P) (1-c)
  have h1 : Integrable ((t-c) • gain M n) P := (h.gain_integrable n).const_mul (t-c)
  have h2 : Integrable (c • w) P := (h.exp_integrable n).const_mul c
  have hi : Integrable v P := (h0.add h1).add h2
  have hle : u ≤ᵐ[P] v := (h.gain_floor n).mono fun _ he => tangent h.bound ht he
  have hu : Integrable u P := hi.mono_nonneg
    ((h.gain_measurable n).const_mul t).exp.aestronglyMeasurable
      (.of_forall fun _ => (exp_pos _).le) hle
  have h3 := condExp_add h0 h1 (ℱ n)
  rw [condExp_const (ℱ.le _)] at h3
  refine ⟨hu, ?_⟩
  filter_upwards [condExp_mono (m := ℱ n) hu hi hle, condExp_add (h0.add h1) h2 (ℱ n),
    h3, condExp_smul (t-c) (gain M n) (ℱ n), condExp_smul c w (ℱ n),
    h.exp_bound n] with ω he ha hb hd hf hg
  apply he.trans
  change P[(fun _ : Ω => 1 - c) + (t-c) • gain M n + c • w | ℱ n] ω ≤
    exp ((t-c) * P[gain M n | ℱ n] ω)
  rw [ha, Pi.add_apply, hb, Pi.add_apply, hd, hf, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul]
  apply le_trans _ (add_one_le_exp _)
  have hc : 0 ≤ c := by unfold c charge; positivity
  have hh : P[w | ℱ n] ω ≤ 1 := hg
  linarith [mul_le_of_le_one_right hc hh]

/-- Exponential wealth for testing deviations of the realized score from
its predictable conditional loss, with a quadratic cost in the test size. -/
def test (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (L t : ℝ) (n : ℕ) (ω : Ω) :=
  exp (t * log (M n ω) + (t - charge L t) * risk ℱ P M n ω)

omit [IsProbabilityMeasure P] in
theorem adapted (t : ℝ) : StronglyAdapted ℱ (test ℱ P M L t) := by
  intro n
  let : MeasurableSpace Ω := ℱ n
  exact ((((h.safe.stronglyMeasurable n).measurable.log.const_mul t).add
    ((risk_adapted (P := P) (M := M) (ℱ := ℱ) n).measurable.const_mul _)).exp).stronglyMeasurable

private theorem integrable (ht : |t| ≤ 1) (n : ℕ) :
    Integrable (test ℱ P M L t n) P := by
  refine (((integrable_const (1 : ℝ)).add (h.safe.integrable n)).const_mul
    (exp (2 * (n * L)))).mono_nonneg
      (((h.adapted t n).mono (ℱ.le n)).aestronglyMeasurable) (.of_forall fun _ => (exp_pos _).le) ?_
  filter_upwards [h.lower n, h.risk_bounds n] with ω he hd
  have hp := (exp_pos _).trans_le he
  have hy : -((n : ℝ) * L) ≤ log (M n ω) := by
    simpa only [log_exp] using log_le_log (exp_pos _) he
  have hn : 0 ≤ (n : ℝ) * L := mul_nonneg (by positivity) h.bound
  have hplus : 0 ≤ log (1 + M n ω) := log_nonneg (by linarith)
  have hl : |log (M n ω)| ≤ log (1 + M n ω) + n * L := by
    rw [abs_le]
    have hu := log_le_log hp (show M n ω ≤ 1 + M n ω by linarith)
    constructor <;> linarith
  have hx : t * log (M n ω) ≤ log (1 + M n ω) + n * L := calc
    _ ≤ |t * log (M n ω)| := le_abs_self _
    _ ≤ _ := by rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans hl
  have htk : t - charge L t ≤ 1 :=
    (sub_le_self _ (by unfold charge; positivity)).trans ((le_abs_self t).trans ht)
  have hr := (mul_le_of_le_one_left hd.1 htk).trans hd.2
  change test ℱ P M L t n ω ≤ exp (2 * (n * L)) * (1 + M n ω)
  rw [test, ← exp_log (show 0 < 1 + M n ω by linarith), ← exp_add, exp_le_exp]
  linarith

theorem safe_test (ht : |t| ≤ 1) : Capital ℱ P (test ℱ P M L t) := by
  refine ⟨fun _ _ => (exp_pos _).le, supermartingale_nat (h.adapted t) (h.integrable ht) ?_⟩
  intro n
  let c := charge L t
  let R (ω : Ω) := exp (t * gain M n ω)
  let K (ω : Ω) := (t-c) * P[gain M n | ℱ n] ω
  let F (ω : Ω) := test ℱ P M L t n ω * exp (-K ω)
  have hm : StronglyMeasurable[ℱ n] F := by
    let : MeasurableSpace Ω := ℱ n
    exact (h.adapted t n).mul (((stronglyMeasurable_condExp.measurable.const_mul
      (t-c)).neg.exp).stronglyMeasurable)
  have he : test ℱ P M L t (n + 1) = F * R := by
    ext ω
    simp only [F, K, R, Pi.mul_apply, test, gain, risk, Finset.sum_range_succ,
      ← exp_add, c]
    congr 1
    ring
  have hi : Integrable (F * R) P := he ▸ h.integrable ht _
  obtain ⟨hr, hd⟩ := h.conditional_mgf n ht
  rw [he]
  refine (condExp_mul_of_stronglyMeasurable_left hm hi hr).le.trans ?_
  filter_upwards [hd] with ω hω
  have hp : 0 < F ω := mul_pos (exp_pos _) (exp_pos _)
  change F ω * P[R | ℱ n] ω ≤ test ℱ P M L t n ω
  refine (mul_le_mul_of_nonneg_left (show P[R | ℱ n] ω ≤ exp (K ω) from hω) hp.le).trans ?_
  simp [F, mul_assoc, ← exp_add]

/-- An anytime boundary. The signed parameter t controls which side is
being tested. The probability is uniform over all possible stopping rules. -/
theorem anytime (ht : |t| ≤ 1) (b : ℝ) :
    P.real {ω | ∃ n, b ≤ t * (log (M n ω) + risk ℱ P M n ω) -
      charge L t * risk ℱ P M n ω} ≤ exp (-b) := by
  have he := (h.safe_test ht).anytime (exp_pos b)
  have hz (ω : Ω) : test ℱ P M L t 0 ω = 1 := by simp [test, risk, h.unit]
  simp only [hz, integral_const, probReal_univ, smul_eq_mul, one_mul] at he
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos b), mul_comm]
  refine le_trans ?_ he
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le
  rintro ω ⟨n, hn⟩
  refine ⟨n, exp_le_exp.mpr ?_⟩
  linarith

private theorem one_side (ht : |t| ≤ 1) :
    ∀ᵐ ω ∂P, ∃ C ≥ (0 : ℝ), ∀ n, t * (log (M n ω) + risk ℱ P M n ω) ≤
      charge L t * risk ℱ P M n ω + C := by
  filter_upwards [(h.safe_test ht).converges] with ω hω
  obtain ⟨_, _, he⟩ := hω
  obtain ⟨b, hb⟩ := he.bddAbove_range
  refine ⟨max 0 (log (max 1 b)), le_max_left _ _, fun n => ?_⟩
  have ha : test ℱ P M L t n ω ≤ max 1 b :=
    (hb (Set.mem_range_self n)).trans (le_max_right _ _)
  have hh := log_le_log (exp_pos _) ha
  rw [log_exp] at hh
  linarith [le_max_right (0 : ℝ) (log (max 1 b))]

/-- A strong law at the random scale of cumulative prediction loss. -/
theorem tracks :
    ∀ᵐ ω ∂P, Tracks (fun n => -log (M n ω)) (fun n => risk ℱ P M n ω) := by
  let t (k : ℕ) := 1 / ((k : ℝ) + 1)
  have ht (k) : 0 < t k := by unfold t; positivity
  have hs (k) : |t k| ≤ 1 := by
    rw [abs_of_pos (ht k)]
    unfold t
    rw [div_le_one (by positivity)]
    simp
  have ha := ae_all_iff.mpr fun k => h.one_side (hs k)
  have hb := ae_all_iff.mpr fun k => h.one_side (t := -t k) (by simpa using hs k)
  filter_upwards [ha, hb, ae_all_iff.mpr h.risk_bounds] with ω h₁ h₂ h₃
  refine ⟨fun n => (h₃ n).1, fun ε hε => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (div_pos hε (exp_pos (2*L)))
  have hy : charge L (t k) ≤ t k * ε := by
    rw [charge, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left ((lt_div_iff₀ (exp_pos _)).mp hk).le (ht k).le
  obtain ⟨b, h0, hB⟩ := h₁ k
  obtain ⟨c, h0', hC⟩ := h₂ k
  refine ⟨(b+c)/t k, by positivity, fun n => ?_⟩
  have hl := hC n
  rw [show charge L (-t k) = charge L (t k) by simp [charge]] at hl
  apply le_of_mul_le_mul_left _ (ht k)
  rw [mul_add, mul_div_cancel₀ _ (ht k).ne', ← abs_of_pos (ht k), ← abs_mul, abs_of_pos (ht k),
    abs_le]
  have hz := mul_le_mul_of_nonneg_right hy (h₃ n).1
  constructor <;> linarith [hB n]

/-- The cumulative conditional loss is finite exactly on paths where
the evidence survives. -/
theorem summability :
    ∀ᵐ ω ∂P, Summable (fun n => -P[gain M n | ℱ n] ω) ↔
      ¬ Tendsto (fun n => M n ω) atTop (𝓝 0) := by
  filter_upwards [h.tracks, ae_all_iff.mpr h.conditional, ae_all_iff.mpr h.positive] with
    ω ht hn hp
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg (fun n => (hn n).1)]
  apply not_congr
  refine ht.diverges.symm.trans ⟨fun he => ?_, fun he => ?_⟩
  · have hx := tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp he)
    refine hx.congr (fun n => ?_)
    simp [exp_log (hp n)]
  · have hx : Tendsto (fun n => M n ω) atTop (𝓝[>] 0) :=
      tendsto_inf.mpr ⟨he, tendsto_principal.mpr (Eventually.of_forall hp)⟩
    exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp hx)

end Limited

/-- A common lower bound on successive ratios is preserved by full
countable mixing with a summable budget. -/
theorem Portfolio.limited {I : Type*} [Countable I] {A : I → ℕ → Ω → ℝ}
    (h : Portfolio ℱ P A) (hL : 0 ≤ L) (h0 : ∀ ω, ∑' i, A i 0 ω = 1)
    (hl : ∀ i n, ∀ᵐ ω ∂P, exp (-L) * A i n ω ≤ A i (n + 1) ω) :
    Limited ℱ P (fun n ω => ∑' i, A i n ω) L where
  toCapital := h.total
  bound := hL
  unit := h0
  step n := by
    filter_upwards [h.summable, ae_all_iff.mpr fun i => hl i n] with ω hs hω
    rw [← tsum_mul_left]
    exact ((hs n).mul_left _).tsum_le_tsum hω (hs _)

namespace Hellinger

/-- Conditional affinity. For ordinary likelihood ratios this integrates
the square root of the next predictive density ratio under the truth. -/
def affinity (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  P[Real.sqrt ∘ M (n + 1) | ℱ n] ω / √(M n ω)

/-- Cumulative squared Hellinger distance, with range [0,2] per draw. -/
def distance (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, 2 * (1 - affinity ℱ P M i ω)

def corrected (ℱ : Filtration ℕ m) (P : Measure Ω) (M : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  exp (distance ℱ P M n ω / 2) * √(M n ω)

variable (h : Capital ℱ P M)
include h

private theorem integrable (n : ℕ) : Integrable (Real.sqrt ∘ M n) P := by
  refine ((integrable_const (1 : ℝ)).add (h.safe.integrable n)).mono_nonneg
    (((h.safe.stronglyMeasurable n).mono (ℱ.le _)).measurable.sqrt.aestronglyMeasurable)
    (.of_forall fun _ => sqrt_nonneg _) ?_
  filter_upwards with ω
  have hn := h.nonneg n ω
  exact (sqrt_le_left (show 0 ≤ 1 + M n ω by positivity)).mpr (by nlinarith [sq_nonneg (M n ω)])

private theorem mean (n : ℕ) :
    ∀ᵐ ω ∂P, P[Real.sqrt ∘ M (n + 1) | ℱ n] ω ∈ Icc (0 : ℝ) (√(M n ω)) := by
  have hi := integrable h (n+1)
  have he : (fun x : ℝ => x ^ 2) ∘ (Real.sqrt ∘ M (n + 1)) = M (n + 1) :=
    funext fun ω => sq_sqrt (h.nonneg _ _)
  have hv := (convexOn_pow 2 (𝕜 := ℝ)).map_condExp_le (ℱ.le n)
    (continuousOn_id.pow 2).lowerSemicontinuousOn
    (.of_forall fun _ => sqrt_nonneg _) isClosed_Ici hi (he.symm ▸ h.safe.integrable _)
  change (fun x : ℝ => x ^ 2) ∘ P[Real.sqrt ∘ M (n + 1) | ℱ n] ≤ᵐ[P]
    P[(fun x : ℝ => x ^ 2) ∘ (Real.sqrt ∘ M (n + 1)) | ℱ n] at hv
  rw [he] at hv
  have hz : 0 ≤ᵐ[P] Real.sqrt ∘ M (n + 1) := .of_forall fun _ => sqrt_nonneg _
  filter_upwards [hv, h.safe.condExp_ae_le (Nat.le_succ n),
    condExp_nonneg (m := ℱ n) hz] with ω ha hb hc
  exact ⟨hc, (Real.le_sqrt hc (h.nonneg _ _)).mpr (ha.trans hb)⟩

theorem bounds (n : ℕ) : ∀ᵐ ω ∂P, affinity ℱ P M n ω ∈ Icc (0 : ℝ) 1 := by
  filter_upwards [mean h n] with ω hω
  exact ⟨div_nonneg hω.1 (sqrt_nonneg _), div_le_one_of_le₀ hω.2 (sqrt_nonneg _)⟩

theorem distance_bounds (n : ℕ) :
    ∀ᵐ ω ∂P, distance ℱ P M n ω ∈ Icc (0 : ℝ) (n * 2) := by
  filter_upwards [ae_all_iff.mpr (bounds h)] with ω hω
  refine ⟨Finset.sum_nonneg fun i _ => mul_nonneg zero_le_two (sub_nonneg.mpr (hω i).2), ?_⟩
  have he (i) : 2 * (1 - affinity ℱ P M i ω) ≤ 2 := by linarith [(hω i).1]
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, distance] using
    Finset.sum_le_sum (s := Finset.range n) fun i _ => he i

omit [IsProbabilityMeasure P] in
theorem adapted : StronglyAdapted ℱ (distance ℱ P M) := by
  intro n
  refine Finset.stronglyMeasurable_fun_sum _ fun i hi => ?_
  apply StronglyMeasurable.mono _ (ℱ.mono (Finset.mem_range.mp hi).le)
  let : MeasurableSpace Ω := ℱ i
  exact ((measurable_const.sub (stronglyMeasurable_condExp.measurable.div
    (h.safe.stronglyMeasurable i).measurable.sqrt)).const_mul _).stronglyMeasurable

omit [IsProbabilityMeasure P] in
private theorem corrected_measurable (n : ℕ) :
    StronglyMeasurable[ℱ n] (corrected ℱ P M n) := by
  let : MeasurableSpace Ω := ℱ n
  exact ((((adapted h n).measurable.div_const _).exp).mul
    (h.safe.stronglyMeasurable n).measurable.sqrt).stronglyMeasurable

private theorem corrected_integrable (n : ℕ) : Integrable (corrected ℱ P M n) P := by
  refine ((integrable h n).const_mul (exp n)).mono_nonneg
    (((corrected_measurable h n).mono (ℱ.le n)).aestronglyMeasurable)
    (.of_forall fun _ => mul_nonneg (exp_pos _).le (sqrt_nonneg _)) ?_
  filter_upwards [distance_bounds h n] with ω hω
  exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith [hω.2] :
    distance ℱ P M n ω / 2 ≤ n)) (sqrt_nonneg _)

omit h [IsProbabilityMeasure P] in
private theorem adjust {u a : ℝ} (hu : u ∈ Icc (0 : ℝ) a) :
    exp (1 - u / a) * u ≤ a := by
  rcases (hu.1.trans hu.2).eq_or_lt with he | hp
  · have h0 : u = 0 := le_antisymm (hu.2.trans he.ge) hu.1
    simp [h0, ← he]
  have hl : u / a ≤ exp (u / a - 1) := by linarith [add_one_le_exp (u / a - 1)]
  calc
    _ ≤ exp (1 - u / a) * (exp (u / a - 1) * a) :=
      mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hl) (exp_pos _).le
    _ = _ := by rw [← mul_assoc, ← exp_add]; ring_nf; simp

/-- Paying half the accumulated distance out of square-root evidence
still gives a nonnegative supermartingale, even when evidence can vanish. -/
theorem safe : Capital ℱ P (corrected ℱ P M) := by
  refine ⟨fun _ _ => mul_nonneg (exp_pos _).le (sqrt_nonneg _),
    supermartingale_nat (corrected_measurable h) (corrected_integrable h) ?_⟩
  intro n
  let F (ω : Ω) := exp (distance ℱ P M (n + 1) ω / 2)
  have hm : StronglyMeasurable[ℱ n] F := by
    let : MeasurableSpace Ω := ℱ n
    have ha : Measurable (affinity ℱ P M n) := stronglyMeasurable_condExp.measurable.div
      (h.safe.stronglyMeasurable n).measurable.sqrt
    have hb := (adapted h n).measurable.add ((ha.const_sub 1).const_mul 2)
    simp only [F, distance, Finset.sum_range_succ]
    exact ((hb.div_const _).exp).stronglyMeasurable
  let R := Real.sqrt ∘ M (n + 1)
  have hi : Integrable (F * R) P := corrected_integrable h _
  refine (condExp_mul_of_stronglyMeasurable_left hm hi (integrable h _)).le.trans ?_
  filter_upwards [mean h n] with ω hω
  have he : F ω = exp (distance ℱ P M n ω / 2) * exp (1 - affinity ℱ P M n ω) := by
    rw [← exp_add]
    simp only [F, distance, Finset.sum_range_succ]
    congr 1
    ring
  change F ω * P[R | ℱ n] ω ≤ corrected ℱ P M n ω
  rw [he, mul_assoc]
  exact mul_le_mul_of_nonneg_left (adjust hω) (exp_pos _).le

omit h [IsProbabilityMeasure P] in
private lemma log_corrected {ω : Ω} {n : ℕ} (hp : 0 < M n ω) :
    log (corrected ℱ P M n ω) = (distance ℱ P M n ω + log (M n ω)) / 2 := by
  rw [corrected, log_mul (exp_pos _).ne' (sqrt_pos.mpr hp).ne', log_exp, log_sqrt hp.le]
  ring

/-- Uniform path bound up to extinction. There is no lower bound on a
single predictive density ratio. -/
theorem anytime (hu : ∀ ω, M 0 ω = 1) (b : ℝ) :
    P.real {ω | ∃ n, 0 < M n ω ∧ 2*b ≤ distance ℱ P M n ω + log (M n ω)} ≤ exp (-b) := by
  have he := (safe h).anytime (exp_pos b)
  have hz (ω : Ω) : corrected ℱ P M 0 ω = 1 := by simp [corrected, distance, hu]
  simp only [hz, integral_const, probReal_univ, smul_eq_mul, one_mul] at he
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos b), mul_comm]
  refine le_trans ?_ he
  refine mul_le_mul_of_nonneg_left (measureReal_mono ?_) (exp_pos _).le
  rintro ω ⟨n, hp, hn⟩
  refine ⟨n, (le_log_iff_exp_le (show 0 < corrected ℱ P M n ω from
    mul_pos (exp_pos _) (sqrt_pos.mpr hp))).mp ?_⟩
  rw [log_corrected hp]
  linarith

theorem path :
    ∀ᵐ ω ∂P, ∃ C : ℝ, ∀ n, 0 < M n ω → distance ℱ P M n ω ≤ -log (M n ω) + C := by
  filter_upwards [(safe h).converges] with ω hω
  obtain ⟨_, _, he⟩ := hω
  obtain ⟨b, hb⟩ := he.bddAbove_range
  refine ⟨2 * log b, fun n hp => ?_⟩
  have hl := log_le_log (show 0 < corrected ℱ P M n ω from
    mul_pos (exp_pos _) (sqrt_pos.mpr hp)) (show corrected ℱ P M n ω ≤ b from hb (mem_range_self n))
  rw [log_corrected hp] at hl
  linarith

/-- Positive limiting wealth forces summable conditional distances. -/
theorem summable_of_survives :
    ∀ᵐ ω ∂P, ¬ Tendsto (fun n => M n ω) atTop (𝓝 0) →
      Summable (fun n => 2 * (1 - affinity ℱ P M n ω)) := by
  filter_upwards [path h, h.converges, ae_all_iff.mpr (bounds h)] with ω ha hb hc
  rintro hs
  obtain ⟨b, h0, ht⟩ := hb
  obtain ⟨C, hC⟩ := ha
  have hp : 0 < b := h0.lt_of_ne (by rintro rfl; exact hs ht)
  rw [summable_iff_not_tendsto_nat_atTop_of_nonneg
    (fun n => mul_nonneg zero_le_two (sub_nonneg.mpr (hc n).2))]
  intro hd
  obtain ⟨n, hl, hu⟩ := ((ht.eventually (lt_mem_nhds (half_lt_self hp) :
    Ioi (b / 2) ∈ 𝓝 b)).and (hd.eventually (eventually_gt_atTop (-log (b / 2) + C)))).exists
  have hm : b / 2 < M n ω := hl
  exact hu.not_ge ((hC n ((half_pos hp).trans hm)).trans
    (add_le_add_left (neg_le_neg (log_le_log (half_pos hp) hm.le)) _))

end Hellinger

end Rati.SLT.Phase.Sequential
