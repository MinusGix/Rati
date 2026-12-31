/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.FieldSupport
import RatiSLT.Analytic.MomentExpansion

/-!
# The two scales in empirical singular evidence

Each Taylor power of the stochastic field has its own full polynomial
in inverse log time. We retain them all, including those in the constant
term, and normalize by the leading Laplace scale. This convention keeps
the expansion linear in evidence. The error after Taylor order k is
bounded by a constant times the next Taylor power plus a negative power
of the effective sample size on the same high-probability event for
every inverse temperature.

For inverse temperatures asymptotic to a power of inverse log n, this
resolves arbitrary orders, including coincidences between the two
scales. The choice of temperature may depend on the training sample.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Radial Perturbation

variable {Ω X : Type*} [MeasurableSpace X] {q : Measure X} {B : Basin q}
  {Xs : ℕ → Ω → X} {x : ℕ × Ω} {b : ℕ × Ω → ℝ} {M D N t : ℝ}

/-- Log time at the effective sample size. -/
def logTime (b : ℕ × Ω → ℝ) (x : ℕ × Ω) := log (x.1 * b x)

/-- Empirical integral relative to the reference likelihood and
divided by the leading Laplace scale. -/
def normalized (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.relative (b x) Xs x / laplaceScale B.lam B.m (x.1 * b x)

namespace Atlas

variable (A : B.Atlas)

local notation "R" => A.R.toResolutionAtlas
local notation "L" => laplaceScale B.lam B.m

/-- The full inverse-log polynomial at Taylor order j. -/
def column (j : ℕ) (z : A.R.ChartFunctions) (v : ℝ) :=
  principalPart R (j/2) (z^j) v

theorem column_eq [IsProbabilityMeasure q] (j : ℕ) (z : A.R.ChartFunctions) (v : ℝ) :
    A.column j z v = ∑ r ∈ Finset.range B.m, A.powerPole j r z * v^r := by
  rw [column, principalPart, A.exponents.2]
  rfl

/-- Keep every log coefficient through Taylor order k. -/
def jointSeries (k : ℕ) (z : A.R.ChartFunctions) (u v : ℝ) :=
  ∑ j ∈ Finset.range (k+1), u^j / j.factorial * A.column j z v

variable [IsProbabilityMeasure q]

theorem column_rate (j : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x z,
      A.Control Xs x M D z → Lip R N z →
      |B.powerMoment Xs x t j - A.column j z (1/log t)| ≤ C / t^δ := by
  obtain ⟨W, H, _, hh, h⟩ := A.power_mark j hm hd
  obtain ⟨T, ht, hT⟩ := Lip.power R N j
  obtain ⟨δ, hδ, C, hc, he⟩ := A.moment_expansion (p := (j:ℝ)/2) (by positivity) hh ht
  refine ⟨δ, hδ, C, hc, ?_⟩
  filter_upwards [he] with t ht Xs x z hx hz
  exact ht W _ _ (h Xs x z hx) (hT z hz)

/-- Each coefficient evaluated on a controlled data set is independent
of the chosen resolution, including below the leading log power. -/
theorem powerPole_eq_momentPole {z : A.R.ChartFunctions} (hx : A.Control Xs x M D z)
    (hd : 0 ≤ D) (hz : Lip R N z) (j r : ℕ) :
    A.powerPole j r z = B.momentPole (j/2) (B.perturbation Xs x ^ j) r := by
  obtain ⟨_, _, _, hh, h⟩ := A.power_mark j hx.control.nonneg hd
  obtain ⟨_, _, hT⟩ := Lip.power R N j
  exact (h Xs x z hx).pole_eq (by positivity) hh (hT _ hz) r

private theorem columns_rate (k : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x z,
      A.Control Xs x M D z → Lip R N z → ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      |(∑ j ∈ Finset.range k, u^j / j.factorial * B.powerMoment Xs x t j) -
        (∑ j ∈ Finset.range k, u^j / j.factorial * A.column j z (1/log t))| ≤ C / t^δ := by
  induction k with
  | zero => exact ⟨1, zero_lt_one, 0, le_rfl, by simp⟩
  | succ j ih =>
    obtain ⟨d, hd', C, hc, he⟩ := ih
    obtain ⟨e, he', W, hw, hW⟩ := A.column_rate (Ω := Ω) (N := N) j hm hd
    refine ⟨min d e, lt_min hd' he', C+W, by positivity, ?_⟩
    filter_upwards [he, hW, eventually_ge_atTop 1] with t ht ht' ht'' Xs x z hx hz u hu hu'
    have ht0 := zero_lt_one.trans_le ht''
    have hv : u^j / j.factorial ≤ 1 :=
      (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
        (pow_le_one₀ hu hu')
    rw [Finset.sum_range_succ, Finset.sum_range_succ, add_sub_add_comm, add_div]
    refine (abs_add_le ..).trans (add_le_add ((ht Xs x z hx hz u hu hu').trans
      (div_le_div_of_nonneg_left hc (by positivity)
        (rpow_le_rpow_of_exponent_le ht'' (min_le_left _ _)))) ?_)
    rw [← mul_sub, abs_mul, abs_of_nonneg (by positivity : 0 ≤ u^j / j.factorial)]
    exact (mul_le_of_le_one_left (abs_nonneg _) hv).trans ((ht' Xs x z hx hz).trans
      (div_le_div_of_nonneg_left hw (by positivity)
        (rpow_le_rpow_of_exponent_le ht'' (min_le_right _ _))))

/-- Both error terms are uniform in the admissible samples and the
inverse temperature. The exponent δ can depend on the Taylor depth. -/
theorem uniform_poles (k : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x z,
      A.Control Xs x M D z → Lip R N z → ∀ β : ℝ, t = x.1*β → 0 ≤ β → β ≤ 1 →
      |B.relative β Xs x / L t - A.jointSeries k z (√β) (1/log t)| ≤
        C * ((√β)^(k+1) + 1/t^δ) := by
  obtain ⟨δ, hδ, J, hj, he⟩ := A.columns_rate (Ω := Ω) (N := N) (k+1) hm hd
  have h := B.population_scaled (tendsto_id : Tendsto (@id ℝ) atTop atTop)
    tendsto_const_nhds (show (0 : ℝ) < 1/2 by norm_num)
  let T := B.amplitude * (1/2 : ℝ) ^ (-B.lam) + 1
  let H := (k+1).factorial * exp (2*D) * T
  have ha := B.amplitude_pos
  have hT : 0 < T := by unfold T; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  refine ⟨δ, hδ, H+J, by positivity, ?_⟩
  filter_upwards [he, h.eventually_le_const (show B.amplitude * (1/2 : ℝ) ^ (-B.lam) < T from
      lt_add_one _), eventually_gt_atTop 1] with t ht hR ht' Xs x z hx hz β htβ hb hb'
  have h₁ := integrated_series (k+1) hx.valid hx.deviation hd hb hb' htβ ht'
  have h₂ := ht Xs x z hx hz (√β) (sqrt_nonneg _) (sqrt_le_one.mpr hb')
  have h₃ := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  rw [htβ, raw_one] at h₃
  rw [htβ, jointSeries]
  refine h₃.trans ?_
  subst t
  have ht0 := zero_lt_one.trans ht'
  rw [add_mul]
  refine add_le_add ((mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_) ?_
  · rw [mul_right_comm _ _ T]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) hh
  rw [mul_add J, ← mul_div_assoc, mul_one]
  exact le_add_of_nonneg_left (by positivity)

end Atlas

/-- At an inverse log schedule the two small parameters are the
square root of the temperature power and the reciprocal log time.
Positive real exponents allow both rational and irrational ratios. -/
structure LogWindow (l : Filter (ℕ × Ω)) (b : ℕ × Ω → ℝ) (a w : ℝ) : Prop where
  order : 0 < a
  weight : 0 < w
  time : Tendsto (fun x => x.1 * b x) l atTop
  rate : Tendsto (fun x => √(b x) * (logTime b x)^a) l (𝓝 w)

namespace LogWindow

variable {l : Filter (ℕ × Ω)} {a w ρ : ℝ} (h : LogWindow l b a w)

/-- A specification in terms of log n. The assumption may hold in
probability for a temperature chosen on the data. -/
theorem of_rate (hn : Tendsto Prod.fst l atTop) (ha : 0 < a) (hw : 0 < w)
    (he : Tendsto (fun x => b x * (log x.1) ^ a) l (𝓝 w)) :
    LogWindow l b (a/2) (√w) := by
  let ell (x : ℕ × Ω) := log x.1
  have hl : Tendsto ell l atTop := Profile.log_top.comp hn
  obtain ⟨hp, _, hr, hs⟩ := MomentWindow.log_ratio hn ha hw he
  refine ⟨half_pos ha, sqrt_pos.mpr hw, hs, ?_⟩
  have ht := he.sqrt.mul (hr.rpow_const (p := a/2) (.inl one_ne_zero))
  rw [one_rpow, mul_one] at ht
  refine ht.congr' ?_
  filter_upwards [hp, hl.eventually_gt_atTop 0, hs.eventually_gt_atTop 1] with x hb hx ht'
  have hv : 0 < logTime b x := log_pos ht'
  change √(b x * ell x ^ a) * (logTime b x / ell x)^(a/2) = _
  rw [sqrt_mul hb.le, sqrt_eq_rpow (ell x ^ a), ← rpow_mul hx.le, ← div_eq_mul_one_div,
    div_rpow hv.le hx.le, mul_assoc, mul_div_cancel₀ _ (rpow_pos_of_pos hx _).ne']

theorem wbic (hn : Tendsto Prod.fst l atTop) :
    LogWindow l (fun x => (log x.1)⁻¹) (1/2) 1 := by
  simpa only [sqrt_one] using of_rate (b := fun x => (log x.1)⁻¹) hn one_pos one_pos
    (tendsto_const_nhds.congr' (by
      filter_upwards [(Profile.log_top.comp hn).eventually_gt_atTop 0] with x hx
      change 0 < log x.1 at hx
      rw [rpow_one, inv_mul_cancel₀ hx.ne']))

include h

theorem top : Tendsto (logTime b) l atTop := tendsto_log_atTop.comp h.time

theorem pos : ∀ᶠ x in l, 0 < b x := by
  filter_upwards [h.time.eventually_gt_atTop 0] with x hx
  exact pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem root : Tendsto (fun x => √(b x)) l (𝓝 0) := by
  refine (h.rate.div_atTop ((tendsto_rpow_atTop h.order).comp h.top)).congr' ?_
  filter_upwards [h.top.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel_right₀ _ (rpow_pos_of_pos hx _).ne'

theorem zero : Tendsto b l (𝓝 0) := by
  refine (show Tendsto (fun x => √(b x)^2) l (𝓝 0) by simpa using h.root.pow 2).congr' ?_
  filter_upwards [h.pos] with x hx using sq_sqrt hx.le

omit h in
/-- Exact scaling identity for a monomial indexed by the random power
j and the log correction r. -/
theorem monomial (a ρ : ℝ) (j r : ℕ) {u L : ℝ} (hl : 0 < L) :
    L^ρ * (u^j * (1/L)^r) = (u * L^a)^j * L^(ρ - (a * j + r)) := by
  rw [mul_pow, ← rpow_mul_natCast hl.le, rpow_sub hl, rpow_add hl, rpow_natCast]
  rw [one_div, inv_pow]
  field_simp

theorem basic : MomentWindow l b 1 := MomentWindow.linear h.zero h.time

end LogWindow

theorem MomentWindow.log_top {l : Filter (ℕ × Ω)} {k : ℕ} (h : MomentWindow l b k) :
    Tendsto (logTime b) l atTop := tendsto_log_atTop.comp h.scale

end Rati.SLT.Phase.Basin

namespace Rati.SLT.Phase

open Filter MeasureTheory Topology Real

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {U V : ℕ × Ω → ℝ}

theorem Tight.pow (h : Tight P U) (j : ℕ) : Tight P (fun x => (U x)^j) := by
  induction j with
  | zero => exact Tight.bounded (K := 1) (.of_forall fun x => by simp)
  | succ j ih => simpa only [pow_succ] using ih.mul h

theorem Tight.pow_sub (h : Tight P U) (hv : Tight P V)
    (he : Tendsto (fun x => U x - V x) (inProbability P) (𝓝 0)) (j : ℕ) :
    Tendsto (fun x => U x ^ j - V x ^ j) (inProbability P) (𝓝 0) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have ht := ((h.pow j).mul_vanishing he).add (hv.mul_vanishing ih)
    rw [zero_add] at ht
    exact ht.congr fun _ => by ring

namespace Basin

variable {b : ℕ × Ω → ℝ} {a w ρ : ℝ}

/-- The temperature multiplier U can be random and need not have a
limit law or even be measurable. The estimate of the polynomial at
U is on the very same data set that determined the temperature. -/
structure LogControl (P : Measure Ω) [IsProbabilityMeasure P]
    (b : ℕ × Ω → ℝ) (a : ℝ) (U : ℕ × Ω → ℝ) : Prop where
  order : 0 < a
  basic : MomentWindow (inProbability P) b 1
  tight : Tight P U
  approx : Tendsto (fun x => √(b x) * (logTime b x)^a - U x) (inProbability P) (𝓝 0)

theorem LogWindow.control (h : LogWindow (inProbability P) b a w) :
    LogControl P b a (fun _ => w) :=
  ⟨h.order, h.basic, Tight.bounded (K := |w|) (.of_forall fun _ => le_rfl),
    by simpa only [sub_self] using h.rate.sub_const w⟩

namespace LogControl

variable (h : LogControl P b a U)

include h

theorem top : Tendsto (logTime b) (inProbability P) atTop := h.basic.log_top

theorem actual : Tight P (fun x => √(b x) * (logTime b x)^a) :=
  ((Tight.of_tendsto_zero h.approx).add h.tight).congr (.of_forall fun _ => sub_add_cancel _ _)

theorem coefficient (j r : ℕ) (he : ρ = a * j + r) :
    Tendsto (fun x => (logTime b x)^ρ * ((√(b x))^j * (1/logTime b x)^r) - (U x)^j)
      (inProbability P) (𝓝 0) := by
  refine (h.actual.pow_sub h.tight h.approx j).congr' ?_
  filter_upwards [h.top.eventually_gt_atTop 0] with x hx
  rw [LogWindow.monomial a _ _ _ hx, he, sub_self, rpow_zero, mul_one]

theorem negligible (j r : ℕ) (he : ρ < a * j + r) :
    Tendsto (fun x => (logTime b x)^ρ * ((√(b x))^j * (1/logTime b x)^r))
      (inProbability P) (𝓝 0) := by
  refine ((h.actual.pow j).mul_vanishing
    ((tendsto_rpow_neg_atTop (sub_pos.mpr he)).comp h.top)).congr' ?_
  filter_upwards [h.top.eventually_gt_atTop 0] with x hx
  rw [LogWindow.monomial a _ _ _ hx, Function.comp_apply, neg_sub]

theorem remainder {k : ℕ} (hk : ρ < a * (k + 1)) {δ : ℝ} (hd : 0 < δ) :
    Tendsto (fun x => (logTime b x)^ρ * ((√(b x))^(k+1) + 1/(x.1*b x)^δ))
      (inProbability P) (𝓝 0) := by
  have ht := h.negligible (ρ := ρ) (k+1) 0 (by simpa using hk)
  have hu := (isLittleO_log_rpow_rpow_atTop ρ hd).tendsto_div_nhds_zero.comp h.basic.scale
  simpa only [Function.comp_def, pow_zero, mul_one, add_zero, mul_add, mul_one_div, logTime]
    using ht.add hu

end LogControl

end Basin
end Rati.SLT.Phase

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Radial Perturbation

variable {Ω X : Type*} [MeasurableSpace X] {q : Measure X} {B : Basin q}
  {Xs : ℕ → Ω → X} {b U : ℕ × Ω → ℝ}

namespace Atlas

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure q] [IsProbabilityMeasure P]
  (A : B.Atlas) {a w ρ : ℝ} {k : ℕ}

local notation "R" => A.R.toResolutionAtlas
local notation "L" => logTime b

/-- Localize on simultaneous chart, parameter and Lipschitz bounds.
The eventual threshold may depend on all three bounds. -/
theorem on_regular (hiid : IsIIDSample q Xs P) {p : ℕ × Ω → Prop}
    (h : ∀ M D N : ℝ, 0 ≤ M → 0 ≤ D → 0 ≤ N → ∀ᶠ x in inProbability P,
      A.Control Xs x M D (A.field Xs x) → Lip R N (A.field Xs x) → p x) :
    ∀ᶠ x in inProbability P, p x := by
  refine eventually_inProbability.mpr fun ε he => ?_
  obtain ⟨M, hm, D, hd, hc⟩ := A.control hiid (half_pos he)
  obtain ⟨N, hn, hv⟩ := A.field_lip hiid (half_pos (half_pos he))
  filter_upwards [hc, eventually_inProbability.mp (h M D N hm hd hn) _ (half_pos (half_pos he))]
    with n h₁ h₂
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add h₁ ((measureReal_union_le _ _).trans ((add_le_add (hv n) h₂).trans_eq
      (add_halves _)))).trans_eq (add_halves _)))
  intro ω hω
  refine or_iff_not_imp_left.mpr fun hc' => or_iff_not_imp_left.mpr fun hv' hp =>
    hω (hp (not_not.mp hc') (not_not.mp hv'))

/-- The analytic input for any precision scale R. It is enough to
control the first discarded Taylor power and all negative powers of
effective time. The scale may itself depend on the training sample. -/
theorem poles_scaled (hiid : IsIIDSample q Xs P)
    (hb : MomentWindow (inProbability P) b 1) {S : ℕ × Ω → ℝ}
    (hp : ∀ᶠ x in inProbability P, 0 ≤ S x) (hr : ∀ δ : ℝ, 0 < δ →
      Tendsto (fun x => S x * ((√(b x))^(k+1) + 1/(x.1*b x)^δ)) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => S x * (B.normalized Xs b x -
      A.jointSeries k (A.field Xs x) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => A.on_regular hiid ?_
  intro M D N hm hd _
  obtain ⟨δ, hδ, C, hc, he⟩ := A.uniform_poles (Ω := Ω) (N := N) k hm hd
  have hh := (hr δ hδ).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hb.scale.eventually he, hp, hb.pos, hb.zero.eventually_le_const zero_lt_one,
    hh.eventually_lt_const hε] with x ht hv hb' hu hh hx hz
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hv]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left (ht Xs x _ hx hz _ rfl hb'.le hu) hv) ?_
  rw [mul_left_comm]
  exact hh

/-- The error after any Taylor depth is negligible at every log
precision strictly below the next Taylor power. This includes all
orders at ordinary WBIC by taking a sufficiently large depth. -/
theorem controlled_poles (hiid : IsIIDSample q Xs P) (hb : LogControl P b a U)
    (hk : ρ < a * (k + 1)) :
    Tendsto (fun x => (L x)^ρ * (B.normalized Xs b x -
      A.jointSeries k (A.field Xs x) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) :=
  A.poles_scaled hiid hb.basic
    ((hb.top.eventually_gt_atTop 0).mono fun _ h => (rpow_pos_of_pos h ρ).le)
    (fun _ hd => hb.remainder hk hd)

theorem empirical_poles (hiid : IsIIDSample q Xs P) (hb : LogWindow (inProbability P) b a w)
    (hk : ρ < a * (k + 1)) :
    Tendsto (fun x => (L x)^ρ * (B.normalized Xs b x -
      A.jointSeries k (A.field Xs x) (√(b x)) (1/L x))) (inProbability P) (𝓝 0) :=
  A.controlled_poles hiid hb.control hk

/-- The chart formula for an empirical coefficient agrees with the
intrinsic coefficient with probability tending to one. The rate
statement means eventual exact equality in the probability filter. -/
theorem intrinsic_powerPoles (hiid : IsIIDSample q Xs P) :
    ∀ᶠ x in inProbability P, ∀ j r, A.powerPole j r (A.field Xs x) =
      B.momentPole (j/2) (B.perturbation Xs x ^ j) r :=
  A.on_regular hiid fun _ _ _ _ hd _ =>
    .of_forall fun _ hx hz j r => A.powerPole_eq_momentPole hx hd hz j r

end Atlas

end Rati.SLT.Phase.Basin
