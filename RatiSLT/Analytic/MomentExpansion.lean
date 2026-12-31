/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MomentOrder
import RatiSLT.Analytic.Detection

/-!
# The empirical evidence to arbitrary order under annealing

Expand the random part of the exponent, at effective sample size
t = nβ. Each power gives a signed insertion on the same Watanabe
charts. Uniform bounds on the exponential remainder retain the
population Laplace integral at half the effective sample size.

Normalizing by the *exact* population integral removes the error
in the constant term. At every fixed positive order k the full
polynomial of the essential-face moments has error bounded in
probability on the scale β^((k+1)/2) + √β/log(t). The data may
be used to choose the temperature.
-/

noncomputable section

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace Perturbation

/-- Keep k terms of the random exponential. The same half-time
envelope works for every order. -/
theorem taylor_all (k : ℕ) {u y β D : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hy : y ^ 2 ≤ β * (D * u)) :
    |exp (-u+y) - (∑ j ∈ Finset.range k, y^j / j.factorial) * exp (-u)| ≤
      (k.factorial * exp (2*D)) * (√β)^k * exp (-(u/2)) := by
  let v := u/4+D
  have hv : 0 ≤ v := by unfold v; positivity
  have he : |y| ≤ √β * v := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, sq_sqrt hb]
    refine hy.trans (mul_le_mul_of_nonneg_left ?_ hb)
    unfold v
    nlinarith [sq_nonneg (u/4-D)]
  have hy' : |y| ≤ v := he.trans (mul_le_of_le_one_left hv (sqrt_le_one.mpr hb'))
  have hk := (div_le_iff₀ (by positivity : 0 < (k.factorial : ℝ))).mp
    (pow_div_factorial_le_exp v hv k)
  rw [exp_add, mul_comm (exp (-u)), ← sub_mul, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ (|y|^k * exp |y|) * exp (-u) := by gcongr; exact exp_error _ _
    _ ≤ ((√β * v)^k * exp v) * exp (-u) := by gcongr
    _ ≤ ((√β)^k * (exp v * k.factorial) * exp v) * exp (-u) := by
        rw [mul_pow]
        gcongr
    _ = _ := by
      rw [show -(u/2) = -(2*D) + v + v + -u by unfold v; ring]
      simp only [exp_add, exp_neg]
      field_simp

end Perturbation

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {Xs : ℕ → Ω → X} {x : ℕ × Ω} {t β M D : ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)
local notation "U" => B.perturbation Xs x
local notation "L" => laplaceScale B.lam B.m

/-- The finite-sample moment of the perturbation in the population
Gibbs integral, with the same Laplace normalization in every term. -/
def powerMoment (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (t : ℝ) (j : ℕ) :=
  B.moment (j/2) t (B.perturbation Xs x ^ j)

omit [IsProbabilityMeasure q] in
theorem power_zero (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (t : ℝ) :
    B.powerMoment Xs x t 0 = B.population t / laplaceScale B.lam B.m t := by
  simp only [powerMoment, Nat.cast_zero, zero_div, pow_zero, B.moment_zero]

namespace Perturbation

private theorem scale_power (j : ℕ) {a n t β : ℝ}
    (hn : 0 ≤ n) (hb : 0 ≤ β) (ht : t = n * β) :
    (√β)^j * t ^ ((j : ℝ) / 2) * (√n * a)^j = (t*a)^j := by
  have he : √β * √t * (√n*a) = t*a := by
    rw [ht, sqrt_mul hn]
    nlinarith [show √β * (√n * √β) * (√n*a) = (√n)^2 * (√β)^2 * a by ring,
      show (√n)^2 * (√β)^2 * a = n * β * a by rw [sq_sqrt hn, sq_sqrt hb]]
  rw [show t ^ ((j : ℝ) / 2) = (√t)^j by
    rw [sqrt_eq_rpow, ← rpow_mul_natCast (by rw [ht]; positivity)]
    ring_nf, ← mul_pow, ← mul_pow, he]

omit [IsProbabilityMeasure q] in
private theorem integrated_term (j : ℕ) (hb : 0 ≤ β) (ht : t = x.1 * β) :
    (∫ w in B.W, ((t * (K w - Kn w))^j / j.factorial) * exp (-(t * K w)) * B.φ w) / L t =
      (√β)^j / j.factorial * B.powerMoment Xs x t j := by
  rw [powerMoment, moment, ← mul_assoc, ← integral_const_mul, ← integral_div]
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [← scale_power j (Nat.cast_nonneg _) hb ht, Pi.pow_apply, perturbation]
  ring

theorem integrated_series (k : ℕ) (hv : B.Valid Xs x) (hD : B.Deviation Xs x D)
    (hd : 0 ≤ D) (hb : 0 ≤ β) (hb' : β ≤ 1) (ht : t = x.1 * β) (ht' : 1 < t) :
    |raw B Xs x t 1 0 0 -
      ∑ j ∈ Finset.range k, (√β)^j / j.factorial * B.powerMoment Xs x t j| ≤
      (k.factorial * exp (2*D)) * (√β)^k * (B.population (t*(1/2)) / L t) := by
  let F := fun (_ y : ℝ) => ∑ j ∈ Finset.range k, y^j / j.factorial
  have hc := B.standing.conditionI.continuousOn_K
  have hy := continuousOn_const (c := t) |>.mul (hc.sub hv.cont)
  have hg := continuous_exp.comp_continuousOn (continuousOn_const (c := t) |>.mul hc).neg
  have hi (j : ℕ) (_ : j ∈ Finset.range k) :
      IntegrableOn (fun w =>
        ((t * (K w - Kn w))^j / j.factorial) * exp (-(t * K w)) * B.φ w) B.W :=
    ((((hy.pow j).div_const _).mul hg).mul B.prior.continuousOn).integrableOn_compact
      B.standing.compact
  have ht'' := integrate_approximation (F := F) (j := 1) (k := 0) (r := 0) hv hD ht ht'
    (C := (k.factorial * exp (2*D)) * (√β)^k) (by unfold F uncurry; fun_prop)
    (fun u y hu hy' => by
      simpa only [zero_mul, add_zero, sub_zero, one_mul, F] using taylor_all k hu hd hb hb' hy')
  simp only [F, Finset.sum_mul] at ht''
  rw [integral_finsetSum _ hi, Finset.sum_div] at ht''
  simpa only [integrated_term _ hb ht] using ht''

end Perturbation

namespace Atlas

open Perturbation Radial

variable (A : B.Atlas)

/-- Fixed powers are admissible signed insertions uniformly on
controlled samples. -/
theorem power_mark (j : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ W H : ℝ, 0 ≤ W ∧ 0 ≤ H ∧ ∀ {Ω : Type*} (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ →
      A.Mark (j/2) W H (B.perturbation Xs x ^ j) (ξ ^ j) := by
  obtain ⟨R, hr, hR⟩ := A.perturbation_mark (M := M) hd
  induction j with
  | zero =>
    refine ⟨1, 1, zero_le_one, zero_le_one, fun _ _ _ _ => ?_⟩
    simpa only [Nat.cast_zero, zero_div, pow_zero] using A.unit
  | succ j ih =>
    obtain ⟨W, H, hw, hh, h⟩ := ih
    refine ⟨2*W*M, H*R, by positivity, by positivity, fun Xs x ξ hx => ?_⟩
    rw [pow_succ, pow_succ, Nat.cast_succ, add_div]
    exact (h Xs x ξ hx).mul (hR Xs x ξ hx) (by positivity) (by positivity) hh

theorem power_rate (j : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ →
      |B.powerMoment Xs x t j - B.amplitude * A.radialMoment ξ j| ≤ C / log t := by
  obtain ⟨W, H, hw, hh, h⟩ := A.power_mark j hm hd
  obtain ⟨C, hc, he⟩ := A.moment_rate (p := (j : ℝ)/2) (by positivity) hw hh
  refine ⟨C, hc, ?_⟩
  filter_upwards [he] with t ht Xs x ξ hx
  rw [radialMoment, mul_div_cancel₀ _ B.amplitude_pos.ne']
  exact ht _ _ (h Xs x ξ hx)

theorem radial_bound (j : ℕ) (M : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ z : A.R.ChartFunctions, ‖z‖ ≤ M → |A.radialMoment z j| ≤ H := by
  let T := projection A.R.toResolutionAtlas
  refine ⟨|Gamma (B.lam + j/2)| * (T 1 * |M|^j) / |B.amplitude|, ?_, fun z hz => ?_⟩
  · have ht : 0 < T 1 := A.mass_pos
    positivity
  have hh : ‖z^j‖ ≤ |M|^j := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun α => ?_
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro u
    rw [Pi.pow_apply, ContinuousMap.pow_apply, norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _)
      (((ContinuousMap.norm_coe_le_norm _ _).trans (norm_le_pi_norm z α)).trans
        (hz.trans (le_abs_self _))) _
  rw [radialMoment, abs_div, abs_mul]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    (abs_nonneg _)
  exact (Radial.trace_bound _ _).trans (mul_le_mul_of_nonneg_left hh A.mass_pos.le)

/-- After subtracting the exact zeroth moment, every remaining
coefficient error gains one power of the perturbation scale. -/
theorem series_rate (k : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ → ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
      |(∑ j ∈ Finset.range k, s^j / j.factorial * B.powerMoment Xs x t j) -
        B.population t / L t * ∑ j ∈ Finset.range k, s^j / j.factorial * A.radialMoment ξ j| ≤
        C * s / log t := by
  induction k with
  | zero => exact ⟨0, le_rfl, by simp⟩
  | succ j ih =>
    obtain ⟨C, hc, he⟩ := ih
    obtain ⟨W, hw, hW⟩ := A.power_rate (Ω := Ω) j hm hd
    obtain ⟨J, hj, hJ⟩ := A.unit_rate
    obtain ⟨H, hh, hH⟩ := A.radial_bound j M
    refine ⟨C + (W + J*H), by positivity, ?_⟩
    filter_upwards [he, hW, hJ, eventually_gt_atTop 1] with t ht ht' ht'' hv
      Xs x ξ hx s hs hu
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, add_sub_add_comm,
      add_mul, add_div]
    refine (abs_add_le ..).trans (add_le_add (ht Xs x ξ hx s hs hu) ?_)
    have hl := log_pos hv
    by_cases hj' : j = 0
    · rw [hj', power_zero, A.radial_zero, mul_one, mul_comm (B.population t / L t), sub_self,
        abs_zero]
      positivity
    have h₁ := ht' Xs x ξ hx
    rw [← A.amplitude_eq] at ht''
    have h₂ := hH ξ ((pi_norm_le_iff_of_nonneg hm).mpr hx.control.norm)
    have h₃ : |B.powerMoment Xs x t j - B.population t / L t * A.radialMoment ξ j| ≤
        (W + J*H) / log t := by
      refine (abs_sub_le _ (B.amplitude * A.radialMoment ξ j) _).trans ?_
      rw [← sub_mul, abs_mul, abs_sub_comm B.amplitude, add_div, mul_div_right_comm J]
      exact add_le_add h₁ (mul_le_mul ht'' h₂ (abs_nonneg _) (by positivity))
    rw [mul_left_comm (B.population t / L t), ← mul_sub, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ s^j / j.factorial), mul_comm (W+J*H),
      mul_div_assoc]
    have hy : s^j / j.factorial ≤ s :=
      (div_le_self (by positivity) (Nat.one_le_cast.mpr (Nat.factorial_pos _))).trans
        (pow_le_of_le_one hs hu hj')
    exact mul_le_mul hy h₃ (abs_nonneg _) hs

end Atlas

namespace Atlas

open Perturbation

variable (A : B.Atlas)

def polynomial (k : ℕ) (s : ℝ) (z : A.R.ChartFunctions) :=
  ∑ j ∈ Finset.range (k+1), s^j / j.factorial * A.radialMoment z j

theorem polynomial_zero (s : ℝ) (z : A.R.ChartFunctions) : A.polynomial 0 s z = 1 := by
  simp [polynomial, A.radial_zero]

/-- A single deterministic estimate covers every sufficiently large
effective sample size, all controlled data sets and all powers at
most one. -/
theorem uniform_series (k : ℕ) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ → ∀ β : ℝ, t = x.1*β → 0 ≤ β → β ≤ 1 →
      |B.relative β Xs x / B.population (x.1 * β) - A.polynomial k (√β) ξ| ≤
        C * ((√β)^(k+1) + √β / log t) := by
  obtain ⟨J, hj, he⟩ := A.series_rate (Ω := Ω) (k+1) hm hd
  have h := B.population_scaled (tendsto_id : Tendsto (@id ℝ) atTop atTop)
    tendsto_const_nhds (show (0 : ℝ) < 1/2 by norm_num)
  let R := B.amplitude * (1/2 : ℝ) ^ (-B.lam) + 1
  let H := (k+1).factorial * exp (2*D) * R
  have ha := B.amplitude_pos
  have hr : 0 < R := by unfold R; positivity
  have hh : 0 ≤ H := by unfold H; positivity
  refine ⟨(H+J)/(B.amplitude/2), by positivity, ?_⟩
  filter_upwards [he, h.eventually_le_const (show B.amplitude * (1/2 : ℝ) ^ (-B.lam) < R from
      lt_add_one _), B.amplitude_limit.eventually_const_lt (half_lt_self ha),
      eventually_gt_atTop 1] with t ht hR hz ht' Xs x ξ hx β htβ hb hb'
  have h₁ := integrated_series (k+1) hx.valid hx.deviation hd hb hb' htβ ht'
  have h₂ := ht Xs x ξ hx (√β) (sqrt_nonneg _) (sqrt_le_one.mpr hb')
  have h₃ := (abs_sub_le _ _ _).trans (add_le_add h₁ h₂)
  have h₄ : |raw B Xs x t 1 0 0 - B.population t / L t * A.polynomial k (√β) ξ| ≤
      (H + J) * ((√β)^(k+1) + √β / log t) := by
    refine h₃.trans ?_
    rw [add_mul, mul_div_assoc J]
    refine add_le_add ?_ (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_left (by positivity)) hj)
    refine (mul_le_mul_of_nonneg_left hR (by positivity)).trans ?_
    rw [mul_right_comm _ _ R]
    exact mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (div_nonneg (sqrt_nonneg _) (log_pos ht').le)) hh
  have hp : 0 < B.population t / L t := (half_pos ha).trans hz
  rw [div_mul_eq_mul_div]
  refine le_trans ?_ (div_le_div_of_nonneg_left
    (mul_nonneg (add_nonneg hh hj) (add_nonneg (by positivity)
      (div_nonneg (sqrt_nonneg _) (log_pos ht').le))) (half_pos ha) hz.le)
  rw [← mul_le_mul_iff_left₀ hp, div_mul_cancel₀ _ hp.ne']
  rw [← abs_of_pos hp, ← abs_mul, sub_mul, ← htβ,
    div_mul_div_cancel₀ (B.population_pos t).ne', mul_comm (A.polynomial _ _ _)]
  rw [htβ, raw_one] at h₄
  rwa [htβ]

end Atlas

/-- Precision needed for the normalized order-k fluctuation. For
k = 1 the effective sample size merely has to diverge. -/
structure MomentWindow (l : Filter (ℕ × Ω)) (b : ℕ × Ω → ℝ) (k : ℕ) : Prop where
  zero : Tendsto b l (𝓝 0)
  scale : Tendsto (fun x => x.1 * b x) l atTop
  precision : Tendsto (fun x => (√(b x))^(k-1) * log (x.1 * b x)) l atTop

variable {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ} {k : ℕ}

namespace MomentWindow

theorem pos (h : MomentWindow l b k) : ∀ᶠ x in l, 0 < b x := by
  filter_upwards [h.scale.eventually_gt_atTop 0] with x hx
  exact pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem root (h : MomentWindow l b k) : Tendsto (fun x => √(b x)) l (𝓝 0) := by
  simpa only [sqrt_zero] using h.zero.sqrt

theorem down (h : MomentWindow l b k) {j : ℕ} (hj : j ≤ k) : MomentWindow l b j := by
  refine ⟨h.zero, h.scale, tendsto_atTop_mono' l ?_ h.precision⟩
  filter_upwards [h.scale.eventually_gt_atTop 1, h.zero.eventually_le_const zero_lt_one]
    with x hx hp
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (sqrt_nonneg _) (sqrt_le_one.mpr hp) (by omega)) (log_pos hx).le

theorem linear (hz : Tendsto b l (𝓝 0)) (hs : Tendsto (fun x => x.1 * b x) l atTop) :
    MomentWindow l b 1 := by
  refine ⟨hz, hs, ?_⟩
  simpa [comp_def] using tendsto_log_atTop.comp hs

theorem quadratic (h : ResponseWindow l b) : MomentWindow l b 2 := by
  have he : ∀ᶠ x in l, 0 < √(b x) * log (x.1 * b x) := by
    filter_upwards [h.pos, h.scale.eventually_gt_atTop 1] with x hx ht
    exact mul_pos (sqrt_pos.mpr hx) (log_pos ht)
  have ht : Tendsto (fun x => (√(b x) * log (x.1 * b x))⁻¹) l (𝓝 0) :=
    h.precision.congr fun x => by simp only [div_eq_mul_inv, one_mul, mul_inv]; ring
  have hu := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨ht, he.mono fun _ hx => inv_pos.mpr hx⟩)
  refine ⟨h.zero, h.scale, ?_⟩
  simpa only [comp_def, inv_inv, Nat.reduceSub, pow_one] using hu

theorem error (h : MomentWindow l b k) :
    Tendsto (fun x => ((√(b x))^(k+1) + √(b x)/log (x.1 * b x)) / (√(b x))^k) l (𝓝 0) := by
  have ht := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop h.precision
  cases k with
  | zero =>
    simpa only [Nat.zero_sub, pow_zero, one_mul, Nat.zero_add, pow_one, div_one,
      ← mul_div_assoc, mul_one, zero_mul, add_zero] using h.root.add (h.root.mul ht)
  | succ k =>
    rw [← add_zero (0 : ℝ)]
    refine (h.root.add ht).congr' ?_
    filter_upwards [h.pos, h.scale.eventually_gt_atTop 1] with x hp hx
    have hl := log_pos hx
    rw [Nat.add_sub_cancel, pow_succ _ (k+1), pow_succ _ k]
    field_simp

/-- Transfer a schedule expressed in log n to the effective sample size. -/
theorem log_ratio (hn : Tendsto Prod.fst l atTop)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (he : Tendsto (fun x => b x * (log x.1) ^ a) l (𝓝 w)) :
    (∀ᶠ x in l, 0 < b x) ∧ Tendsto b l (𝓝 0) ∧
      Tendsto (fun x => log (x.1 * b x) / log x.1) l (𝓝 1) ∧
      Tendsto (fun x => x.1 * b x) l atTop := by
  let ell (x : ℕ × Ω) := log x.1
  have hl : Tendsto ell l atTop := Profile.log_top.comp hn
  have hp : ∀ᶠ x in l, 0 < b x := by
    filter_upwards [hl.eventually_gt_atTop 0, he.eventually_const_lt hw] with x hx hb
    exact pos_of_mul_pos_left hb (rpow_nonneg hx.le _)
  have hz : Tendsto b l (𝓝 0) := by
    refine (he.div_atTop ((tendsto_rpow_atTop ha).comp hl)).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with x hx
    exact mul_div_cancel_right₀ _ (rpow_pos_of_pos hx a).ne'
  have hr : Tendsto (fun x => log (x.1 * b x) / ell x) l (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1 : ℝ))).add
      (((he.log hw.ne').div_atTop hl).sub ((Profile.log_div.comp hl).const_mul a))
    rw [mul_zero, sub_zero, add_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hp, hl.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hn).eventually_gt_atTop (0 : ℝ)] with x hb hx hn'
    change 0 < (x.1 : ℝ) at hn'
    change 1 + (log (b x * ell x ^ a) / ell x - a * (log (ell x) / ell x)) = _
    rw [log_mul hb.ne' (rpow_pos_of_pos hx _).ne', log_rpow hx, log_mul hn'.ne' hb.ne']
    change _ = (ell x + log (b x)) / ell x
    field_simp
    ring
  have hs : Tendsto (fun x => x.1 * b x) l atTop := by
    refine tendsto_atTop_mono' l ?_ (hr.pos_mul_atTop one_pos hl)
    filter_upwards [hp, hl.eventually_gt_atTop 0] with x hb hx
    rw [div_mul_cancel₀ _ hx.ne']
    exact log_le_self (by positivity)
  exact ⟨hp, hz, hr, hs⟩

/-- For an arbitrary data-dependent power asymptotic to a positive
constant times a negative power of log n, this is the exact range of
the precision hypothesis. It makes no necessity claim about the
remainder of a particular model. -/
theorem logarithmic_iff [l.NeBot] (hn : Tendsto Prod.fst l atTop)
    {a w : ℝ} (ha : 0 < a) (hw : 0 < w)
    (he : Tendsto (fun x => b x * (log x.1) ^ a) l (𝓝 w)) :
    MomentWindow l b k ↔ a * (↑(k-1 : ℕ) : ℝ) < 2 := by
  let p : ℝ := (1/2 : ℝ) * ↑(k-1 : ℕ)
  let ell (x : ℕ × Ω) := log x.1
  have hl : Tendsto ell l atTop := Profile.log_top.comp hn
  obtain ⟨hp, hz, hr, hs⟩ := log_ratio hn ha hw he
  let F (x : ℕ × Ω) := (b x * ell x ^ a)^p * (log (x.1 * b x) / ell x)
  have hf : Tendsto F l (𝓝 (w^p)) := by
    simpa only [mul_one] using (he.rpow_const (p := p) (.inl hw.ne')).mul hr
  have heq : (fun x => (√(b x))^(k-1) * log (x.1 * b x)) =ᶠ[l]
      fun x => F x * (ell x)^(1-a*p) := by
    filter_upwards [hp, hl.eventually_gt_atTop 0] with x hb hx
    unfold F
    rw [sqrt_eq_rpow, ← rpow_mul_natCast hb.le, mul_rpow hb.le (rpow_nonneg hx.le _),
      ← rpow_mul hx.le, rpow_sub hx, rpow_one]
    change (b x)^p * _ = _
    have := rpow_pos_of_pos hx (a*p)
    field_simp
  constructor
  · intro h
    by_contra! he'
    have hh : 1 - a*p ≤ 0 := by unfold p; linarith
    have hu := h.precision.congr' heq
    obtain ⟨x, h₁, h₂, h₃, h₄⟩ := ((hu.eventually_gt_atTop (w^p + 1)).and
      ((hl.eventually_ge_atTop 1).and ((hf.eventually_const_lt (rpow_pos_of_pos hw p)).and
        (hf.eventually_le_const (lt_add_one _))))).exists
    exact h₁.not_ge ((mul_le_of_le_one_right h₃.le
      (rpow_le_one_of_one_le_of_nonpos h₂ hh)).trans h₄)
  intro ht
  have hh : 0 < 1 - a*p := by unfold p; linarith
  exact ⟨hz, hs, (hf.pos_mul_atTop (rpow_pos_of_pos hw p)
    ((tendsto_rpow_atTop hh).comp hl)).congr' heq.symm⟩

/-- One predetermined schedule works simultaneously at all finite
orders, without knowledge of the pole data. -/
def slow (x : ℕ × Ω) := (log (log x.1))⁻¹ ^ 2

theorem all (hn : Tendsto Prod.fst l atTop) (k : ℕ) :
    MomentWindow l slow k := by
  let ell (x : ℕ × Ω) := log x.1
  have hl : Tendsto ell l atTop := Profile.log_top.comp hn
  have hu := tendsto_log_atTop.comp hl
  have hz : Tendsto slow l (𝓝 0) := by
    have ht := hu.inv_tendsto_atTop.pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    exact ht
  have hr (j : ℕ) : Tendsto (fun x => log (ell x)^j / ell x) l (𝓝 0) := by
    simpa only [comp_def, rpow_natCast, rpow_one] using
      (isLittleO_log_rpow_rpow_atTop (j : ℝ) zero_lt_one).tendsto_div_nhds_zero.comp hl
  have hw : WBICWindow l slow := by
    refine ⟨hn, hz, 1, one_pos, ?_⟩
    filter_upwards [hu.eventually_gt_atTop 0, hl.eventually_gt_atTop 0,
      (hr 2).eventually_le_const zero_lt_one] with x hx hy ht
    change 0 < log (ell x) at hx
    change 1 ≤ (log (ell x))⁻¹ ^ 2 * ell x
    rw [inv_pow, inv_mul_eq_div, one_le_div (by positivity)]
    exact (div_le_one hy).mp ht
  refine ⟨hz, hw.scale, ?_⟩
  have he : Tendsto (fun x => (√(slow x))^(k-1) * ell x) l atTop := by
    have hp : ∀ᶠ x in l, 0 < log (ell x)^(k-1) / ell x := by
      filter_upwards [hl.eventually_gt_atTop 0, hu.eventually_gt_atTop 0] with x hx hy
      change 0 < log (ell x) at hy
      positivity
    refine (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
      ⟨hr (k-1), hp⟩)).congr' ?_
    filter_upwards [hu.eventually_gt_atTop 0] with x hx
    change 0 < log (ell x) at hx
    change (log (ell x)^(k-1) / ell x)⁻¹ = (√((log (ell x))⁻¹ ^ 2))^(k-1) * ell x
    rw [sqrt_sq (by positivity), inv_pow, inv_div, div_eq_inv_mul]
  have hd : Tendsto (fun x => log (x.1 * slow x) / ell x) l (𝓝 1) := by
    have ht := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
      (((Profile.log_div.comp hu).mul (hr 1)).const_mul 2)
    rw [zero_mul, mul_zero, sub_zero] at ht
    refine ht.congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0, hu.eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop.comp hn).eventually_gt_atTop (0 : ℝ)] with x hx hy hn'
    change 0 < (x.1 : ℝ) at hn'
    change 0 < log (ell x) at hy
    change 1 - 2 * (log (log (ell x)) / log (ell x) * (log (ell x)^1 / ell x)) =
      log (x.1 * ((log (ell x))⁻¹ ^ 2)) / ell x
    rw [log_mul hn'.ne' (by positivity), log_pow, log_inv]
    change _ = (ell x + _ * _) / ell x
    push_cast
    field_simp
    ring
  refine (he.atTop_mul_pos one_pos hd).congr' ?_
  filter_upwards [hl.eventually_gt_atTop 0] with x hx
  field_simp

end MomentWindow

namespace Atlas

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (A : B.Atlas)

local notation "s" => fun x : ℕ × Ω => √(b x)
local notation "τ" => fun x : ℕ × Ω => (Nat.cast (Prod.fst x) : ℝ) * b x

/-- All orders with their explicit error scale. -/
theorem series_tight (hiid : IsIIDSample q Xs P) (k : ℕ)
    (hz : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x => τ x) (inProbability P) atTop) :
    Tight P (fun x => (B.factor Xs b x - A.polynomial k (s x) (A.field Xs x)) /
      ((s x)^(k+1) + s x / log (τ x))) := by
  apply A.tight_on_control hiid
  intro M D hm hd
  obtain ⟨C, _, hC⟩ := A.uniform_series (Ω := Ω) k hm hd
  refine ⟨C, ?_⟩
  filter_upwards [hs.eventually hC, hs.eventually_gt_atTop 1,
    hz.eventually_le_const zero_lt_one] with x ht hx hu h
  have hp := pos_of_mul_pos_right (zero_lt_one.trans hx) (Nat.cast_nonneg _)
  have hl := log_pos hx
  have he : 0 < (s x)^(k+1) + s x / log (τ x) := by positivity
  rw [abs_div, abs_of_pos he, div_le_iff₀ he]
  exact ht _ _ _ h _ rfl hp.le hu

/-- The actual evidence relative to population evidence admits a
polynomial expansion with error negligible at the requested order. -/
theorem empirical_expansion (hiid : IsIIDSample q Xs P)
    (hb : MomentWindow (inProbability P) b k) :
    Tendsto (fun x => (B.factor Xs b x - A.polynomial k (s x) (A.field Xs x)) /
      (s x)^k) (inProbability P) (𝓝 0) := by
  refine ((A.series_tight hiid k hb.zero hb.scale).mul_vanishing hb.error).congr' ?_
  filter_upwards [hb.pos, hb.scale.eventually_gt_atTop 1] with x hx ht
  have hl := log_pos ht
  have he : 0 < (s x)^(k+1) + s x / log (τ x) := by positivity
  exact div_mul_div_cancel₀ he.ne'

include A in
theorem factor_limit (hiid : IsIIDSample q Xs P)
    (hz : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x => τ x) (inProbability P) atTop) :
    Tendsto (fun x => B.factor Xs b x) (inProbability P) (𝓝 1) := by
  simpa only [polynomial_zero, pow_zero, div_one, sub_add_cancel, zero_add] using
    (A.empirical_expansion hiid ((MomentWindow.linear hz hs).down (Nat.zero_le 1))).add_const 1

end Atlas
end Rati.SLT.Phase.Basin
