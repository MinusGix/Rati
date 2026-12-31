/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Moments

/-!
# First correction to the Gibbs energies

At effective size t = n β put u = t K, v = √t √n (K - Kₙ).
The exponent in the empirical integral is -u + √β v. The relative
deviation bound v² ≤ D u controls the quadratic Taylor remainder by
a multiple of β exp(-u/2), uniformly in w. We expand the partition
function and both of the actual Gibbs integrals, including the
dependence of the training observable on the same field.

The resulting deterministic estimates are simultaneous in small
β and large t. In particular no differentiation of an asymptotic
formula or independence of the chosen temperature is necessary.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set SingularLearningTheory
open scoped ENNReal

namespace Perturbation

private theorem tangent_bound (y : ℝ) :
    0 ≤ exp y - 1 - y ∧ exp y - 1 - y ≤ y * (exp y - 1) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp (-y)) (exp_pos y).le
  rw [← exp_add, neg_add_cancel, exp_zero] at h
  constructor <;> linarith [add_one_le_exp y]

private theorem remainder (y : ℝ) :
    |exp y - 1 - y| ≤ y ^ 2 * exp |y| ∧ |y * (exp y - 1)| ≤ y ^ 2 * exp |y| := by
  obtain ⟨h₁, h₂⟩ := tangent_bound y
  rw [abs_of_nonneg h₁, abs_of_nonneg (h₁.trans h₂)]
  suffices h : y * (exp y - 1) ≤ y ^ 2 * exp |y| from ⟨h₂.trans h, h⟩
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy, sq, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith) hy
  · exact (show y * (exp y - 1) ≤ y ^ 2 by
      rw [sq]; exact mul_le_mul_of_nonpos_left (by linarith [add_one_le_exp y]) hy).trans
        (le_mul_of_one_le_right (sq_nonneg _) (one_le_exp (abs_nonneg _)))

private theorem absorb {u y β D : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hy : y ^ 2 ≤ β * (D * u)) :
    (2 + u) * (y ^ 2 * exp |y|) * exp (-u) ≤ 64 * D * exp D * β * exp (-(u/2)) := by
  have hy' : |y| ≤ u/4 + D := by
    have h := hy.trans (mul_le_of_le_one_left (mul_nonneg hd hu) hb')
    exact le_of_sq_le_sq (by rw [sq_abs]; nlinarith [sq_nonneg (u/4-D)]) (by positivity)
  have hp : (2 + u) * u ≤ 64 * exp (u/4) := by
    rw [show u/4 = u/8 + u/8 by ring, exp_add]
    have he : u + 2 ≤ 8 * exp (u/8) := by linarith [add_one_le_exp (u/8)]
    nlinarith [pow_le_pow_left₀ (by positivity) he 2]
  calc
    _ ≤ (2+u) * (β * (D*u) * exp (u/4 + D)) * exp (-u) := by gcongr
    _ = (2+u) * u * (D * β * exp (u/4 + D) * exp (-u)) := by ring
    _ ≤ 64 * exp (u/4) * (D * β * exp (u/4 + D) * exp (-u)) := by gcongr
    _ = _ := by
      rw [show -(u/2) = u/4 + u/4 + -u by ring]
      simp only [exp_add]
      ring

/-- j = 1, k = r = 0 gives the evidence. Setting j = 0 and k = 1
gives the population numerator (r = 0) or training numerator (r = 1). -/
theorem taylor {u y β D j k r : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hy : y ^ 2 ≤ β * (D * u))
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    |(j + k*u - r*y) * exp (-u + y) -
      (j + k*u + (j + k*u - r) * y) * exp (-u)| ≤
      64 * D * exp D * β * exp (-(u/2)) := by
  have hz : |j + k*u| ≤ 1 + u := by
    refine (abs_add_le ..).trans (add_le_add hj ?_)
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_of_le_one_left hu hk
  rw [exp_add, show (j + k*u - r*y) * (exp (-u) * exp y) -
    (j + k*u + (j + k*u - r) * y) * exp (-u) =
    ((j + k*u) * (exp y - 1 - y) - r * (y * (exp y - 1))) * exp (-u) by ring,
    abs_mul, abs_of_pos (exp_pos _)]
  apply le_trans _ (absorb hu hd hb hb' hy)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul, show (2 + u) * (y ^ 2 * exp |y|) =
    (1 + u) * (y ^ 2 * exp |y|) + 1 * (y ^ 2 * exp |y|) by ring]
  exact add_le_add (mul_le_mul hz (remainder y).1 (abs_nonneg _) (by positivity))
    (mul_le_mul hr (remainder y).2 (abs_nonneg _) zero_le_one)

end Perturbation

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) {β D t j k r : ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)
local notation "U" => B.perturbation Xs x
local notation "L" => laplaceScale B.lam B.m

namespace Perturbation

/-- Simultaneous notation for the three unnormalized empirical integrals. -/
def raw (t j k r : ℝ) :=
  (∫ w in B.W, (j + k * (t * K w) - r * (t * (K w - Kn w))) *
    exp (-(t * Kn w)) * B.φ w) / L t

def linear (t β j k r : ℝ) :=
  j * B.moment 0 t 1 + k * B.moment 1 t K +
  (j - r) * √β * B.moment (1/2) t U +
  k * √β * B.moment (1/2 + 1) t (fun w => U w * K w)

/-- First-order integrand in the Taylor expansion around the population measure. -/
def linearDensity (t j k r : ℝ) (w : Fin B.d → ℝ) :=
  (j + k * (t * K w) + (j + k * (t * K w) - r) * (t * (K w - Kn w))) *
    exp (-(t * K w)) * B.φ w

/-- The denominator and two numerators are genuine posterior integrals.
No replacement by the population posterior is made. -/
theorem raw_one (β : ℝ) : raw B Xs x (x.1 * β) 1 0 0 =
    B.relative β Xs x / L (x.1 * β) := by
  simp only [raw, zero_mul, add_zero, sub_zero, one_mul]
  rfl

theorem posterior_ratio (ht : t = x.1 * β) (ht' : 1 < t)
    (g : (Fin B.d → ℝ) → ℝ) (hg : ∀ w, j + k * (t * K w) - r * (t * (K w - Kn w)) = t * g w) :
    raw B Xs x t j k r / raw B Xs x t 1 0 0 =
      t * ∫ w, g w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 := by
  subst t
  have hs : 0 < L (x.1 * β) := laplaceScale_pos ht'
  rw [raw_one, raw, div_div_div_cancel_right₀ hs.ne', B.tilt,
    integral_expMeasure_eq_ratio _ ((B.measurable_loss Xs x).const_mul _), priorMeasure,
    BayesGibbs.integral_exp_restricted_prior B.standing.compact.measurableSet
      (fun _ => B.prior.nonneg) B.prior_integrable, ← mul_div_assoc, ← integral_const_mul]
  congr 1
  rw [integral_withDensity_eq_integral_toReal_smul₀ B.prior_integrable.aemeasurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw
  rw [ENNReal.toReal_ofReal (B.prior.nonneg hw), smul_eq_mul, hg]
  ring

theorem training_ratio (ht : t = x.1 * β) (ht' : 1 < t) :
    raw B Xs x t 0 1 1 / raw B Xs x t 1 0 0 = β * B.training Xs x β := by
  rw [posterior_ratio B Xs x ht ht' Kn (fun w => by ring), ht, training, gibbsTrainingError]
  ring

theorem generalization_ratio (ht : t = x.1 * β) (ht' : 1 < t) :
    raw B Xs x t 0 1 0 / raw B Xs x t 1 0 0 =
      t * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2 :=
  posterior_ratio B Xs x ht ht' K fun w => by ring

variable {B Xs x} [IsProbabilityMeasure q]

theorem linear_eq (hv : B.Valid Xs x) (hb : 0 ≤ β) (ht : t = x.1 * β)
    (j k r : ℝ) :
    linear B Xs x t β j k r = (∫ w in B.W, linearDensity B Xs x t j k r w) / L t := by
  have hc := B.standing.conditionI.continuousOn_K
  have hu : ContinuousOn U B.W := continuousOn_const.mul (hc.sub hv.cont)
  have hi {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W) (c : ℝ) :
      IntegrableOn (fun w => c * (g w * exp (-(t * K w)) * B.φ w)) B.W :=
    (((hg.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hc).neg)).mul
      B.prior.continuousOn).integrableOn_compact B.standing.compact).const_mul _
  have he : √β * √t * √x.1 = t := by
    rw [ht, sqrt_mul (Nat.cast_nonneg _)]
    calc
      _ = (√(x.1 : ℝ)) ^ 2 * (√β) ^ 2 := by ring
      _ = _ := by rw [sq_sqrt (Nat.cast_nonneg _), sq_sqrt hb]
  have hp : 0 ≤ t := ht.symm ▸ mul_nonneg (Nat.cast_nonneg _) hb
  simp only [linear, moment, rpow_zero, rpow_one, rpow_add_of_nonneg hp
    (show (0 : ℝ) ≤ 1/2 by norm_num) zero_le_one, ← sqrt_eq_rpow,
    ← mul_div_assoc, div_mul_eq_mul_div, ← add_div]
  congr 1
  rw [← mul_assoc j 1, ← mul_assoc k t, ← mul_assoc ((j-r)*√β) (√t),
    ← mul_assoc (k*√β) (√t*t),
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
    ← integral_add' (hi (g := 1) continuousOn_const _) (hi hc _),
    ← integral_add' ((hi (g := 1) continuousOn_const _).add (hi hc _)) (hi hu _),
    ← integral_add' (((hi (g := 1) continuousOn_const _).add (hi hc _)).add (hi hu _))
      (hi (g := fun w => U w * K w) (hu.mul hc) _)]
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  simp only [Pi.add_apply, Pi.one_apply, linearDensity, perturbation]
  linear_combination ((j - r + k * t * K w) * (K w - Kn w) *
    exp (-(t * K w)) * B.φ w) * he

/-- Transfer a pointwise approximation of a marked exponential
to its normalized integral, retaining a common half-time bound. -/
theorem integrate_approximation (hv : B.Valid Xs x) (hD : B.Deviation Xs x D)
    (ht : t = x.1 * β) (ht' : 1 < t) {C : ℝ} {F : ℝ → ℝ → ℝ}
    (hF : Continuous (Function.uncurry F))
    (he : ∀ u y : ℝ, 0 ≤ u → y^2 ≤ β * (D*u) →
      |(j+k*u-r*y)*exp (-u+y) - F u y * exp (-u)| ≤ C * exp (-(u/2))) :
    |raw B Xs x t j k r - (∫ w in B.W, F (t * K w) (t * (K w-Kn w)) *
      exp (-(t * K w)) * B.φ w) / L t| ≤ C * (B.population (t*(1/2)) / L t) := by
  have hc := B.standing.conditionI.continuousOn_K
  have hu := continuousOn_const (c := t) |>.mul hc
  have hy := continuousOn_const (c := t) |>.mul (hc.sub hv.cont)
  have hi : IntegrableOn (fun w => (j + k * (t * K w) - r * (t * (K w - Kn w))) *
      exp (-(t * Kn w)) * B.φ w) B.W :=
    ((((continuousOn_const.add (continuousOn_const.mul hu)).sub
      (continuousOn_const.mul hy)).mul (continuous_exp.comp_continuousOn
        (continuousOn_const.mul hv.cont).neg)).mul B.prior.continuousOn).integrableOn_compact
          B.standing.compact
  have ha : IntegrableOn (fun w => F (t * K w) (t * (K w-Kn w)) *
      exp (-(t * K w)) * B.φ w) B.W :=
    (((hF.comp_continuousOn (hu.prodMk hy)).mul (continuous_exp.comp_continuousOn
      hu.neg)).mul B.prior.continuousOn).integrableOn_compact B.standing.compact
  have hs : 0 < L t := laplaceScale_pos ht'
  rw [raw, ← sub_div, abs_div, abs_of_pos hs, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hs.le
  rw [← integral_sub hi ha, ← norm_eq_abs]
  change _ ≤ _ * (∫ w in B.W, exp (-(t * (1/2) * 1 * K w)) * B.φ w)
  rw [mul_one, ← integral_const_mul]
  refine norm_integral_le_of_norm_le ((B.integral_exp hc _).const_mul _) ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet, hD] with w hw hw'
  rw [norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (B.prior.nonneg hw),
    ← mul_assoc C]
  by_cases hp : B.φ w = 0
  · simp [hp]
  apply mul_le_mul_of_nonneg_right _ (B.prior.nonneg hw)
  have ht₀ := (zero_lt_one.trans ht').le
  have hy' : (t * (K w - Kn w)) ^ 2 ≤ β * (D * (t * K w)) := by
    rw [mul_pow, sub_sq_comm, sq, ht]
    linear_combination ((x.1 : ℝ) * β ^ 2) * hw' hp
  rw [show -(t * Kn w) = -(t * K w) + t * (K w - Kn w) by ring,
    show t * (1/2) * K w = t * K w / 2 by ring]
  exact he _ _ (mul_nonneg ht₀ (B.standing.rfv.excessLoss_nonneg w hw)) hy'

theorem integrated (hv : B.Valid Xs x) (hD : B.Deviation Xs x D)
    (hd : 0 ≤ D) (hb : 0 ≤ β) (hb' : β ≤ 1) (ht : t = x.1 * β) (ht' : 1 < t)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    |raw B Xs x t j k r - linear B Xs x t β j k r| ≤
      64 * D * exp D * β * (B.population (t * (1/2)) / L t) := by
  rw [linear_eq hv hb ht]
  exact integrate_approximation (F := fun u y => j+k*u+(j+k*u-r)*y) hv hD ht ht'
    (by unfold Function.uncurry; fun_prop) fun _ _ hu hy =>
      taylor hu hd hb hb' hy hj hk hr

variable {M ε : ℝ} {A : B.Atlas} {ξ : A.R.ChartFunctions}

theorem linear_estimate (he : A.Expansion Xs x ξ t ε) (hb : β ≤ 1)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    |linear B Xs x t β j k r - ((j + k * B.lam) * B.amplitude +
      √β * (j + k * (B.lam + 1/2) - r) * A.responseCoefficient ξ)| ≤ 5 * ε := by
  have ha : |√β| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_one.mpr hb
  have h₁ := mul_le_mul hj he.base (abs_nonneg _) zero_le_one
  have h₂ := mul_le_mul hk he.loss (abs_nonneg _) zero_le_one
  have h₃ := mul_le_mul (mul_le_mul ((abs_sub j r).trans (add_le_add hj hr))
    ha (abs_nonneg _) (by norm_num)) he.fluctuation (abs_nonneg _) (by norm_num)
  have h₄ := mul_le_mul (mul_le_mul hk ha (abs_nonneg _) zero_le_one)
    he.mixed (abs_nonneg _) (by norm_num)
  simp only [← abs_mul, abs_le] at h₁ h₂ h₃ h₄
  rw [linear, abs_le]
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

theorem raw_estimate (A : B.Atlas) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C ≥ (1 : ℝ), ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ → ∀ β : ℝ, t = x.1 * β → 0 ≤ β → β ≤ 1 →
      ∀ j k r : ℝ, |j| ≤ 1 → |k| ≤ 1 → |r| ≤ 1 →
        |raw B Xs x t j k r - ((j + k * B.lam) * B.amplitude +
          √β * (j + k * (B.lam + 1/2) - r) * A.responseCoefficient ξ)| ≤
          C * (β + 1 / log t) := by
  obtain ⟨c, hc, he⟩ := A.expansion (Ω := Ω) hm hd
  have h := B.population_scaled (tendsto_id : Tendsto (@id ℝ) atTop atTop)
    tendsto_const_nhds (show (0 : ℝ) < 1/2 by norm_num)
  let R := B.amplitude * (1/2 : ℝ) ^ (-B.lam) + 1
  have hh : 0 < R := by have := B.amplitude_pos; unfold R; positivity
  let S := 64 * D * exp D * R
  have hs : 0 ≤ S := by unfold S; positivity
  refine ⟨1 + S + 5*c, by linarith, ?_⟩
  filter_upwards [he, h.eventually_le_const (show B.amplitude * (1/2 : ℝ) ^ (-B.lam) < R by
    unfold R; linarith), eventually_gt_atTop 1] with t ht hp ht'
      Xs x ξ hx β htβ hb hb' j k r hj hk hr
  have h₁ := integrated hx.valid hx.deviation hd hb hb' htβ ht' hj hk hr
  have h₂ := linear_estimate (ht Xs x ξ hx) hb' hj hk hr
  have h₃ : (64 * D * exp D * β) * (B.population (t * (1/2)) / L t) ≤ S * β := by
    refine (mul_le_mul_of_nonneg_left hp (show 0 ≤ 64 * D * exp D * β by positivity)).trans ?_
    unfold S
    exact le_of_eq (by ring)
  apply (abs_sub_le _ (linear B Xs x t β j k r) _).trans
  refine (add_le_add (h₁.trans h₃) h₂).trans ?_
  have ht₀ := log_pos ht'
  rw [div_eq_mul_one_div c]
  nlinarith [show 0 ≤ (1 : ℝ) / log t by positivity,
    show 0 ≤ S * (1 / log t) by positivity]

/-- Normalizing a first-order estimate requires a lower bound on
the denominator and a bound on the linear response. -/
theorem ratio_bound {Z J H a α A m c N ε : ℝ}
    (hp : 0 < A) (hz : A / 2 ≤ Z) (he : a ^ 2 ≤ ε) (ha : |a| ≤ 1)
    (hh : |H| ≤ N) (hc : |c| ≤ N)
    (hZ : |Z - (A + a * H)| ≤ ε)
    (hJ : |J - (m * A + a * (m * H + A * c))| ≤ ε)
    (hm : |m| ≤ α) :
    |J / Z - (m + a * c)| ≤ (1 + (α + N) + N * N) / (A / 2) * ε := by
  have hn := (abs_nonneg _).trans hc
  have hα := (abs_nonneg _).trans hm
  have h₁ := (abs_add_le m (a*c)).trans (add_le_add hm
    (show |a * c| ≤ N by
      rw [abs_mul]
      exact (mul_le_mul ha hc (abs_nonneg _) zero_le_one).trans (one_mul _).le))
  have h₂ := mul_le_mul h₁ hZ (abs_nonneg _) (by positivity)
  have h₃ := mul_le_mul he (mul_le_mul hc hh (abs_nonneg _) hn)
    (by positivity) ((sq_nonneg _).trans he)
  rw [← abs_mul] at h₂
  rw [← abs_mul, ← abs_of_nonneg (sq_nonneg a), ← abs_mul] at h₃
  have hZ' : 0 < Z := (half_pos hp).trans_le hz
  rw [div_sub' hZ'.ne', abs_div, abs_of_pos hZ', div_mul_eq_mul_div]
  apply div_le_div₀ (by have := (sq_nonneg _).trans he; positivity) _ (half_pos hp) hz
  rw [abs_le] at h₂ h₃ hJ ⊢
  constructor <;> linarith only [h₂, h₃, hJ]

theorem log_bound {Z H a α A N ε : ℝ}
    (hp : 0 < A) (hz : A / 2 ≤ Z) (he : a ^ 2 ≤ ε) (ha : |a| ≤ 1)
    (hh : |H| ≤ N) (hc : |H / A| ≤ N) (hα : 0 ≤ α)
    (hZ : |Z - (A + a * H)| ≤ ε) :
    |log Z - log A - a * (H / A)| ≤ (1 + (α + N) + N * N) / (A / 2) * ε := by
  have hZ' : 0 < Z := (half_pos hp).trans_le hz
  have hn := (abs_nonneg _).trans hh
  have h₀ := (sq_nonneg _).trans he
  have ht : |Z - A - (0 * A + a * (0 * H + A * (H / A)))| ≤ ε := by
    rw [mul_div_cancel₀ _ hp.ne', zero_mul, zero_mul, zero_add, zero_add, sub_sub]
    exact hZ
  have hl := ratio_bound hp hz he ha hh hc hZ ht (by simpa using hα : |(0:ℝ)| ≤ α)
  rw [zero_add, abs_le] at hl
  rw [abs_le]
  constructor
  · have h := log_le_sub_one_of_pos (div_pos hp hZ')
    rw [log_div hp.ne' hZ'.ne'] at h
    rw [sub_div, div_self hZ'.ne'] at hl
    linarith only [h, hl]
  · apply le_trans _ (show ε / A ≤ (1 + (α + N) + N * N) / (A / 2) * ε from by
      rw [div_mul_eq_mul_div]
      exact div_le_div₀ (by positivity)
        (le_mul_of_one_le_left h₀ (by nlinarith [sq_nonneg N])) (half_pos hp)
        (half_le_self hp.le))
    have h := log_le_sub_one_of_pos (div_pos hZ' hp)
    rw [log_div hZ'.ne' hp.ne'] at h
    rw [abs_le] at hZ
    have ht := div_le_div_of_nonneg_right hZ.2 hp.le
    rw [sub_div, add_div, div_self hp.ne', mul_div_assoc] at ht
    linarith only [h, ht]

end Perturbation

variable [IsProbabilityMeasure q]

/-- Simultaneous control of the log evidence, total Gibbs training
error and generalization error. H is the common random coefficient
in the latter two expansions. -/
structure Corrected (β H ε : ℝ) : Prop where
  partition : |log (B.relative β Xs x / L (x.1 * β)) - log B.amplitude - √β * (2 * H)| ≤ ε
  training : |β * B.training Xs x β - (B.lam - √β * H)| ≤ ε
  generalization : |x.1 * β * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2 -
    (B.lam + √β * H)| ≤ ε

namespace Atlas
open Perturbation

variable {B} (A : B.Atlas) {M : ℝ}

/-- The linear functional producing the coefficient of √β in the
two scaled Gibbs errors. -/
def correction : A.R.ChartFunctions →L[ℝ] ℝ :=
  (2 * B.amplitude)⁻¹ • A.responseCoefficient

theorem correction_eq (ξ : A.R.ChartFunctions) :
    A.correction ξ = A.responseCoefficient ξ / (2 * B.amplitude) := by
  rw [div_eq_inv_mul]; rfl

private theorem normalized {Xs : ℕ → Ω → X} {x : ℕ × Ω} {ξ : A.R.ChartFunctions}
    {N ε : ℝ} (ht : t = x.1 * β) (ht' : 1 < t) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hε : β ≤ ε) (hz : B.amplitude / 2 ≤ raw B Xs x t 1 0 0)
    (hh : |A.responseCoefficient ξ| ≤ N) (hc : |A.responseCoefficient ξ / B.amplitude| ≤ N)
    (he : ∀ j k r : ℝ, |j| ≤ 1 → |k| ≤ 1 → |r| ≤ 1 →
      |raw B Xs x t j k r - ((j + k * B.lam) * B.amplitude +
        √β * (j + k * (B.lam + 1/2) - r) * A.responseCoefficient ξ)| ≤ ε) :
    B.Corrected Xs x β (A.correction ξ)
      ((1 + (B.lam + N) + N * N) / (B.amplitude / 2) * ε) := by
  have hp := B.amplitude_pos
  have hl := B.positive_type.1.le
  have h₀ := he 1 0 0 (by norm_num) (by norm_num) (by norm_num)
  simp only [zero_mul, add_zero, one_mul, sub_zero, mul_one] at h₀
  have h₁ := he 0 1 1 (by norm_num) (by norm_num) (by norm_num)
  have h₂ := he 0 1 0 (by norm_num) (by norm_num) (by norm_num)
  have ha : |√β| ≤ 1 := by rw [abs_of_nonneg (sqrt_nonneg _)]; exact sqrt_le_one.mpr hb'
  have hs := (sq_sqrt hb).le.trans hε
  have hq : 2 * A.correction ξ = A.responseCoefficient ξ / B.amplitude := by
    rw [correction_eq]
    field_simp
  have hv : |A.correction ξ| ≤ N := by
    rw [← hq, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hc
    linarith [abs_nonneg (A.correction ξ)]
  have ht₀ : B.amplitude * A.correction ξ = A.responseCoefficient ξ / 2 := by
    rw [correction_eq]
    field_simp
  constructor
  · rw [← raw_one, ← ht, hq]
    exact log_bound hp hz hs ha hh hc hl h₀
  · rw [← training_ratio B Xs x ht ht', sub_eq_add_neg B.lam, ← mul_neg]
    apply ratio_bound hp hz hs ha hh (show |-A.correction ξ| ≤ N by rwa [abs_neg])
      h₀ _ (abs_of_nonneg hl).le
    rw [mul_neg, ht₀]
    convert h₁ using 2
    ring
  · rw [← ht, ← generalization_ratio B Xs x ht ht']
    apply ratio_bound hp hz hs ha hh hv h₀ _ (abs_of_nonneg hl).le
    rw [ht₀]
    convert h₂ using 2
    ring

/-- Uniform first-order correction with its quantitative remainder.
The event on the sample is independent of the temperature. -/
theorem expansion_bound (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C ≥ (0 : ℝ), ∀ᶠ p in (atTop : Filter ℝ) ×ˢ 𝓝 (0 : ℝ),
      ∀ (Xs : ℕ → Ω → X) x ξ, A.Control Xs x M D ξ → p.1 = (x.1 : ℝ) * p.2 →
        B.Corrected Xs x p.2 (A.correction ξ) (C * (p.2 + 1 / log p.1)) := by
  obtain ⟨c, hc, he⟩ := raw_estimate (Ω := Ω) A hm hd
  have hc' := zero_le_one.trans hc
  have hp := B.amplitude_pos
  have hl := B.positive_type.1
  let N := ‖A.responseCoefficient‖ * M + ‖A.responseCoefficient‖ * M / B.amplitude
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨(1 + (B.lam + N) + N * N) / (B.amplitude / 2) * c, by positivity, ?_⟩
  let l := (atTop : Filter ℝ) ×ˢ 𝓝 (0 : ℝ)
  have ht : Tendsto Prod.fst l atTop := tendsto_fst
  have hb : Tendsto Prod.snd l (𝓝 0) := tendsto_snd
  have hsmall := ((hb.sqrt.mul_const N).add ((hb.add
    (tendsto_const_nhds (x := (1:ℝ)) |>.div_atTop (tendsto_log_atTop.comp ht))).const_mul c))
  simp only [sqrt_zero, zero_mul, add_zero, mul_zero] at hsmall
  filter_upwards [ht.eventually he, ht.eventually_gt_atTop 1, hb.eventually_le_const zero_lt_one,
    hsmall.eventually_le_const (half_pos hp)] with p h hs hu hs' Xs x ξ hx ht'
  have hb' : 0 ≤ p.2 := by
    by_contra! he'
    exact (zero_lt_one.trans hs).not_ge (ht'.le.trans
      (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) he'.le))
  have h' := h Xs x ξ hx p.2 ht' hb' hu
  have hH := A.responseCoefficient_bound hx.control
  have hN : |A.responseCoefficient ξ| ≤ N :=
    hH.trans (le_add_of_nonneg_right (by positivity))
  have hN' : |A.responseCoefficient ξ / B.amplitude| ≤ N := by
    rw [abs_div, abs_of_pos hp]
    exact (div_le_div_of_nonneg_right hH hp.le).trans (le_add_of_nonneg_left (by positivity))
  rw [mul_assoc]
  refine A.normalized ht' hs hb' hu ?_ ?_ hN hN' h'
  · have := log_pos hs
    exact (le_add_of_nonneg_right (show 0 ≤ (1:ℝ) / log p.1 by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hc)
  · have hv := h' 1 0 0 (by norm_num) (by norm_num) (by norm_num)
    simp only [zero_mul, add_zero, one_mul, sub_zero, mul_one, abs_le] at hv
    have hw := mul_le_mul_of_nonneg_left (abs_le.mp hN).1 (sqrt_nonneg p.2)
    simp only [Function.comp_def] at hs'
    linarith only [hv.1, hw, hs']

end Atlas

end Rati.SLT.Phase.Basin
