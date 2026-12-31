/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Correction
import RatiSLT.Analytic.LogDerivative

/-!
# The quadratic empirical correction

Use the same data-dependent field as in the Gaussian correction.
The next coefficient involves its squared norm on the leading
faces. We bound the integrated third-order Taylor error uniformly
in effective time, so the quadratic coefficient can be identified
with only second moments of the likelihood quotient. No third
moment of the sample is required.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set SingularLearningTheory ProbabilityTheory

namespace Perturbation

private theorem exp_error (y : ℝ) (n : ℕ) :
    |exp y - ∑ m ∈ Finset.range n, y^m / m.factorial| ≤ |y|^n * exp |y| := by
  have h := Complex.norm_exp_sub_sum_le_norm_mul_exp y n
  rw [← Real.norm_eq_abs, ← Complex.norm_real]
  push_cast
  simpa only [Complex.norm_real, Real.norm_eq_abs] using h

private theorem weight_cubic {u y β D : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hy : y ^ 2 ≤ β * (D * u)) :
    (2+u) * (|y|^3 * exp |y|) * exp (-u) ≤
      1728 * D * (D+1) * exp D * β * √β * exp (-(u/2)) := by
  have he : |y| ≤ √β * (u/4+D) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs, mul_pow, sq_sqrt hb]
    exact hy.trans (mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u/4-D)]) hb)
  have hs := he.trans (mul_le_of_le_one_left (by positivity) (sqrt_le_one.mpr hb'))
  have hv : |y| ≤ √β * ((D+1)*(2+u)) :=
    he.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity))
  have h₂ : |y|^2 ≤ β * (D*(2+u)) := by
    rw [sq_abs]
    exact hy.trans (by gcongr; linarith)
  have h₃ : (2+u)^3 ≤ 1728 * exp (u/4) := by
    have h : 2+u ≤ 12 * exp (u/12) := by linarith [add_one_le_exp (u/12)]
    have hr := pow_le_pow_left₀ (by positivity) h 3
    rw [mul_pow, ← exp_nat_mul] at hr
    convert hr using 2 <;> norm_num
    ring
  calc
    _ ≤ (2+u) * (β * (D*(2+u)) * (√β * ((D+1)*(2+u))) * exp (u/4+D)) * exp (-u) := by
      rw [pow_succ]
      gcongr
    _ = (2+u)^3 * (D * (D+1) * β * √β * exp (u/4+D) * exp (-u)) := by ring
    _ ≤ 1728 * exp (u/4) * (D * (D+1) * β * √β * exp (u/4+D) * exp (-u)) := by gcongr
    _ = _ := by
      rw [show -(u/2) = u/4 + u/4 + -u by ring]
      simp only [exp_add]
      ring

/-- Unified expansion for the evidence and both Gibbs numerators.
The coefficient r keeps the fluctuation inside the training mark. -/
theorem taylor_two {u y β D j k r : ℝ} (hu : 0 ≤ u) (hd : 0 ≤ D)
    (hb : 0 ≤ β) (hb' : β ≤ 1) (hy : y ^ 2 ≤ β * (D * u))
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    |(j+k*u-r*y)*exp (-u+y) -
      (j+k*u+(j+k*u-r)*y+((j+k*u)/2-r)*y^2) * exp (-u)| ≤
      1728 * D * (D+1) * exp D * β * √β * exp (-(u/2)) := by
  have h₁ : |j + k*u| ≤ 1 + u := by
    refine (abs_add_le ..).trans (add_le_add hj ?_)
    rw [abs_mul, abs_of_nonneg hu]
    exact mul_le_of_le_one_left hu hk
  have h₂ : |y * (exp y - (1+y))| ≤ |y|^3 * exp |y| := by
    rw [abs_mul, pow_succ', mul_assoc]
    exact mul_le_mul_of_nonneg_left (by
      simpa [Finset.sum_range_succ] using exp_error y 2) (abs_nonneg _)
  have h₃ : |exp y - (1+y+y^2/2)| ≤ |y|^3 * exp |y| := by
    simpa [Finset.sum_range_succ, Nat.factorial] using exp_error y 3
  rw [exp_add, show (j+k*u-r*y)*(exp (-u)*exp y) -
    (j+k*u+(j+k*u-r)*y+((j+k*u)/2-r)*y^2) * exp (-u) =
    ((j+k*u)*(exp y - (1+y+y^2/2)) - r*(y*(exp y - (1+y)))) * exp (-u) by ring,
    abs_mul, abs_of_pos (exp_pos _)]
  apply le_trans _ (weight_cubic hu hd hb hb' hy)
  apply mul_le_mul_of_nonneg_right _ (exp_pos _).le
  refine (abs_sub ..).trans ?_
  rw [abs_mul, abs_mul, show 2+u = 1+u+1 by ring, add_mul]
  exact add_le_add (mul_le_mul h₁ h₃ (abs_nonneg _) (by positivity))
    (mul_le_mul hr h₂ (abs_nonneg _) zero_le_one)

end Perturbation

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) {β D t j k r : ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)
local notation "U" => B.perturbation Xs x
local notation "L" => laplaceScale B.lam B.m

namespace Perturbation

/-- Quadratic term, before multiplication by β. -/
def quadratic (t j k r : ℝ) :=
  (j/2-r) * B.moment 1 t (fun w => (U w)^2) + k/2 * B.moment 2 t (fun w => (U w)^2 * K w)

variable {B Xs x} [IsProbabilityMeasure q]

private theorem combine (t j k r β a b c l : ℝ) :
    a/l + β * ((j/2-r) * (t/l * b) + k/2 * (t^2/l * c)) =
      (a + (β * ((j/2-r)*t) * b + β * (k/2*t^2) * c)) / l := by ring

private theorem quadratic_identity (t j k r β d w u v n : ℝ) (hn : 0 ≤ n) (ht : t = n * β) :
    (j + k*(t*u) + (j+k*(t*u)-r)*(t*(u-v))) * d * w +
      (β*((j/2-r)*t)*((√n*(u-v))^2*d*w) + β*(k/2*t^2)*((√n*(u-v))^2*u*d*w)) =
      (j + k*(t*u) + (j+k*(t*u)-r)*(t*(u-v)) + ((j+k*(t*u))/2-r)*(t*(u-v))^2) *
        d * w := by
  rw [mul_pow (√n), sq_sqrt hn, ht]
  ring

private theorem integral_identity {E : Type*} [MeasurableSpace E] {μ : Measure E}
    {a f g h : E → ℝ} {v w l : ℝ} (ha : Integrable a μ)
    (hf : Integrable (fun x => v * f x) μ) (hg : Integrable (fun x => w * g x) μ)
    (he : ∀ x, a x + (v * f x + w * g x) = h x) :
    ((∫ x, a x ∂μ) + (v * (∫ x, f x ∂μ) + w * (∫ x, g x ∂μ))) / l = (∫ x, h x ∂μ) / l := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add' hf hg,
    ← integral_add' ha (hf.add hg)]
  exact congrArg (fun y : ℝ => y/l) (integral_congr_ae (Eventually.of_forall he))

private theorem quadratic_eq (hv : B.Valid Xs x) (hb : 0 ≤ β) (ht : t = x.1 * β)
    (j k r : ℝ) :
    linear B Xs x t β j k r + β * quadratic B Xs x t j k r =
      (∫ w in B.W, (j + k*(t * K w) + (j+k*(t * K w)-r)*(t*(K w - Kn w)) +
        ((j+k*(t * K w))/2-r)*(t*(K w - Kn w))^2) * exp (-(t * K w)) * B.φ w) / L t := by
  have hc := B.standing.conditionI.continuousOn_K
  have hu : ContinuousOn U B.W := continuousOn_const.mul (hc.sub hv.cont)
  have ha : IntegrableOn (linearDensity B Xs x t j k r) B.W := by
    have hz := continuousOn_const (c := t) |>.mul hc
    have hy := continuousOn_const (c := t) |>.mul (hc.sub hv.cont)
    exact ((((continuousOn_const.add (continuousOn_const.mul hz)).add
      (((continuousOn_const.add (continuousOn_const.mul hz)).sub continuousOn_const).mul hy)).mul
      (continuous_exp.comp_continuousOn hz.neg)).mul B.prior.continuousOn).integrableOn_compact
        B.standing.compact
  have hi {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W) (c : ℝ) :
      IntegrableOn (fun w => c * (g w * exp (-(t * K w)) * B.φ w)) B.W :=
    (((hg.mul (continuous_exp.comp_continuousOn (continuousOn_const.mul hc).neg)).mul
      B.prior.continuousOn).integrableOn_compact B.standing.compact).const_mul _
  have h₁ := hi (g := fun w => (U w)^2) (hu.fun_pow 2) (β * ((j/2-r)*t))
  have h₂ := hi (g := fun w => (U w)^2 * K w) ((hu.fun_pow 2).fun_mul hc) (β * (k/2*t^2))
  rw [linear_eq hv hb ht, quadratic, moment, moment, rpow_one, rpow_two, combine]
  refine integral_identity ha h₁ h₂ (fun w => ?_)
  exact quadratic_identity t j k r β (exp (-(t * K w))) (B.φ w) (K w) (Kn w) _
    (Nat.cast_nonneg _) ht

theorem integrated_two (hv : B.Valid Xs x) (hD : B.Deviation Xs x D)
    (hd : 0 ≤ D) (hb : 0 ≤ β) (hb' : β ≤ 1) (ht : t = x.1 * β) (ht' : 1 < t)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    |raw B Xs x t j k r - (linear B Xs x t β j k r + β * quadratic B Xs x t j k r)| ≤
      1728 * D * (D+1) * exp D * β * √β * (B.population (t * (1/2)) / L t) := by
  rw [quadratic_eq hv hb ht]
  exact integrate_approximation (F := fun u y =>
    j+k*u+(j+k*u-r)*y+((j+k*u)/2-r)*y^2) hv hD ht ht'
    (by unfold Function.uncurry; fun_prop) fun _ _ hu hy =>
      taylor_two hu hd hb hb' hy hj hk hr

end Perturbation

namespace Atlas

open Radial Perturbation

variable {B Xs x} [IsProbabilityMeasure q] (A : B.Atlas)
local notation "T" => projection A.R.toResolutionAtlas

/-- Half the second moment of √u ξ in the limiting radial integral. -/
def radialSquare (ξ : A.R.ChartFunctions) :=
  Gamma (B.lam+1) * T (ξ^2) / (2*B.amplitude)

/-- Half the variance, with the same linear coefficient H as in
the Gaussian correction. The factor 2 comes from E[√u ξ] = 2H. -/
def varianceForm (ξ : A.R.ChartFunctions) := A.radialSquare ξ - 2 * A.correction ξ ^ 2

/-- Random correction at order one, common to all the temperatures
on the same iid sample. -/
def quadraticScore (Xs : ℕ → Ω → X) (x : ℕ × Ω) := A.varianceForm (A.field Xs x)

theorem radialSquare_eq (ξ : A.R.ChartFunctions) :
    A.radialSquare ξ = B.lam/2 * (T (ξ^2) / T 1) := by
  have hv := A.mass_pos
  have hg := Gamma_pos_of_pos B.positive_type.1
  rw [radialSquare, Gamma_add_one B.positive_type.1.ne', A.amplitude_eq]
  field_simp

theorem varianceForm_continuous : Continuous A.varianceForm := by
  unfold varianceForm radialSquare
  fun_prop

/-- The positive radial variance prevents an angular constant
from canceling. This bound holds without realizability. -/
theorem varianceForm_bound (ξ : A.R.ChartFunctions) :
    (B.lam / 2 - 2 * gain B.lam ^ 2) * (T (ξ^2) / T 1) ≤ A.varianceForm ξ ∧
      A.varianceForm ξ ≤ B.lam / 2 * (T (ξ^2) / T 1) := by
  have hp := A.mass_pos
  rw [varianceForm, A.radialSquare_eq, sub_mul]
  refine ⟨sub_le_sub_left ?_ _, sub_le_self _ (by positivity)⟩
  rw [A.correction_formula, mul_pow, div_pow]
  calc
    _ ≤ 2 * (gain B.lam ^ 2 / (T 1)^2 * (T 1 * T (ξ^2))) := by
      gcongr
      exact projection_sq _ hp ξ
    _ = _ := by field_simp

theorem varianceForm_nonneg (ξ : A.R.ChartFunctions) : 0 ≤ A.varianceForm ξ := by
  have hp := A.mass_pos
  have hs : 0 ≤ T (ξ^2) := trace_nonneg _ fun α u => by
    simp only [Pi.pow_apply, ContinuousMap.pow_apply]
    positivity
  have h : 0 < B.lam/2 - 2 * gain B.lam ^ 2 := by linarith [gain_strict B.positive_type.1]
  exact (mul_nonneg h.le (by positivity)).trans (A.varianceForm_bound ξ).1

theorem varianceForm_zero_iff (ξ : A.R.ChartFunctions) :
    A.varianceForm ξ = 0 ↔ T (ξ^2) = 0 := by
  have hp := A.mass_pos
  have hs : 0 ≤ T (ξ^2) := trace_nonneg _ fun α u => by
    simp only [Pi.pow_apply, ContinuousMap.pow_apply]
    positivity
  obtain ⟨hl, hu⟩ := A.varianceForm_bound ξ
  constructor
  · intro he
    by_contra hn
    have h : 0 < B.lam/2 - 2 * gain B.lam ^ 2 := by linarith [gain_strict B.positive_type.1]
    have ht := mul_pos h (div_pos (lt_of_le_of_ne hs (Ne.symm hn)) hp)
    exact ht.not_ge (hl.trans_eq he)
  intro he
  rw [he, zero_div, mul_zero] at hu
  exact le_antisymm hu (A.varianceForm_nonneg ξ)

theorem varianceForm_bound_norm :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ, A.varianceForm ξ ≤ C * ‖ξ‖^2 := by
  have ht := A.mass_pos
  refine ⟨B.lam / 2, half_pos B.positive_type.1, fun ξ => (A.varianceForm_bound ξ).2.trans
    (mul_le_mul_of_nonneg_left ?_ (half_pos B.positive_type.1).le)⟩
  rw [div_le_iff₀' ht]
  refine (le_abs_self _).trans ((trace_bound _ (ξ^2)).trans (mul_le_mul_of_nonneg_left ?_ ht.le))
  rw [sq, sq]
  exact norm_mul_le _ _

variable {M : ℝ} {ξ : A.R.ChartFunctions}

/-- Simultaneous second-moment estimates for the field and its
loss-weighted counterpart. -/
theorem square_expansion (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ →
      |B.moment 1 t (fun w => (B.perturbation Xs x w)^2) -
        2*B.amplitude*A.radialSquare ξ| ≤ C / log t ∧
      |B.moment 2 t (fun w => (B.perturbation Xs x w)^2 * K w) -
        (B.lam+1)*(2*B.amplitude*A.radialSquare ξ)| ≤ C / log t := by
  obtain ⟨H, hH, h⟩ := A.perturbation_mark (M := M) hd
  obtain ⟨G, hG⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have hL (w) (hw : w ∈ B.W) : |K w| ≤ |G| :=
    ((norm_eq_abs _).symm.le.trans (hG w hw)).trans (le_abs_self _)
  have hM' : 0 ≤ 2 * M * M := by positivity
  have hH' := mul_nonneg hH hH
  obtain ⟨c₁, he₁, h₁⟩ := A.moment_rate zero_le_one hM' hH'
  obtain ⟨c₂, he₂, h₂⟩ := A.moment_rate (p := 1+1) (by norm_num) hM'
    (mul_nonneg hH' (abs_nonneg G))
  refine ⟨max c₁ c₂, by positivity, ?_⟩
  filter_upwards [h₁, h₂, eventually_gt_atTop 1] with t ht ht' hv Xs x ξ hx
  have hm := h Xs x ξ hx
  have hs := hm.mul hm (by norm_num) (by norm_num) hH
  rw [show (1/2+1/2:ℝ) = 1 by norm_num, ← sq (B.perturbation Xs x), ← sq ξ] at hs
  have hh : A.Mark 1 (2*M*M) (H*H) (fun w => (B.perturbation Xs x w)^2) (ξ^2) := by
    rwa [← Pi.pow_def]
  have h₀ := ht _ _ hh
  have h₁' := ht' _ _ (hh.mul_K hL zero_le_one hH')
  have hp := B.amplitude_pos
  have hl := B.positive_type.1
  rw [← add_assoc B.lam, Gamma_add_one (by positivity : B.lam+1 ≠ 0),
    mul_assoc (B.lam+1), one_add_one_eq_two] at h₁'
  rw [radialSquare, mul_div_cancel₀ _ (by positivity : 2*B.amplitude ≠ 0)]
  exact ⟨h₀.trans (div_le_div_of_nonneg_right (le_max_left _ _) (log_pos hv).le),
    h₁'.trans (div_le_div_of_nonneg_right (le_max_right _ _) (log_pos hv).le)⟩

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b s : ℕ × Ω → ℝ}

/-- Tightness by deterministic estimates on controlled samples.
The tests beyond the control event may use the inverse temperature. -/
theorem tight_on_control (hiid : IsIIDSample q Xs P) {f : ℕ × Ω → ℝ}
    (h : ∀ M D : ℝ, 0 ≤ M → 0 ≤ D → ∃ C : ℝ, ∀ᶠ x in inProbability P,
      A.Control Xs x M D (A.field Xs x) → |f x| ≤ C) : Tight P f := by
  intro ε hε
  obtain ⟨M, hm, D, hd, hc⟩ := A.control hiid (half_pos hε)
  obtain ⟨C, hC⟩ := h M D hm hd
  refine ⟨C, ?_⟩
  filter_upwards [hc, eventually_inProbability.mp hC _ (half_pos hε)] with n hn hn'
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hn').trans_eq (add_halves ε)))
  intro ω hω
  exact or_iff_not_imp_left.mpr fun h' hh => hω.not_ge (hh (not_not.mp h'))

theorem radialSquare_tight (hiid : IsIIDSample q Xs P) :
    Tight P (fun x => A.radialSquare (A.field Xs x)) := by
  apply A.tight_on_control hiid
  intro M D hm hd
  refine ⟨Gamma (B.lam+1) * (T 1 * M^2) / (2*B.amplitude), .of_forall fun x hx => ?_⟩
  have hh := Gamma_pos_of_pos (add_pos B.positive_type.1 one_pos)
  have hp := A.mass_pos
  have ha := B.amplitude_pos
  have hξ : ‖A.field Xs x‖ ≤ M := (pi_norm_le_iff_of_nonneg hm).mpr hx.control.norm
  rw [radialSquare, abs_div, abs_mul, abs_of_pos hh, abs_of_pos (by positivity : 0 < 2*B.amplitude)]
  gcongr
  apply (trace_bound _ _).trans
  rw [sq, sq]
  exact mul_le_mul_of_nonneg_left ((norm_mul_le ..).trans (by gcongr)) hp.le

theorem quadraticScore_tight (hiid : IsIIDSample q Xs P) : Tight P (A.quadraticScore Xs) := by
  have ht := A.score_tight hiid
  unfold quadraticScore
  simp only [varianceForm, sq]
  have hc : Tight P (fun _ => 2) := Tight.bounded (.of_forall fun _ => le_rfl)
  exact (A.radialSquare_tight hiid).sub (hc.mul (ht.mul ht))

private theorem log_bound {e l c : ℝ} (hl : 0 < l) (he : |e| ≤ c / l) :
    |e * l| ≤ c := by
  rw [abs_mul, abs_of_pos hl]
  exact (le_div_iff₀ hl).mp he

/-- Logarithmic rates for the first two signed perturbation
moments at any diverging adaptive effective sample size. -/
theorem linear_errors (hiid : IsIIDSample q Xs P) (hs : Tendsto s (inProbability P) atTop) :
    Tight P (fun x => (B.moment (1/2) (s x) (B.perturbation Xs x) -
      2*B.amplitude*A.score Xs x) * log (s x)) ∧
    Tight P (fun x => (B.moment (1/2+1) (s x) (fun w => B.perturbation Xs x w * K w) -
      (B.lam+1/2)*(2*B.amplitude*A.score Xs x)) * log (s x)) := by
  have he (x) : 2*B.amplitude*A.score Xs x = A.responseCoefficient (A.field Xs x) := by
    rw [score, correction_eq, mul_div_cancel₀ _ (by have := B.amplitude_pos; positivity)]
  simp only [he]
  constructor
  · apply A.tight_on_control hiid
    intro M D hm hd
    obtain ⟨C, _, hC⟩ := A.expansion (Ω := Ω) hm hd
    refine ⟨C, ?_⟩
    filter_upwards [hs.eventually hC, hs.eventually_gt_atTop 1] with x hx ht hc
    exact log_bound (log_pos ht) (hx Xs x _ hc).fluctuation
  apply A.tight_on_control hiid
  intro M D hm hd
  obtain ⟨C, _, hC⟩ := A.expansion (Ω := Ω) hm hd
  refine ⟨C, ?_⟩
  filter_upwards [hs.eventually hC, hs.eventually_gt_atTop 1] with x hx ht hc
  exact log_bound (log_pos ht) (hx Xs x _ hc).mixed

/-- The same rates hold for the two quadratic moments. -/
theorem square_errors (hiid : IsIIDSample q Xs P) (hs : Tendsto s (inProbability P) atTop) :
    Tight P (fun x => (B.moment 1 (s x) (fun w => (B.perturbation Xs x w)^2) -
      2*B.amplitude*A.radialSquare (A.field Xs x)) * log (s x)) ∧
    Tight P (fun x => (B.moment 2 (s x) (fun w => (B.perturbation Xs x w)^2 * K w) -
      (B.lam+1)*(2*B.amplitude*A.radialSquare (A.field Xs x))) * log (s x)) := by
  constructor
  · apply A.tight_on_control hiid
    intro M D hm hd
    obtain ⟨C, _, hC⟩ := A.square_expansion (Ω := Ω) hm hd
    refine ⟨C, ?_⟩
    filter_upwards [hs.eventually hC, hs.eventually_gt_atTop 1] with x hx ht hc
    exact log_bound (log_pos ht) (hx Xs x _ hc).1
  apply A.tight_on_control hiid
  intro M D hm hd
  obtain ⟨C, _, hC⟩ := A.square_expansion (Ω := Ω) hm hd
  refine ⟨C, ?_⟩
  filter_upwards [hs.eventually hC, hs.eventually_gt_atTop 1] with x hx ht hc
  exact log_bound (log_pos ht) (hx Xs x _ hc).2

include A in
/-- Cubic Taylor remainder, on the full vanishing temperature
range. The effective sample size need only diverge. -/
theorem cubic (hiid : IsIIDSample q Xs P) (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto s (inProbability P) atTop) (he : ∀ x, s x = x.1 * b x)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    Tight P (fun x => (raw B Xs x (s x) j k r -
      (linear B Xs x (s x) (b x) j k r + b x * quadratic B Xs x (s x) j k r)) /
      (b x * √(b x))) := by
  apply A.tight_on_control hiid
  intro M D hm hd
  let H := 1728 * D * (D+1) * exp D
  have hH : 0 ≤ H := by unfold H; positivity
  have h := B.population_scaled hs tendsto_const_nhds (show (0:ℝ) < 1/2 by norm_num)
  let R := B.amplitude * (1/2 : ℝ) ^ (-B.lam) + 1
  refine ⟨H * R, ?_⟩
  filter_upwards [hs.eventually_gt_atTop 1, hb.eventually_le_const zero_lt_one,
    h.eventually_le_const (show B.amplitude * (1/2 : ℝ) ^ (-B.lam) < R from
      lt_add_one _)] with x ht hb' hv hc
  have bp := pos_of_mul_pos_right ((zero_lt_one.trans ht).trans_eq (he x)) (Nat.cast_nonneg _)
  rw [abs_div, abs_of_pos (by positivity : 0 < b x * √(b x)), div_le_iff₀ (by positivity)]
  refine (integrated_two hc.valid hc.deviation hd bp.le hb' (he x) ht hj hk hr).trans ?_
  refine (mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ H * b x * √(b x))).trans_eq ?_
  ring

/-- The quadratic term is universal throughout the annealing
range after subtracting the exact linear response. -/
theorem quadratic_limit (hiid : IsIIDSample q Xs P) (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto s (inProbability P) atTop) (he : ∀ x, s x = x.1 * b x)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    Tendsto (fun x => (raw B Xs x (s x) j k r - linear B Xs x (s x) (b x) j k r) / b x -
      (j + k * (B.lam+1) - 2*r) * B.amplitude * A.radialSquare (A.field Xs x))
        (inProbability P) (𝓝 0) := by
  have hv := hb.sqrt
  rw [sqrt_zero] at hv
  have h₃ := (A.cubic hiid hb hs he hj hk hr).mul_vanishing hv
  obtain ⟨h₁, h₂⟩ := A.square_errors hiid hs
  have hl := tendsto_log_atTop.comp hs
  have hz := h₃.add ((h₁.mul_vanishing
    (tendsto_const_nhds (x := j/2-r) |>.div_atTop hl)).add
      (h₂.mul_vanishing (tendsto_const_nhds (x := k/2) |>.div_atTop hl)))
  simp only [add_zero] at hz
  refine hz.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 1] with x ht
  have hl' := log_pos ht
  have bp := pos_of_mul_pos_right ((zero_lt_one.trans ht).trans_eq (he x)) (Nat.cast_nonneg _)
  simp only [Function.comp_apply, quadratic]
  field_simp
  ring

end Atlas

/-- Use the limiting face response even in the linear term, retaining
the exact population slope. The required scale is √β log(nβ) → ∞. -/
structure ResponseWindow (l : Filter (ℕ × Ω)) (b : ℕ × Ω → ℝ) : Prop where
  zero : Tendsto b l (𝓝 0)
  scale : Tendsto (fun x => x.1 * b x) l atTop
  precision : Tendsto (fun x => (1 / log (x.1 * b x)) / √(b x)) l (𝓝 0)

namespace ResponseWindow

variable {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ}

theorem pos (h : ResponseWindow l b) : ∀ᶠ x in l, 0 < b x := by
  filter_upwards [h.scale.eventually_gt_atTop 0] with x hx
  exact pos_of_mul_pos_right hx (Nat.cast_nonneg _)

theorem of_growth (hz : Tendsto b l (𝓝 0))
    (hg : Tendsto (fun x => √(b x) * log (x.1 * b x)) l atTop) :
    ResponseWindow l b := by
  refine ⟨hz, tendsto_atTop_mono' l ?_ hg, ?_⟩
  · filter_upwards [hg.eventually_gt_atTop 0, hz.eventually_le_const zero_lt_one] with x hx h
    have he := pos_of_mul_pos_right hx (sqrt_nonneg _)
    exact (mul_le_of_le_one_left he.le (sqrt_le_one.mpr h)).trans
      (log_le_self (mul_nonneg (Nat.cast_nonneg _) (by
        exact (sqrt_pos.mp (pos_of_mul_pos_left hx he.le)).le)))
  simpa only [div_div_eq_mul_div, div_div, mul_comm] using
    (tendsto_const_nhds (x := (1:ℝ))).div_atTop hg

theorem of_wbic (h : WBICWindow l b) : ResponseWindow l b := by
  obtain ⟨R, _, hR⟩ := h.rate
  have hh := h.zero.sqrt.const_mul R
  rw [sqrt_zero, mul_zero] at hh
  refine ⟨h.zero, h.scale, squeeze_zero' ?_ ?_ hh⟩
  · filter_upwards [h.scale.eventually_gt_atTop 1] with x hx
    exact div_nonneg (one_div_nonneg.mpr (log_pos hx).le) (sqrt_nonneg _)
  filter_upwards [hR, h.pos] with x hx hp
  rw [div_le_iff₀ (sqrt_pos.mpr hp), mul_assoc, ← sq, sq_sqrt hp.le]
  exact (le_add_of_nonneg_left hp.le).trans hx

end ResponseWindow

namespace Atlas

open Perturbation

variable {B Xs x} [IsProbabilityMeasure q] [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] (A : B.Atlas) {b : ℕ × Ω → ℝ}

local notation "τ" => fun x : ℕ × Ω => (Nat.cast (Prod.fst x):ℝ) * b x

include A in
/-- Use the actual population normalization, including the lower
poles, without assuming a rate of convergence of the temperature. -/
theorem base_response (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => (B.moment 0 (τ x) 1 - B.amplitude) / √(b x)) (inProbability P)
      (𝓝 0) := by
  obtain ⟨c, _, hc⟩ := A.unit_rate
  have hh := hb.precision.const_mul c
  rw [mul_zero] at hh
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ =>
    norm_nonneg _) ?_ hh)
  filter_upwards [hb.scale.eventually hc] with x hx
  rw [← A.amplitude_eq] at hx
  rw [sub_zero, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), moment_zero,
    ← mul_div_assoc, ← mul_div_assoc, mul_one]
  exact div_le_div_of_nonneg_right hx (sqrt_nonneg _)

theorem raw_response (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    Tendsto (fun x => (raw B Xs x (τ x) j k r -
       (j * B.moment 0 (τ x) 1 + k * B.moment 1 (τ x) K) -
       (2*(j-r) + k*(2*B.lam+1)) * √(b x) * B.amplitude * A.score Xs x) / b x -
       (j + k*(B.lam+1) - 2*r) * B.amplitude * A.radialSquare (A.field Xs x))
      (inProbability P) (𝓝 0) := by
  have h := A.quadratic_limit hiid hb.zero hb.scale (fun _ => rfl) hj hk hr
  obtain ⟨h₁, h₂⟩ := A.linear_errors hiid hb.scale
  have hr' := h.add (((h₁.mul_vanishing hb.precision).const_mul (j-r)).add
    ((h₂.mul_vanishing hb.precision).const_mul k))
  simp only [mul_zero, add_zero] at hr'
  refine hr'.congr' ?_
  filter_upwards [hb.pos, hb.scale.eventually_gt_atTop 1] with x hx hs
  have hl := log_pos hs
  simp only [linear]
  generalize hv : √(b x) = v
  have hp := sq_sqrt hx.le
  rw [hv] at hp
  have hp' : 0 < v := hv ▸ sqrt_pos.mpr hx
  rw [← hp] at hl ⊢
  field_simp
  ring

private theorem normalize {z v : ℝ} (hz : 0 < z) (hv : 0 < v)
    (R j k S c A H d V : ℝ) :
    (((R - (j*z + k*S) - c*v*A*H) / v^2 - d*A*V) -
      (c * (H*((z-A)/v)) + d * (V*(z-A)))) / z =
      (R/z - (j+k*(S/z)) - c*v*H) / v^2 - d*V := by
  field_simp
  ring

/-- Complete normalized expansion with the exact deterministic
population slope. In particular the pole term has not been hidden
in the second-order error. -/
theorem normalized_response (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b)
    (hj : |j| ≤ 1) (hk : |k| ≤ 1) (hr : |r| ≤ 1) :
    Tendsto (fun x => (raw B Xs x (τ x) j k r / B.moment 0 (τ x) 1 -
      (j + k * B.populationSlope (τ x)) -
      (2*(j-r) + k*(2*B.lam+1)) * √(b x) * A.score Xs x) / b x -
      (j + k*(B.lam+1) - 2*r) * A.radialSquare (A.field Xs x))
      (inProbability P) (𝓝 0) := by
  have hz : Tendsto (fun x => B.moment 0 (τ x) 1) (inProbability P) (𝓝 B.amplitude) := by
    simpa only [B.moment_zero, Function.comp_def] using B.amplitude_limit.comp hb.scale
  have ha := hz.sub_const B.amplitude
  rw [sub_self] at ha
  have h₁ := (A.score_tight hiid).mul_vanishing (A.base_response hb)
  have h₂ := (A.radialSquare_tight hiid).mul_vanishing ha
  have h := ((A.raw_response hiid hb hj hk hr).sub
    ((h₁.const_mul (2*(j-r) + k*(2*B.lam+1))).add
      (h₂.const_mul (j + k*(B.lam+1) - 2*r)))).div hz B.amplitude_pos.ne'
  simp only [mul_zero, add_zero, sub_zero, zero_div] at h
  refine h.congr' ?_
  filter_upwards [hb.pos, hz.eventually_const_lt B.amplitude_pos] with x hx hv
  simp only [Pi.div_apply, populationSlope]
  have he := normalize hv (sqrt_pos.mpr hx)
  simp only [sq_sqrt hx.le] at he
  exact he _ _ _ _ _ _ _ _ _

end Atlas

variable {B} {b : ℕ × Ω → ℝ} {l : Filter (ℕ × Ω)}

theorem ResponseWindow.slope (h : ResponseWindow l b) (B : Basin q) [IsProbabilityMeasure q] :
    Tendsto (fun x => (B.populationSlope (x.1*b x) - B.lam) / √(b x)) l (𝓝 0) := by
  have ht := (B.populationSlope_limit.comp h.scale).mul h.precision
  rw [mul_zero] at ht
  refine ht.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1] with x hx
  simp only [Function.comp_def]
  have := log_pos hx
  field_simp

end Rati.SLT.Phase.Basin
