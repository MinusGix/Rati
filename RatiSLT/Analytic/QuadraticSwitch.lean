/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PairInfluence
import RatiSLT.Analytic.Contact

/-!
# A third scale for the global phase boundary

The large-charge crossing first moves with the empirical reference
contrast. On replacing the population references by the empirical
ones, the residual location error has terms at scales √β and β.
They are determined by the one- and two-observation influences.
Here β is the actual crossing power. No sample splitting is involved.

The only assumptions on the proposed log prior advantage s are a
cooling window for s/n and the usual second-moment contrast for the
two basins. We retain the exact fitted location and the exact local
population integrals. No estimate of a derivative is obtained by
formally differentiating a stochastic remainder.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Set ProbabilityTheory Real SingularLearningTheory
open Diagram

variable {Ω : Type*} {l : Filter (ℕ × Ω)} {s b v : ℕ × Ω → ℝ}

namespace ResponseWindow

theorem growth (h : ResponseWindow l b) :
    Tendsto (fun x => √(b x) * log (x.1*b x)) l atTop := by
  have ht : Tendsto (fun x => (1 / log (x.1*b x)) / √(b x)) l (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨h.precision, ?_⟩
    filter_upwards [h.pos, h.scale.eventually_gt_atTop 1] with x hp ht
    exact div_pos (one_div_pos.mpr (log_pos ht)) (sqrt_pos.mpr hp)
  refine (tendsto_inv_nhdsGT_zero.comp ht).congr fun x => ?_
  simp only [Function.comp_apply, div_eq_mul_inv, mul_inv, inv_inv, one_mul, mul_comm]

theorem congr (h : ResponseWindow l b) (he : b =ᶠ[l] v) :
    ResponseWindow l v := by
  refine ⟨h.zero.congr' he, h.scale.congr' ?_, h.precision.congr' ?_⟩ <;>
    filter_upwards [he] with x hx <;> rw [hx]

/-- The power may be multiplied by a random factor converging in
probability to a positive constant. -/
theorem rescale (h : ResponseWindow l b) {a : ℝ} (ha : 0 < a)
    (hv : Tendsto v l (𝓝 a)) : ResponseWindow l (fun x => b x * v x) := by
  have hz := h.zero.mul hv
  rw [zero_mul] at hz
  refine of_growth hz ?_
  have hx := hz.sqrt.mul (hv.log ha.ne')
  rw [sqrt_zero, zero_mul] at hx
  have ht := (h.growth.atTop_mul_pos (sqrt_pos.mpr ha) hv.sqrt).atTop_add hx
  refine ht.congr' ?_
  filter_upwards [h.pos, h.scale.eventually_gt_atTop 0, hv.eventually_const_lt ha] with x hp ht hu
  rw [← mul_assoc (x.1:ℝ), log_mul (ne_of_gt ht) hu.ne', sqrt_mul hp.le]
  ring

theorem effective (h : ResponseWindow l (fun x => s x / x.1))
    (hn : Tendsto Prod.fst l atTop) : Tendsto s l atTop := by
  refine h.scale.congr' ?_
  filter_upwards [hn.eventually_gt_atTop 0] with x hx
  exact mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)

theorem at_root (h : ResponseWindow l (fun x => s x / x.1))
    (hn : Tendsto Prod.fst l atTop) {a : ℝ} (ha : 0 < a)
    (hv : Tendsto (fun x => v x / s x) l (𝓝 a)) :
    ResponseWindow l (fun x => v x / x.1) := by
  refine (h.rescale ha hv).congr ?_
  filter_upwards [(h.effective hn).eventually_gt_atTop 0] with x hx
  rw [mul_comm, div_mul_div_cancel₀ (ne_of_gt hx)]

end ResponseWindow

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B C : Basin q} {Xs : ℕ → Ω → X}

/-- Empirical high switch expressed as a likelihood power. -/
def rootPower (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.empiricalRoot C Xs s x / x.1

/-- Signed displacement in β units, with the empirical reference
fluctuation already absorbed by the fitted root. -/
def fineMove (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (B.loss-C.loss) *
    ((B.empiricalRoot C Xs s x - B.fittedRoot C Xs s x) / B.rootPower C Xs s x)

theorem slope_at_infinity (B : Basin q) : Tendsto B.populationSlope atTop (𝓝 B.lam) := by
  have h := (B.populationSlope_limit.div_atTop tendsto_log_atTop).add_const B.lam
  rw [zero_add] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  rw [mul_div_cancel_left₀ _ (log_pos ht).ne', sub_add_cancel]

theorem fitted_derivative (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω)
    {t : ℝ} (ht : 1 < t) :
    HasDerivAt (B.fitted Xs x) (B.fit Xs x + B.populationSlope t / t) t := by
  have he : B.fitted Xs x = B.curve (excessLoss q B.p B.w₀) (B.fit Xs x) := by
    ext u
    rw [fitted_eq, population_eq]
    rfl
  have hp := zero_lt_one.trans ht
  have h : B.populationSlope t / t = B.tiltedMean (excessLoss q B.p B.w₀) t := by
    rw [B.populationSlope_eq ht, B.population_eq, tiltedMean, div_right_comm,
      mul_div_cancel_left₀ _ hp.ne']
  rw [h, he]
  exact deriv_curve (B := B) B.standing.conditionI.continuousOn_K _ _

theorem fittedDiagram_derivative (B C : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω)
    {t : ℝ} (ht : 1 < t) :
    deriv (B.fittedDiagram C Xs x) t = B.fit Xs x - C.fit Xs x +
      (B.populationSlope t - C.populationSlope t) / t := by
  rw [fittedDiagram, ((B.fitted_derivative Xs x ht).sub (C.fitted_derivative Xs x ht)).deriv]
  ring

theorem fitted_chord_bound (B C : Basin q) :
    ∃ M > (0:ℝ), ∃ T : ℝ, ∀ (u v : ℝ), T ≤ u → T ≤ v → v ≤ 4*u →
      ∀ (Xs : ℕ → Ω → X) (x : ℕ × Ω), Differentiable ℝ (B.fittedDiagram C Xs x) →
      |chord (B.fittedDiagram C Xs x) u v - (B.fit Xs x - C.fit Xs x)| ≤ M / log v := by
  let m := |B.lam - C.lam| + 1
  have hm : 0 < m := by unfold m; positivity
  have ht := (B.slope_at_infinity.sub C.slope_at_infinity).abs
  obtain ⟨T, hT⟩ := eventually_atTop.1 ((eventually_gt_atTop 1).and
    (ht.eventually_le_const (show |B.lam-C.lam| < m from lt_add_one _)))
  refine ⟨4*m, by positivity, T, ?_⟩
  intro u v hu hv hc Xs x hd
  obtain ⟨w, hw, _, he⟩ := chord_eq hd u v
  obtain ⟨hw', he'⟩ := hT w ((le_min hu hv).trans hw)
  have hp := (hT _ hv).1
  have h₀ := zero_lt_one.trans hw'
  have h₁ : v ≤ 4*w := by
    have h₂ : v/4 ≤ min u v := le_min (by linarith) (by linarith)
    linarith
  rw [he, B.fittedDiagram_derivative C Xs x hw', add_sub_cancel_left, abs_div, abs_of_pos h₀,
    div_le_div_iff₀ h₀ (log_pos hp)]
  refine (mul_le_mul he' ((log_le_self (zero_lt_one.trans hp).le).trans h₁)
    (log_pos hp).le hm.le).trans_eq ?_
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

namespace Contest

variable (h : B.Contest C Xs P)

local notation "u" => B.fittedRoot C Xs s
local notation "τ" => B.empiricalRoot C Xs s
local notation "β" => B.rootPower C Xs s
local notation "D" => B.loss-C.loss

include h

theorem root_window (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    ResponseWindow (inProbability P) β := by
  have hd := sub_pos.mpr h.gap
  refine hs.at_root horizon (one_div_pos.mpr hd) ?_
  exact ((diagram_limit h.iid h.left h.right).high_limit hd (hs.effective horizon)).2

/-- A dominance bound on the two reference-adjusted roots. -/
theorem roots_comparable (hs : Tendsto s (inProbability P) atTop) :
    ∀ᶠ x in inProbability P, τ x ≤ 4 * u x := by
  have hp := sub_pos.mpr h.gap
  obtain ⟨R, hR⟩ := h.fitted_limit.high hp
  obtain ⟨S, hS⟩ := (diagram_limit h.iid h.left h.right).high hp
  filter_upwards [hR, hS, hs.eventually_ge_atTop R, hs.eventually_ge_atTop S] with x hx hy hr ht
  have hu : s x / D / 2 < u x := (hx _ hr).2.1
  have hv : τ x < 2 * (s x / D) := (hy _ ht).2.2
  linarith

/-- Exact reduction of a displacement to log odds at the empirical
root. The formula also holds when the two roots coincide. -/
theorem root_identity (hs : Tendsto s (inProbability P) atTop) :
    ∀ᶠ x in inProbability P,
      chord (B.fittedDiagram C Xs x) (u x) (τ x) * (τ x-u x) =
        B.centeredOdds C Xs β x := by
  have hp := sub_pos.mpr h.gap
  obtain ⟨R, hR⟩ := h.fitted_limit.high hp
  obtain ⟨S, hS⟩ := (diagram_limit h.iid h.left h.right).high hp
  filter_upwards [hR, hS, hs.eventually_ge_atTop R, hs.eventually_ge_atTop S,
    (B.tempering_invLog h.iid one_pos).valid, (C.tempering_invLog h.iid one_pos).valid,
    horizon.eventually_gt_atTop 0] with x hx hy hr ht hv hw hn
  have ha : B.fittedDiagram C Xs x (u x) = s x := (hx _ hr).1.value
  have hf : B.sampleDiagram C Xs x (τ x) = s x := (hy _ ht).1.value
  have hn' : (x.1:ℝ) ≠ 0 := by positivity
  rw [chord_mul, ha, ← hf, centeredOdds, rootPower, mul_div_cancel₀ _ hn',
    log_div (hv.positive _).ne' (B.population_pos _).ne',
    log_div (hw.positive _).ne' (C.population_pos _).ne']
  simp only [fittedDiagram, sampleDiagram, Pi.sub_apply]
  linarith only [hv.sample_error hn (τ x), hw.sample_error hn (τ x)]

/-- Accuracy needed to replace the fitted chord by the population
loss gap. This only requires an estimate on the population slope.
The empirical training derivative can be much harder to control. -/
theorem chord_precision (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    Tendsto (fun x => (D - chord (B.fittedDiagram C Xs x) (u x) (τ x)) / √(β x))
      (inProbability P) (𝓝 0) := by
  have ht := hs.effective horizon
  have hb := h.root_window hs
  have hp := sub_pos.mpr h.gap
  have hu : Tendsto u (inProbability P) atTop := (h.fitted_limit.high_limit hp ht).1
  have hv : Tendsto τ (inProbability P) atTop :=
    ((diagram_limit h.iid h.left h.right).high_limit hp ht).1
  have h₁ : Tendsto (fun x => (D - (B.fit Xs x - C.fit Xs x)) / √(β x))
      (inProbability P) (𝓝 0) := by
    refine (h.fit_tight.mul_vanishing
      ((tendsto_sqrt_atTop.comp hv).inv_tendsto_atTop)).congr' ?_
    filter_upwards [horizon.eventually_gt_atTop 0] with x hx
    simp only [fitNoise, Pi.inv_apply, Function.comp_def, rootPower,
      sqrt_div' _ (Nat.cast_nonneg _), div_div_eq_mul_div]
    ring
  have h₂ : Tendsto (fun x => (chord (B.fittedDiagram C Xs x) (u x) (τ x) -
      (B.fit Xs x - C.fit Xs x)) / √(β x)) (inProbability P) (𝓝 0) := by
    obtain ⟨M, _, T, hT⟩ := fitted_chord_bound (Ω := Ω) B C
    have hh := hb.precision.const_mul M
    rw [mul_zero] at hh
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ =>
      norm_nonneg _) ?_ hh)
    filter_upwards [hu.eventually_ge_atTop T, hv.eventually_ge_atTop T,
      h.roots_comparable ht, h.fitted_limit.regular, horizon.eventually_gt_atTop 0]
      with x ha hc hcomp hd hn
    have he : x.1 * β x = τ x := mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)
    rw [sub_zero, norm_eq_abs, abs_div, abs_of_nonneg (sqrt_nonneg _), he, ← mul_div_assoc,
      ← mul_div_assoc, mul_one]
    exact div_le_div_of_nonneg_right (hT _ _ ha hc hcomp Xs x hd) (sqrt_nonneg _)
  have he := h₁.sub h₂
  rw [sub_zero] at he
  exact he.congr fun x => by ring

/-- The leading correction in square-root units is tight even
before either of the two influence tests is performed. -/
theorem move_tight (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    Tight P (fun x => (τ x-u x)/√(β x)) := by
  have ht := h.singular_limit A F (hs.effective horizon) hs.zero
  have hd := sub_pos.mpr h.gap
  have hh : Tight P (fun _ => 2) := Tight.bounded (.of_forall fun _ => le_rfl)
  have hu := (Tight.of_tendsto_zero ht).add
    ((A.score_tight h.iid).sub (F.score_tight h.iid))
  refine (hh.mul (hu.div_const hd)).congr (.of_forall fun x => ?_)
  simp only [singularMove, sub_add_cancel, rootPower, mul_div_cancel_left₀ _ hd.ne']
  ring

theorem fine_error (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    Tendsto (fun x => B.fineMove C Xs s x - B.centeredOdds C Xs β x / β x)
      (inProbability P) (𝓝 0) := by
  refine ((h.move_tight A F hs).mul_vanishing (h.chord_precision hs)).congr' ?_
  filter_upwards [h.root_identity (hs.effective horizon), (h.root_window hs).pos] with x hx hp
  rw [← hx, div_mul_div_comm, mul_self_sqrt hp.le, fineMove]
  ring

/-- Full location through order β at the empirical crossing power.
The two scores are always evaluated on the very same observations. -/
theorem root_expansion (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    Tendsto (fun x => B.fineMove C Xs s x -
      (2 * (A.score Xs x - F.score Xs x) / √(β x) +
        (A.quadraticScore Xs x - F.quadraticScore Xs x))) (inProbability P) (𝓝 0) := by
  have ht := (h.fine_error A F hs).add (A.centeredOdds_limit F h.iid (h.root_window hs))
  rw [add_zero] at ht
  exact ht.congr fun _ => by ring

/-- The fitted root captures the switch to oₚ(β) iff both intrinsic
kernels agree. No nonzero deterministic bias can replace either term. -/
theorem fine_iff (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) (d : ℝ) :
    Tendsto (B.fineMove C Xs s) (inProbability P) (𝓝 d) ↔
      A.influence =ᵐ[q] F.influence ∧
      Function.uncurry A.pair.val =ᵐ[q.prod q] Function.uncurry F.pair.val ∧ d = 0 :=
  A.deterministic_iff F h.iid (h.root_window hs) two_ne_zero (h.root_expansion A F hs) d

/-- Exact third scale conditional on cancellation of the linear
response. The quadratic term is the same as for WBIC. -/
theorem pair_move (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1))
    (he : A.influence =ᵐ[q] F.influence) :
    Tendsto (fun x => B.fineMove C Xs s x -
      (A.quadraticScore Xs x - F.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  refine (h.root_expansion A F hs).congr' ?_
  filter_upwards [A.same_scores F h.iid he] with x hx
  rw [hx, sub_self, mul_zero, zero_div, zero_add]

end Contest

/-- At the high switch the deterministic complexity is smaller
than the scale t√β. This bound also applies to multiplicity ties. -/
theorem complexity_log_rate (B : Basin q) :
    Tendsto (fun t => B.complexity t * log t / t) atTop (𝓝 0) := by
  have h₂ : Tendsto (fun t => log t ^ 2 / t) atTop (𝓝 0) := by
    simpa using tendsto_pow_log_div_mul_add_atTop 1 0 2 one_ne_zero
  have ht := ((h₂.const_mul B.lam).sub
    (((Profile.log_div.comp tendsto_log_atTop).mul h₂).const_mul ((B.m:ℝ)-1))).sub
      (Profile.log_div.const_mul (log B.amplitude))
  simp only [mul_zero, sub_zero, Function.comp_def] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with t ht
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  rw [B.complexity_eq ht]
  field_simp

theorem effective_error (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) (fun x => v x / x.1)) :
    Tendsto (fun x => (B.sampleEnergy Xs x (v x) - v x * B.fit Xs x) /
      (v x * √(v x / x.1))) (inProbability P) (𝓝 0) := by
  have hv := hb.effective horizon
  have hh := (((B.sample_error hiid hv hb.zero).mul (Profile.log_div.comp hv)).add
    (B.complexity_log_rate.comp hv)).mul hb.precision
  simp only [zero_mul, add_zero] at hh
  refine hh.congr' ?_
  filter_upwards [hv.eventually_gt_atTop 1, horizon.eventually_gt_atTop 0] with x hx hn
  have hpos := zero_lt_one.trans hx
  have hl := log_pos hx
  simp only [Function.comp_apply, mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)]
  field_simp
  ring

namespace Contest

variable (h : B.Contest C Xs P)

local notation "u" => B.fittedRoot C Xs s
local notation "τ" => B.empiricalRoot C Xs s
local notation "β" => B.rootPower C Xs s
local notation "D" => B.loss-C.loss

include h

/-- Replacing the crossing power by its population leading term
changes the square-root correction by oₚ(β), even with adaptive s. -/
theorem power_precision (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    Tendsto (fun x => (D * τ x/s x - 1) / √(β x)) (inProbability P) (𝓝 0) := by
  have ht := hs.effective horizon
  have hb := h.root_window hs
  have hp := sub_pos.mpr h.gap
  have hd := diagram_limit h.iid h.left h.right
  obtain ⟨S, hS⟩ := hd.high hp
  obtain ⟨hv, hr⟩ := hd.high_limit hp ht
  have ha := h.fit_tight.mul_vanishing ((tendsto_sqrt_atTop.comp hv).inv_tendsto_atTop)
  have he := ((ha.sub (B.effective_error h.iid hb)).add (C.effective_error h.iid hb)).mul hr
  rw [sub_zero, add_zero, zero_mul] at he
  refine he.congr' ?_
  filter_upwards [hS, ht.eventually_ge_atTop S, ht.eventually_gt_atTop 0,
    hv.eventually_gt_atTop 0, horizon.eventually_gt_atTop 0] with x hx h₁ h₂ h₃ hn
  have hf : B.sampleEnergy Xs x (τ x) - C.sampleEnergy Xs x (τ x) = s x := (hx _ h₁).1.value
  change 0 < τ x at h₃
  change 0 < x.1 at hn
  have he : B.sampleEnergy Xs x (τ x) = s x + C.sampleEnergy Xs x (τ x) :=
    sub_eq_iff_eq_add.mp hf
  simp only [fitNoise, rootPower, Function.comp_apply, Pi.inv_apply, empiricalRoot] at he h₃ ⊢
  rw [he, sqrt_div' _ (Nat.cast_nonneg _)]
  field_simp
  ring

omit h in
private theorem change_power {w b r : ℝ} (hw : 0 < w) (hb : 0 < b)
    (he : r = w / b) (L H Q : ℝ) :
    (L / w - (2*H/√w+Q))*r + Q*(r-1) +
      2*(H*((r-1)/√w * (1-1/(1+√r)))) = L / b - (2*H/√b+Q) := by
  have hr : 0 < r := he ▸ div_pos hw hb
  have hh : √r / √w = 1 / √b := by
    rw [he, sqrt_div hw.le, div_right_comm, div_self (sqrt_pos.mpr hw).ne']
  have hi : (r-1)*(1-1/(1+√r)) = r-√r := by
    field_simp
    nlinarith [sq_sqrt hr.le]
  have hv : L / w*r = L / b := by rw [he, div_mul_div_cancel₀ hw.ne']
  rw [show (r-1)/√w*(1-1/(1+√r)) = r/√w - 1/√b by
    rw [div_mul_eq_mul_div, hi, sub_div, hh]]
  linear_combination hv

/-- Nonimplicit form of the third-scale expansion. We can use
the proposal s/(nd) throughout in place of the observed crossing
power. This retains vanishing error in units of the proposal. -/
theorem proposed_expansion (A : B.Atlas) (F : C.Atlas)
    (hs : ResponseWindow (inProbability P) (fun x => s x / x.1)) :
    let b (x : ℕ × Ω) := s x / x.1 / D
    Tendsto (fun x => D * (τ x-u x) / b x -
      (2 * (A.score Xs x - F.score Xs x) / √(b x) +
        (A.quadraticScore Xs x - F.quadraticScore Xs x))) (inProbability P) (𝓝 0) := by
  let r (x : ℕ × Ω) := D * τ x / s x
  have hd := sub_pos.mpr h.gap
  have ht := hs.effective horizon
  have hb := h.root_window hs
  have hv := h.power_precision hs
  have hr : Tendsto r (inProbability P) (𝓝 1) := by
    have hh := (hv.mul hb.zero.sqrt).add_const 1
    rw [zero_mul, zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [hb.pos] with x hx
    rw [div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne', sub_add_cancel]
  have h₁ := ((A.quadraticScore_tight h.iid).sub (F.quadraticScore_tight h.iid)).mul_vanishing
    (show Tendsto (fun x => r x-1) (inProbability P) (𝓝 0) from by
      simpa only [sub_self] using hr.sub_const 1)
  have hh := (tendsto_const_nhds (x := (1:ℝ))).div (hr.sqrt.const_add 1) (by positivity)
  have h₂ := hv.mul (hh.const_sub 1)
  rw [zero_mul] at h₂
  have hu := (((h.root_expansion A F hs).mul hr).add h₁).add
    ((((A.score_tight h.iid).sub (F.score_tight h.iid)).mul_vanishing h₂).const_mul 2)
  simp only [zero_mul, add_zero, mul_zero, Pi.div_apply] at hu
  refine hu.congr' ?_
  filter_upwards [hb.pos, hs.pos, horizon.eventually_gt_atTop 0] with x hx hy hn
  have he : r x = β x / (s x / x.1 / D) := by
    change 0 < x.1 at hn
    simp only [r, rootPower]
    field_simp
  simp only [fineMove, ← mul_div_assoc]
  exact change_power hx (div_pos hy hd) he _ _ _

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_fineMove {n : ℕ} (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.fineMove C Xs s (n, ω)) P := by
  have hm := B.measurable_empiricalRoot C h.iid s n hs
  exact ((hm.sub (B.measurable_fittedRoot C h.iid hs)).div
    (hm.div_const (n:ℝ))).const_mul _

end Contest

end Rati.SLT.Phase.Basin
