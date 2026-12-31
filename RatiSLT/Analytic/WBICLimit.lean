/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Quadratic

/-!
# The order-one term in WBIC

Writing H for the linear correction and Q for half the limiting
radial variance of the empirical field, the two scaled Gibbs errors
differ from the exact population slope divided by β by

    ± (H/√β + Q) + oₚ(1).

The signs are negative for training, positive for generalization.
In the WBIC window the deterministic term is
λ/β − (m−1)/(β log n) up to oₚ(1). Thus a bounded random remainder
is replaced by an explicit nonpositive correction to WBIC, including
at singularities whose linear correction vanishes.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Set Real ProbabilityTheory SingularLearningTheory
open Perturbation

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b H V Z S N : ℕ × Ω → ℝ}

/-- Taylor data for the ratio of the empirical and population
partition functions, after removing their respective references. -/
structure PartitionExpansion (P : Measure Ω) [IsProbabilityMeasure P]
    (b H V Z : ℕ × Ω → ℝ) : Prop where
  pos : ∀ᶠ x in inProbability P, 0 < b x
  small : Tendsto b (inProbability P) (𝓝 0)
  first : Tight P H
  second : Tight P V
  expansion : Tendsto (fun x => (Z x - 1 - 2 * √(b x) * H x) / b x - V x)
    (inProbability P) (𝓝 0)

namespace PartitionExpansion

variable (h : PartitionExpansion P b H V Z)

include h

theorem linear : Tendsto (fun x => (Z x-1)/√(b x) - 2*H x) (inProbability P) (𝓝 0) := by
  have hs := h.small.sqrt
  rw [sqrt_zero] at hs
  have he := ((Tight.of_tendsto_zero h.expansion).add h.second).mul_vanishing hs
  refine he.congr' ?_
  filter_upwards [h.pos] with x hx
  rw [sub_add_cancel]
  generalize hv : √(b x) = v
  have hh := sq_sqrt hx.le
  rw [hv] at hh
  have hp : 0 < v := hv ▸ sqrt_pos.mpr hx
  rw [← hh]
  field_simp

theorem tight : Tight P (fun x => (Z x-1)/√(b x)) := by
  have hc : Tight P (fun _ => 2) := Tight.bounded (.of_forall fun _ => le_rfl)
  exact ((Tight.of_tendsto_zero h.linear).add (hc.mul h.first)).congr
    (.of_forall fun _ => sub_add_cancel _ _)

theorem one : Tendsto Z (inProbability P) (𝓝 1) := by
  have hs := h.small.sqrt
  rw [sqrt_zero] at hs
  have hz := (h.tight.mul_vanishing hs).add_const 1
  rw [zero_add] at hz
  refine hz.congr' ?_
  filter_upwards [h.pos] with x hx
  rw [div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne', sub_add_cancel]

omit h in
private theorem quotient {v z : ℝ} (hv : 0 < v) (hz : z ≠ 0)
    (n s l c a d : ℝ) :
    (((n-s-(2*l+c)*v*a)/v^2 - (l+c)*d) - s*((z-1-2*v*a)/v^2 - d)
      - 2*(a*((s-l)/v)) - d*(s-l) - c*(a*((z-1)/v-2*a)) -
        c*((d-2*a^2)*(z-1))) / z =
        (n/z-s-c*v*a)/v^2 - c*(d-2*a^2) := by
  field_simp
  ring

/-- A linear combination of the two Gibbs numerators. Choose c
equal to -1 for training or +1 for generalization. -/
theorem ratio {l c : ℝ}
    (hs : Tendsto (fun x => (S x - l) / √(b x)) (inProbability P) (𝓝 0))
    (hn : Tendsto (fun x => (N x - S x - (2 * l + c) * √(b x) * H x) / b x - (l + c) * V x)
      (inProbability P) (𝓝 0)) :
    Tendsto (fun x => (N x/Z x-S x-c*√(b x)*H x)/b x - c*(V x-2*(H x)^2))
      (inProbability P) (𝓝 0) := by
  have ht := h.small.sqrt
  rw [sqrt_zero] at ht
  have hs' : Tendsto (fun x => S x-l) (inProbability P) (𝓝 0) := by
    have hu := hs.mul ht
    rw [zero_mul] at hu
    refine hu.congr' ?_
    filter_upwards [h.pos] with x hx
    exact div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne'
  have hS : Tendsto S (inProbability P) (𝓝 l) := by
    simpa only [sub_add_cancel, zero_add] using hs'.add_const l
  have hz := h.one.sub_const 1
  rw [sub_self] at hz
  have hc : Tight P (fun _ => 2) := Tight.bounded (.of_forall fun _ => le_rfl)
  have hq : Tight P (fun x => V x-2*(H x)^2) := by
    simp only [sq]
    exact h.second.sub (hc.mul (h.first.mul h.first))
  have hu := (((((hn.sub (hS.mul h.expansion)).sub
    ((h.first.mul_vanishing hs).const_mul 2)).sub (h.second.mul_vanishing hs')).sub
      ((h.first.mul_vanishing h.linear).const_mul c)).sub
        ((hq.mul_vanishing hz).const_mul c)).div h.one one_ne_zero
  simp only [mul_zero, sub_zero, zero_div] at hu
  refine hu.congr' ?_
  filter_upwards [h.pos, h.one.eventually_ne one_ne_zero] with x hx hz'
  have he := quotient (sqrt_pos.mpr hx) hz'
  simp only [sq_sqrt hx.le] at he
  exact he _ _ _ _ _ _

omit h in
/-- Second-order logarithm error, including exact equality at one. -/
theorem log_error :
    Tendsto (fun z : ℝ => (log z - (z-1) + (z-1)^2/2) / (z-1)^2) (𝓝 1) (𝓝 0) := by
  have he := ((tendsto_id : Tendsto id (𝓝 (1:ℝ)) (𝓝 1)).const_sub 1).abs
  simp only [sub_self, abs_zero, id_eq] at he
  have hu := he.div (he.const_sub 1) (by norm_num)
  rw [zero_div] at hu
  refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ =>
    norm_nonneg _) ?_ hu)
  filter_upwards [he.eventually_lt_const zero_lt_one] with z hz
  have hv := Real.abs_log_sub_add_sum_range_le hz 2
  norm_num [Finset.sum_range_succ] at hv
  rw [sub_zero, norm_eq_abs, abs_div, abs_of_nonneg (sq_nonneg (z-1))]
  by_cases h : z = 1
  · simp [h]
  have hp : 0 < (z-1)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h)
  rw [Pi.div_apply, div_le_iff₀ hp]
  convert hv using 1
  · congr 1
    ring
  rw [div_mul_eq_mul_div, pow_succ _ 2, sq_abs, sub_sq_comm]
  ring

theorem logarithm :
    Tendsto (fun x => (log (Z x) - 2*√(b x)*H x) / b x - (V x-2*(H x)^2))
      (inProbability P) (𝓝 0) := by
  have hc : Tight P (fun _ => 2) := Tight.bounded (.of_forall fun _ => le_rfl)
  have h₂ := ((h.tight.add (hc.mul h.first)).mul_vanishing h.linear).div_const 2
  have h₃ := (h.tight.mul h.tight).mul_vanishing (log_error.comp h.one)
  have he := (h.expansion.sub h₂).add h₃
  simp only [zero_div, sub_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [h.pos] with x hx
  simp only [Function.comp_apply]
  by_cases hz : Z x = 1
  · rw [hz, log_one]
    simp only [sub_self, zero_div, mul_zero, zero_mul, add_zero]
    ring
  have hu := sub_ne_zero.mpr hz
  field_simp
  ring_nf
  simp only [sq_sqrt hx.le]
  ring

end PartitionExpansion

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {Xs : ℕ → Ω → X}

local notation "τ" => fun x : ℕ × Ω => (Nat.cast (Prod.fst x):ℝ) * b x

namespace Atlas

variable (A : B.Atlas)

theorem partition (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b) :
    PartitionExpansion P b (A.score Xs) (fun x => A.radialSquare (A.field Xs x))
      (fun x => raw B Xs x (τ x) 1 0 0 / B.moment 0 (τ x) 1) := by
  refine ⟨hb.pos, hb.zero, A.score_tight hiid, A.radialSquare_tight hiid, ?_⟩
  simpa using A.normalized_response (j := 1) (k := 0) (r := 0) hiid hb
    (by norm_num) (by norm_num) (by norm_num)

/-- A stochastic expansion of the log ratio itself, accurate through
order β even when β is chosen after observing the sample. -/
theorem evidence_response (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => (log (B.relative (b x) Xs x / B.population (τ x)) -
      2 * √(b x) * A.score Xs x) / b x - A.quadraticScore Xs x)
      (inProbability P) (𝓝 0) := by
  refine (A.partition hiid hb).logarithm.congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1] with x hx
  rw [raw_one, moment_zero, div_div_div_cancel_right₀ (laplaceScale_pos hx).ne']
  rfl

theorem gibbs_response (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) {r : ℝ} (hr : |r| ≤ 1) :
    Tendsto (fun x => (raw B Xs x (τ x) 0 1 r / raw B Xs x (τ x) 1 0 0 -
      B.populationSlope (τ x) - (1-2*r) * √(b x) * A.score Xs x) / b x -
      (1-2*r) * A.quadraticScore Xs x) (inProbability P) (𝓝 0) := by
  have hn := A.normalized_response (j := 0) (k := 1) hiid hb (by norm_num) (by norm_num) hr
  simp only [zero_add, one_mul, show 2*(0-r)+(2*B.lam+1) = 2*B.lam+(1-2*r) by ring,
    show B.lam+1-2*r = B.lam+(1-2*r) by ring] at hn
  refine ((A.partition hiid hb).ratio (c := 1-2*r) (hb.slope B) hn).congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1] with x hx
  have hp : 0 < B.moment 0 (τ x) 1 := by
    rw [moment_zero]
    exact div_pos (B.population_pos _) (laplaceScale_pos hx)
  rw [div_div_div_cancel_right₀ hp.ne']
  rfl

private theorem divide_power {b : ℝ} (hb : 0 < b) (T S H Q c : ℝ) :
    (b*T-S-c*√b*H)/b - c*Q = T - (S/b + c*(H/√b+Q)) := by
  generalize hv : √b = v
  have hh := sq_sqrt hb.le
  rw [hv] at hh
  have hp : 0 < v := hv ▸ sqrt_pos.mpr hb
  rw [← hh]
  field_simp
  ring

/-- The quadratic response lowers WBIC. The centering uses the
exact population Gibbs slope. -/
theorem training_response (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => B.training Xs x (b x) - (B.populationSlope (τ x) / b x -
      (A.score Xs x / √(b x) + A.quadraticScore Xs x))) (inProbability P) (𝓝 0) := by
  refine (A.gibbs_response (r := 1) hiid hb (by norm_num)).congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1, hb.pos] with x hx hp
  rw [training_ratio B Xs x rfl hx, divide_power hp]
  ring

/-- The generalization correction has the opposite sign, for the
same sample and the same likelihood power. -/
theorem generalization_response (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => B.generalization Xs x (b x) - (B.populationSlope (τ x) / b x +
      (A.score Xs x / √(b x) + A.quadraticScore Xs x))) (inProbability P) (𝓝 0) := by
  refine (A.gibbs_response (r := 0) hiid hb (by norm_num)).congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1, hb.pos] with x hx hp
  rw [generalization_ratio B Xs x rfl hx, generalization, mul_comm _ (b x), mul_assoc,
    divide_power hp]
  ring

include A in
/-- Both stochastic terms cancel samplewise through constant order. -/
theorem gibbs_sum (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => B.training Xs x (b x) + B.generalization Xs x (b x) -
      2 * B.populationSlope (τ x) / b x) (inProbability P) (𝓝 0) := by
  have h := (A.training_response hiid hb).add (A.generalization_response hiid hb)
  rw [add_zero] at h
  exact h.congr fun _ => by ring

end Atlas

/-- The exact finite-time population slope can be replaced by
the first two pole terms in the entire WBIC window. -/
theorem WBICWindow.slope (h : WBICWindow (inProbability P) b) (B : Basin q) :
    Tendsto (fun x => B.populationSlope (τ x) / b x -
      (B.lam / b x - (B.m - (1:ℝ)) / (b x * log x.1))) (inProbability P) (𝓝 0) := by
  obtain ⟨c, hc, he⟩ := h.lower
  obtain ⟨R, _, hR⟩ := h.rate
  have h₁ : Tight P (fun x => (b x * log x.1)⁻¹) := by
    apply Tight.bounded (K := c⁻¹)
    filter_upwards [he] with x hx
    rw [abs_of_pos (inv_pos.mpr (hc.trans_le hx))]
    exact (one_div _).symm.trans_le ((one_div_le_one_div_of_le hc hx).trans_eq (one_div _))
  have h₂ : Tight P (fun x => (b x * log (τ x))⁻¹) := by
    apply Tight.bounded (K := R)
    filter_upwards [hR, h.pos, h.scale.eventually_gt_atTop 1] with x hx hp ht
    have hl := log_pos ht
    rw [abs_of_pos (inv_pos.mpr (mul_pos hp hl)), ← one_div, mul_comm, ← div_div,
      div_le_iff₀ hp]
    linarith
  have hs := (continuous_mul_log.tendsto 0).comp h.zero
  rw [zero_mul] at hs
  have hh := (B.populationSlope_limit.comp h.scale).sub_const (1 - (B.m:ℝ))
  rw [sub_self] at hh
  have hu := (h₂.mul_vanishing hh).add
    (((h₁.mul h₂).mul_vanishing hs).const_mul ((B.m:ℝ)-1))
  rw [mul_zero, zero_add] at hu
  refine hu.congr' ?_
  filter_upwards [h.pos, h.scale.eventually_gt_atTop 1,
    (Profile.log_top.comp h.horizon).eventually_gt_atTop 0] with x hp ht hl
  change 0 < log x.1 at hl
  have hn := pos_of_mul_pos_left (zero_lt_one.trans ht) hp.le
  have hk := log_pos ht
  simp only [Function.comp_apply]
  field_simp
  rw [div_eq_iff (show log (b x * x.1) ≠ 0 by rw [mul_comm]; exact hk.ne'),
    log_mul hp.ne' hn.ne']
  ring

namespace Atlas

variable (A : B.Atlas)

/-- Complete WBIC expansion through the order-one term. The
multiplicity penalty and the quadratic score both lower WBIC. -/
theorem wbic_limit (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b) :
    Tendsto (fun x => B.wbic Xs x (b x) - x.1 * B.fit Xs x -
      (B.lam / b x - A.score Xs x / √(b x) - (B.m - (1:ℝ)) / (b x * log x.1) -
        A.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  have h := (A.training_response hiid (.of_wbic hb)).add (hb.slope B)
  rw [add_zero] at h
  exact h.congr fun x => by rw [wbic]; ring

/-- The multiplicity term has the same sign in generalization,
whereas the field-dependent terms change sign. -/
theorem generalization_limit (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) :
    Tendsto (fun x => B.generalization Xs x (b x) -
      (B.lam / b x + A.score Xs x / √(b x) - (B.m - (1:ℝ)) / (b x * log x.1) +
        A.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  have h := (A.generalization_response hiid (.of_wbic hb)).add (hb.slope B)
  rw [add_zero] at h
  exact h.congr fun _ => by ring

/-! ## Calibration at constant resolution -/

/-- The constant-order term in λ times the inverse optimal
temperature, expressed entirely on the observed sample. -/
def adjustment (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  B.residual 1 Xs x + log B.mass + (B.m - (1:ℝ)) +
    A.quadraticScore Xs x + A.score Xs x ^ 2 / (2 * B.lam)

theorem adjustment_tight (hiid : IsIIDSample q Xs P) : Tight P (A.adjustment Xs) := by
  have hc (c : ℝ) : Tight P (fun _ => c) := Tight.bounded (.of_forall fun _ => le_rfl)
  have hs := A.score_tight hiid
  unfold adjustment
  simp only [sq]
  exact ((((B.residual_tight one_pos hiid).add (hc _)).add (hc _)).add
    (A.quadraticScore_tight hiid)).add ((hs.mul hs).div_const (mul_pos two_pos B.positive_type.1))

private theorem half_correction (hiid : IsIIDSample q Xs P)
    (h : Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)))
    (ht : Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 1)) :
    Tendsto (fun x => A.score Xs x / √(b x) - A.score Xs x * √(log x.1) -
      A.score Xs x ^ 2 / (2 * B.lam)) (inProbability P) (𝓝 0) := by
  have hv := ht.sqrt.mul (ht.sqrt.const_add 1)
  norm_num at hv
  have hu := (A.calibrated_limit hiid h).neg.div hv (by norm_num)
  have hw := (hv.inv₀ (by norm_num)).sub_const (2:ℝ)⁻¹
  rw [sub_self] at hw
  have hr := hu.add (((A.score_tight hiid).div_const B.positive_type.1).mul_vanishing hw)
  rw [neg_zero, zero_div, zero_add] at hr
  refine ((A.score_tight hiid).mul_vanishing hr).congr' ?_
  filter_upwards [(WBICWindow.of_limit horizon one_pos ht).pos,
    (Profile.log_top.comp horizon).eventually_gt_atTop 0] with x hp hl
  change 0 < log x.1 at hl
  have h₀ := B.positive_type.1
  simp only [Pi.div_apply, sqrt_mul hp.le]
  generalize h₁ : √(b x) = u
  generalize h₂ : √(log x.1) = v
  have hu' : 0 < u := h₁ ▸ sqrt_pos.mpr hp
  have hv' : 0 < v := h₂ ▸ sqrt_pos.mpr hl
  have h₃ := sq_sqrt hp.le
  have h₄ := sq_sqrt hl.le
  rw [h₁] at h₃
  rw [h₂] at h₄
  rw [← h₃, ← h₄]
  field_simp
  ring

private theorem center_mismatch (w f l b v a m k z H Q R c : ℝ) :
    w - f - (l/b - H/v - m/(b*a) - Q) - (H/v-H*z-H^2/(2*l)) - (m/(b*a)-m) =
    w - (1*f + (l*a - m*k) + R + c) -
      (l*(b⁻¹-a)+m*k-H*z - (R+c+m+Q+H^2/(2*l))) := by ring

private theorem calibrated_scale (B : Basin q) (hiid : IsIIDSample q Xs P)
    (h : Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass))) :
    Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 1) := by
  have hr := (B.residual_tight one_pos hiid).div_tendsto_zero Profile.log_top
  have hk (a : ℝ) (ha : 0 < a) := B.tempering_invLog hiid ha
  have hd := h.div_tendsto_zero Profile.log_top
  exact (optimal_scale (B := B) (Xs := Xs) (b := b) (l := inProbability P)
    horizon hk hr).mp hd

omit [IsProbabilityMeasure q] in
private theorem multiplicity_error (B : Basin q)
    (ht : Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 1)) :
    Tendsto (fun x => (B.m - (1:ℝ)) / (b x * log x.1) - (B.m - (1:ℝ)))
      (inProbability P) (𝓝 0) := by
  simpa only [Pi.div_apply, div_one, sub_self] using
    (((tendsto_const_nhds (x := (B.m - (1:ℝ)))).div ht one_ne_zero).sub_const ((B.m:ℝ)-1))

/-- Near calibration every bounded mismatch is determined by the
same constant correction, including the residual at power one. -/
theorem calibration_error (hiid : IsIIDSample q Xs P)
    (h : Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass))) :
    Tendsto (fun x => (B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)) -
      (A.discrepancy Xs b x - A.adjustment Xs x)) (inProbability P) (𝓝 0) := by
  have ht := calibrated_scale B hiid h
  have hu := ((A.wbic_limit hiid (.of_limit horizon one_pos ht)).sub
    (A.half_correction hiid h ht)).sub (multiplicity_error B ht)
  simp only [sub_zero] at hu
  refine hu.congr fun x => ?_
  rw [B.energy_eq]
  exact center_mismatch (B.wbic Xs x (b x)) (x.1 * B.fit Xs x) B.lam (b x) (√(b x))
    (log x.1) (B.m - (1:ℝ)) (log (log x.1)) (√(log x.1)) (A.score Xs x)
    (A.quadraticScore Xs x) (B.residual 1 Xs x) (log B.mass)

/-- Necessary and sufficient for a proposal to calibrate to *vanishing*
error, with any tight target bias. There is no rate or positivity
assumption on the proposal. -/
theorem precision_iff (hiid : IsIIDSample q Xs P) (b : ℕ × Ω → ℝ)
    {g : ℕ × Ω → ℝ} (hg : Tight P g) :
    Tendsto (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass) - g x)
      (inProbability P) (𝓝 0) ↔
    Tendsto (fun x => A.discrepancy Xs b x - A.adjustment Xs x - g x)
      (inProbability P) (𝓝 0) := by
  constructor
  · intro h
    have ht : Tight P (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)) :=
      ((Tight.of_tendsto_zero h).add hg).congr (.of_forall fun _ => sub_add_cancel _ _)
    have he := h.sub (A.calibration_error hiid ht)
    rw [sub_self] at he
    exact he.congr fun _ => by ring
  · intro h
    have ht : Tight P (A.discrepancy Xs b) := by
      refine (((Tight.of_tendsto_zero h).add hg).add (A.adjustment_tight hiid)).congr
        (.of_forall fun _ => ?_)
      simp only [sub_add_cancel]
    have he := h.add (A.calibration_error hiid ((A.calibration_iff hiid b).mpr ht))
    rw [add_zero] at he
    exact he.congr fun _ => by ring

theorem optimal_adjustment (hiid : IsIIDSample q Xs P) :
    Tendsto (fun x => A.discrepancy Xs (B.optimal Xs) x - A.adjustment Xs x)
      (inProbability P) (𝓝 0) := by
  have hg : Tight P (fun _ => 0) := Tight.bounded (.of_forall fun _ => le_rfl)
  have h := A.precision_iff hiid (B.optimal Xs) hg
  simp only [sub_zero] at h
  refine h.mp (tendsto_const_nhds.congr' ?_)
  filter_upwards [(B.tempering_invLog hiid one_pos).valid] with x hx
  rw [hx.optimal_spec.2, sub_self]

/-- Locally the inverse temperature has asymptotic slope λ for WBIC.
This error test requires no choice of resolution or chart system. -/
theorem inverse_iff (B : Basin q) (hiid : IsIIDSample q Xs P) (b : ℕ × Ω → ℝ)
    {g : ℕ × Ω → ℝ} (hg : Tight P g) :
    Tendsto (fun x => B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass) - g x)
      (inProbability P) (𝓝 0) ↔
    Tendsto (fun x => B.lam * ((b x)⁻¹ - (B.optimal Xs x)⁻¹) - g x)
      (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  rw [A.precision_iff hiid b hg]
  constructor
  · intro h
    have he := h.sub (A.optimal_adjustment hiid)
    rw [sub_self] at he
    exact he.congr fun _ => by simp only [discrepancy]; ring
  · intro h
    have he := h.add (A.optimal_adjustment hiid)
    rw [add_zero] at he
    exact he.congr fun _ => by simp only [discrepancy]; ring

end Atlas
end Rati.SLT.Phase.Basin
