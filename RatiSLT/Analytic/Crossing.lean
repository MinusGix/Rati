/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Correction
import RatiSLT.Phase.Crossing

/-!
# Switching the actual empirical posterior by changing temperature

Let B have higher population loss than C, and give B a log prior
advantage designed to balance the population Laplace approximations
at b. Keep that prior fixed while changing the power. The actual
posterior ratio crosses one exactly once in [b/2, 2b] with probability
tending to one. The result allows other basins in the comparison.

Two different sample fluctuations move the crossing. A normalized
reference log likelihood contrast shifts it on scale b/√n. After
subtracting that observed shift, the signed resolution traces act on
the smaller scale √b/n. The residual error is Oₚ(b/n). No independence
between these terms is assumed.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory
open Crossing

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B C : Basin q} {Xs : ℕ → Ω → X} {x : ℕ × Ω}

theorem Valid.energy_identity (h : B.Valid Xs x) (t : ℝ) :
    B.energy t Xs x = t * (x.1 * B.fit Xs x) - log (B.relative t Xs x) := by
  rw [energy, freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    h.pos B.standing.mem _ _ (h.positive t), relative, fit]
  ring

theorem Valid.energy_continuous (h : B.Valid Xs x) :
    Continuous (fun t => B.energy t Xs x) := by
  simp_rw [h.energy_identity]
  exact (continuous_id.mul continuous_const).sub
    (continuous_iff_continuousAt.mpr fun t => (h.analytic t).continuousAt)

theorem Valid.energy_step (h : B.Valid Xs x) {t u b R : ℝ} (ht : b / 2 ≤ t)
    (hu : u ≤ 2 * b) (htu : t ≤ u)
    (hl : -R ≤ B.training Xs x (2 * b)) (hr : B.training Xs x (b / 2) ≤ R) :
    |B.energy u Xs x - B.energy t Xs x - x.1 * B.fit Xs x * (u - t)| ≤ R * (u - t) := by
  have h₁ := h.tangent t u
  have h₂ := h.tangent u t
  rw [log_div (h.positive u).ne' (h.positive t).ne'] at h₁
  rw [log_div (h.positive t).ne' (h.positive u).ne'] at h₂
  rw [h.energy_identity, h.energy_identity, abs_le]
  constructor
  · linarith only [h₂, mul_le_mul_of_nonneg_left (hl.trans (h.antitone hu)) (sub_nonneg.mpr htu)]
  · linarith only [h₁, mul_le_mul_of_nonneg_left ((h.antitone ht).trans hr) (sub_nonneg.mpr htu)]

variable (B C)

def fitNoise (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  √x.1 * ((B.loss - C.loss) - (B.fit Xs x - C.fit Xs x))

theorem fitNoise_sum (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    B.fitNoise C Xs x = (√x.1)⁻¹ * (∑ i ∈ Finset.range x.1, B.contrast C (Xs i x.2) -
      x.1 * (C.loss - B.loss)) := by
  rcases x with ⟨n, ω⟩
  simp only [fitNoise, contrast_sum]
  rcases n.eq_zero_or_pos with rfl|hn
  · simp
  symm
  rw [inv_mul_eq_iff_eq_mul₀ (by positivity : √(n:ℝ) ≠ 0), ← mul_assoc, mul_self_sqrt
    (Nat.cast_nonneg _)]
  ring

variable [IsProbabilityMeasure q]

/-- Log weight compensating for a basin's deterministic loss, local
penalty and amplitude at b. It stays fixed during the switch. -/
def balanceWeight (n : ℕ) (b : ℝ) :=
  b * (n * B.loss) - log (laplaceScale B.lam B.m (n*b)) - log B.amplitude

/-- Log odds in favor of C over B. Add η to B's log prior weight
to study a shifted crossing. -/
def balance (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) (t : ℝ) :=
  (B.energy t Xs x - B.balanceWeight x.1 (b x) - η x) -
  (C.energy t Xs x - C.balanceWeight x.1 (b x))

def switchingPower (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  cut (B.balance C Xs b η x) (b x)

variable {B C} {b η : ℕ × Ω → ℝ} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P]

/-- A common iid sample and an oriented population gap. Only the
contrast needs a second moment among the reference losses. -/
structure Contest (B C : Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω) : Prop where
  iid : IsIIDSample q Xs P
  gap : C.loss < B.loss
  left : Integrable B.reference q
  right : Integrable C.reference q
  contrast : MemLp (B.contrast C) 2 q

namespace Contest

variable (h : B.Contest C Xs P)
include h

omit [IsProbabilityMeasure q] in
theorem fit_clt :
    TendstoInDistribution (fun n ω => B.fitNoise C Xs (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.contrast C; q].toNNReal) := by
  simp only [fitNoise_sum, ← B.contrast_mean C h.left h.right]
  exact centered_clt (B.measurable_reference.sub C.measurable_reference) h.contrast h.iid

omit [IsProbabilityMeasure q] in
theorem fit_tight : Tight P (B.fitNoise C Xs) := by
  intro ε hε
  obtain ⟨M, N, hM⟩ := h.fit_clt.eventually_measure_norm_gt_le hε
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ENNReal.toReal_le_of_le_ofReal hε.le (by simpa only [norm_eq_abs] using hM n hn)

omit [IsProbabilityMeasure P] in
theorem measurable {n : ℕ} (hb : AEMeasurable (fun ω => b (n, ω)) P)
    (he : AEMeasurable (fun ω => η (n, ω)) P) :
    AEMeasurable (fun ω => B.switchingPower C Xs b η (n, ω)) P := by
  have hw (F : Basin q) : AEMeasurable (fun ω => F.balanceWeight n (b (n, ω))) P := by
    have ht := hb.const_mul (n:ℝ)
    exact ((hb.mul_const _).sub ((ht.pow_const _).mul
      (ht.log.pow_const _)).log).sub_const _
  refine measurable_cut hb fun r => ?_
  exact (((B.measurable_energy h.iid r n).sub (hw B)).sub he).sub
    ((C.measurable_energy h.iid r n).sub (hw C))

end Contest

theorem WBICWindow.noise_scale (hb : WBICWindow (inProbability P) b) :
    Tendsto (fun x => b x * √x.1) (inProbability P) atTop := by
  obtain ⟨c, hc, he⟩ := hb.lower
  have ht := log_div_sqrt.comp hb.horizon
  have hl : ∀ᶠ x in inProbability P, 0 < log x.1 / √x.1 := by
    filter_upwards [hb.horizon.eventually (eventually_gt_atTop 1)] with x hx
    exact div_pos (log_pos (by exact_mod_cast hx)) (by positivity)
  have hu := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨ht, hl⟩)
  apply tendsto_atTop_mono' _ _ (hu.const_mul_atTop hc)
  filter_upwards [he, (Profile.log_top.comp hb.horizon).eventually_gt_atTop 0] with x hx h₁
  change 0 < log x.1 at h₁
  simp only [Function.comp_def, inv_div]
  rw [← mul_div_assoc, div_le_iff₀ h₁, mul_right_comm (b x)]
  exact mul_le_mul_of_nonneg_right hx (sqrt_nonneg _)

theorem training_window (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) :
    ∀ᶠ x in inProbability P, -√x.1 ≤ B.training Xs x (2 * b x) ∧
      B.training Xs x (b x / 2) ≤ √x.1 := by
  have ht := B.tempering hiid hb.zero hb.scale
  have hs (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x => B.training Xs x (b x * a) / √x.1) (inProbability P) (𝓝 0) := by
    refine ((ht.mul ha).training_limit.div_atTop (hb.noise_scale.atTop_mul_const ha)).congr' ?_
    filter_upwards [hb.pos] with x hx
    rw [mul_right_comm (b x) (√x.1) a,
      mul_div_mul_left _ _ (by positivity : b x * a ≠ 0)]
  filter_upwards [(hs 2 (by norm_num)).eventually (le_mem_nhds (neg_one_lt_zero (R := ℝ))),
    (hs (1/2) (by norm_num)).eventually_le_const zero_lt_one,
    hb.horizon.eventually (eventually_gt_atTop 0)] with x h₁ h₂ hx
  have hp : 0 < √(x.1:ℝ) := by positivity
  rw [le_div_iff₀ hp, neg_one_mul, mul_comm (b x)] at h₁
  rw [div_le_iff₀ hp, one_mul, ← div_eq_mul_one_div] at h₂
  exact ⟨h₁, h₂⟩

namespace Contest

variable (h : B.Contest C Xs P)
include h

/-- A sample-wise slope bound, uniform throughout the interval.
The random part of the coefficient only uses reference likelihoods. -/
theorem slope (hb : WBICWindow (inProbability P) b) (η : ℕ × Ω → ℝ) :
    ∀ᶠ x in inProbability P, SlopeBound (B.balance C Xs b η x) (b x) (√x.1)
      (B.loss - C.loss) (|B.fitNoise C Xs x| + 2) := by
  filter_upwards [B.training_window h.iid hb, C.training_window h.iid hb,
    (B.tempering h.iid hb.zero hb.scale).valid, (C.tempering h.iid hb.zero hb.scale).valid]
    with x hB hC hv hw
  refine ⟨((hv.energy_continuous.sub continuous_const).sub continuous_const).continuousOn.sub
    (hw.energy_continuous.sub continuous_const).continuousOn, ?_⟩
  intro t ht u hu htu
  have h₁ := hv.energy_step ht.1 hu.2 htu hB.1 hB.2
  have h₂ := hw.energy_step ht.1 hu.2 htu hC.1 hC.2
  have h₃ : √x.1 * B.fitNoise C Xs x =
      x.1 * ((B.loss - C.loss) - (B.fit Xs x - C.fit Xs x)) := by
    rw [fitNoise, ← mul_assoc, mul_self_sqrt (Nat.cast_nonneg _)]
  have h₄ := mul_le_mul_of_nonneg_right (le_abs_self (B.fitNoise C Xs x))
    (mul_nonneg (sqrt_nonneg (x.1:ℝ)) (sub_nonneg.mpr htu))
  have h₅ := mul_le_mul_of_nonneg_right (neg_le_abs (B.fitNoise C Xs x))
    (mul_nonneg (sqrt_nonneg (x.1:ℝ)) (sub_nonneg.mpr htu))
  rw [abs_le] at h₁ h₂
  rw [balance, balance, sq_sqrt (Nat.cast_nonneg _), abs_le]
  constructor <;> linarith only [h₁, h₂, h₄, h₅, congrArg (· * (u-t)) h₃]

omit [IsProbabilityMeasure q] in
theorem slope_tight : Tight P (fun x => |B.fitNoise C Xs x| + 2) :=
  h.fit_tight.abs.add (Tight.bounded (K := |(2:ℝ)|) (Eventually.of_forall fun _ => le_rfl))

end Contest

def centeredEnergy (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.energy (b x) Xs x - B.approximation (b x) (x.1 * b x) Xs x + log B.amplitude

omit [MeasurableSpace Ω] in
theorem balance_eq (B C : Basin q) (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) :
    B.balance C Xs b η x (b x) =
      B.centeredEnergy Xs b x - C.centeredEnergy Xs b x -
        b x * √x.1 * B.fitNoise C Xs x - η x := by
  have hh : b x * √x.1 * B.fitNoise C Xs x =
      b x * (x.1 * ((B.loss - C.loss) - (B.fit Xs x - C.fit Xs x))) := by
    rw [fitNoise, mul_assoc, ← mul_assoc (√x.1), mul_self_sqrt (Nat.cast_nonneg _)]
  rw [hh]
  simp only [balance, centeredEnergy, balanceWeight, approximation]
  ring

theorem centeredEnergy_limit (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) :
    Tendsto (B.centeredEnergy Xs b) (inProbability P) (𝓝 0) := by
  unfold centeredEnergy
  simpa only [neg_add_cancel] using
    (B.tempering hiid hb.zero hb.scale).energy_limit.add_const (log B.amplitude)

namespace Contest

variable (h : B.Contest C Xs P)
include h

theorem initial (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Tight P (fun x => B.balance C Xs b η x (b x) / (b x * √x.1)) := by
  have hz := (B.centeredEnergy_limit h.iid hb).sub (C.centeredEnergy_limit h.iid hb)
  have ht := Tight.of_tendsto_zero (hz.div_atTop hb.noise_scale)
  refine ((ht.sub h.fit_tight).sub hη).congr ?_
  filter_upwards [hb.noise_scale.eventually_gt_atTop 0] with x hx
  rw [balance_eq]
  simp only [sub_div, mul_div_cancel_left₀ _ (ne_of_gt hx)]

omit h [IsProbabilityMeasure q] in
theorem root_scale : Tendsto (fun x => √(x.1:ℝ)) (inProbability P) atTop :=
  tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp horizon)

/-- With probability tending to one a true posterior equality exists,
is unique on this interval, and reverses the ordering on either side. -/
theorem locate (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Located P (B.balance C Xs b η) b (fun x => √x.1) (B.loss - C.loss) :=
  Crossing.locate (sub_pos.mpr h.gap) hb.pos root_scale h.slope_tight
    ((h.slope hb η).mono fun _ hx => ⟨by positivity, hx⟩) (h.initial hb hη)

/-- Local levels of the log odds are reached at distance a/(n d)
from the *actual* crossing. This is an equivalence for arbitrary
adaptive probes within the interval. -/
theorem odds_iff (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1)))
    {t : ℕ × Ω → ℝ} (ht : ∀ᶠ x in inProbability P, t x ∈ Icc (b x / 2) (2 * b x))
    (a : ℝ) :
    Tendsto (fun x => B.balance C Xs b η x (t x)) (inProbability P) (𝓝 a) ↔
      Tendsto (fun x => x.1 * (t x - B.switchingPower C Xs b η x))
        (inProbability P) (𝓝 (a / (B.loss - C.loss))) := by
  have he := local_law (sub_pos.mpr h.gap) root_scale h.slope_tight (h.slope hb η)
    (h.locate hb hη).switch ht a
  simpa only [sq_sqrt (Nat.cast_nonneg _), switchingPower] using he

/-- The reference displacement and the singular correction on the
same experiment, with the normalization keeping the residual tight. -/
theorem location_expansion (A : B.Atlas) (F : C.Atlas)
    (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Tight P (fun x =>
      (x.1 * (B.loss - C.loss) * (B.switchingPower C Xs b η x - b x) -
        η x - b x * √x.1 * B.fitNoise C Xs x -
        2 * √(b x) * (A.score Xs x - F.score Xs x)) / b x) := by
  have hs := (h.locate hb hη).error
  have ha := A.energy_expansion h.iid hb
  have hf := F.energy_expansion h.iid hb
  refine (hs.sub (ha.sub hf)).congr (Eventually.of_forall fun x => ?_)
  simp only [sq_sqrt (Nat.cast_nonneg _), balance_eq, centeredEnergy, switchingPower]
  ring

end Contest

/-- Displacement after removing the imposed prior shift. -/
def displacement (B C : Basin q) (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  x.1 * (B.loss - C.loss) * (B.switchingPower C Xs b η x - b x) - η x

def coarse (B C : Basin q) (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.displacement C Xs b η x / (b x * √x.1)

def fine (B C : Basin q) (Xs : ℕ → Ω → X) (b η : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (B.displacement C Xs b η x - b x * √x.1 * B.fitNoise C Xs x) / (2 * √(b x))

namespace Contest

variable (h : B.Contest C Xs P)
include h

theorem fine_limit (A : B.Atlas) (F : C.Atlas)
    (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Tendsto (fun x => B.fine C Xs b η x - (A.score Xs x - F.score Xs x))
      (inProbability P) (𝓝 0) := by
  have h₀ := hb.zero.sqrt.div_const 2
  rw [sqrt_zero, zero_div] at h₀
  refine ((h.location_expansion A F hb hη).mul_vanishing h₀).congr' ?_
  filter_upwards [hb.pos] with x hx
  have he (a c β : ℝ) (hp : 0 < β) :
      (a - 2 * √β * c) / β * (√β / 2) = a / (2 * √β) - c := by
    field_simp
    rw [sq_sqrt hp.le]
    ring
  exact he _ _ _ hx

theorem coarse_limit (A : B.Atlas) (F : C.Atlas)
    (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Tendsto (fun x => B.coarse C Xs b η x - B.fitNoise C Xs x)
      (inProbability P) (𝓝 0) := by
  have ht : Tight P (B.fine C Xs b η) :=
    ((Tight.of_tendsto_zero (h.fine_limit A F hb hη)).add
      ((A.score_tight h.iid).sub (F.score_tight h.iid))).congr
        (Eventually.of_forall fun _ => sub_add_cancel _ _)
  refine (ht.mul_vanishing (tendsto_const_nhds (x := (2:ℝ)) |>.div_atTop
    (tendsto_sqrt_atTop.comp hb.scale))).congr' ?_
  filter_upwards [hb.pos, hb.horizon.eventually (eventually_gt_atTop 0)] with x hx hn
  simp only [fine, coarse, Function.comp_apply, sqrt_mul (Nat.cast_nonneg _)]
  field_simp
  rw [sq_sqrt hx.le]
  ring

/-- The sharp error after subtracting the reference shift is Oₚ(b/n)
iff the influences agree on almost every observation. -/
theorem correction_iff (A : B.Atlas) (F : C.Atlas)
    (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1))) :
    Tight P (fun x => (B.displacement C Xs b η x - b x * √x.1 * B.fitNoise C Xs x) /
      b x) ↔ A.influence =ᵐ[q] F.influence := by
  have ht := h.location_expansion A F hb hη
  have hd := (A.centered h.iid hb).sub (F.centered h.iid hb)
  have hc (c : ℝ) : Tight P (fun _ => c) :=
    Tight.bounded (K := |c|) (Eventually.of_forall fun _ => le_rfl)
  rw [← A.difference_iff F h.iid hb]
  have hs (x : ℕ × Ω) (hp : 0 < b x) :
      (B.displacement C Xs b η x - b x * √x.1 * B.fitNoise C Xs x) / b x =
      (B.displacement C Xs b η x - b x * √x.1 * B.fitNoise C Xs x -
        2 * √(b x) * (A.score Xs x - F.score Xs x)) / b x +
        2 * (A.score Xs x / √(b x) - F.score Xs x / √(b x)) := by
    have he (a c d β : ℝ) (hβ : 0 < β) :
        a / β = (a - 2 * √β * (c-d)) / β + 2 * (c / √β - d / √β) := by
      field_simp
      linear_combination 2 * (c - d) * sq_sqrt hβ.le
    exact he _ _ _ _ hp
  constructor
  · intro hu
    refine (hd.sub ((hc (1/2)).mul (hu.sub ht))).congr ?_
    filter_upwards [hb.pos] with x hx
    rw [hs x hx, displacement]
    ring
  · intro hu
    refine (ht.add ((hc 2).mul (hd.sub hu))).congr ?_
    filter_upwards [hb.pos] with x hx
    rw [hs x hx, displacement]
    ring

theorem linear_clt (A : B.Atlas) (F : C.Atlas) (u v : ℝ) :
    TendstoInDistribution
      (fun n ω => u * B.fitNoise C Xs (n, ω) + v * (A.score Xs (n, ω) - F.score Xs (n, ω)))
      atTop id (fun _ => P) (gaussianReal 0
        Var[fun x => u * B.contrast C x + v * (A.influence x - F.influence x); q].toNNReal) := by
  let f (x : X) := u * B.contrast C x + v * (A.influence x - F.influence x)
  have h₁ := h.contrast.const_mul u
  have h₂ : MemLp (fun x => v * (A.influence x - F.influence x)) 2 q :=
    (A.memLp_influence.sub F.memLp_influence).const_mul v
  have hm : Measurable f := ((B.measurable_reference.sub C.measurable_reference).const_mul u).add
    ((A.measurable_influence.sub F.measurable_influence).const_mul v)
  have he : ∫ x, f x ∂q = u * (C.loss - B.loss) := by
    unfold f
    rw [integral_add (h₁.integrable (by norm_num)) (h₂.integrable (by norm_num)),
      integral_const_mul, integral_const_mul, integral_sub
        (A.memLp_influence.integrable (by norm_num)) (F.memLp_influence.integrable (by norm_num)),
      A.mean_influence, F.mean_influence, B.contrast_mean C h.left h.right]
    ring
  have hid : (fun n ω => u * B.fitNoise C Xs (n, ω) +
      v * (A.score Xs (n, ω) - F.score Xs (n, ω))) =
      fun n : ℕ => fun ω => (√n)⁻¹ * (∑ i ∈ Finset.range n, f (Xs i ω) -
        n * ∫ x, f x ∂q) := by
    funext n ω
    rw [he]
    simp only [fitNoise_sum, Atlas.score_eq, f, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_sub_distrib]
    ring
  rw [hid]
  exact centered_clt hm (h₁.add h₂) h.iid

/-- Joint Gaussian law in Cramér–Wold form. This includes singular
covariance matrices, in particular vanishing reference fluctuations. -/
theorem crossing_clt (A : B.Atlas) (F : C.Atlas)
    (hb : WBICWindow (inProbability P) b)
    (hη : Tight P (fun x => η x / (b x * √x.1)))
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (he : ∀ n, AEMeasurable (fun ω => η (n, ω)) P) (u v : ℝ) :
    TendstoInDistribution
      (fun n ω => u * B.coarse C Xs b η (n, ω) + v * B.fine C Xs b η (n, ω))
      atTop id (fun _ => P) (gaussianReal 0
        Var[fun x => u * B.contrast C x + v * (A.influence x - F.influence x); q].toNNReal) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.linear_clt A F u v) ?_ ?_
  · have ht := ((h.coarse_limit A F hb hη).const_mul u).add
      ((h.fine_limit A F hb hη).const_mul v)
    rw [mul_zero, mul_zero, add_zero] at ht
    let Z (x : ℕ × Ω) := u * B.coarse C Xs b η x + v * B.fine C Xs b η x -
        (u * B.fitNoise C Xs x + v * (A.score Xs x - F.score Xs x))
    have hz : Tendsto Z (inProbability P) (𝓝 0) := ht.congr fun x => by dsimp [Z]; ring
    change TendstoInMeasure P (fun n ω => Z (n, ω)) atTop (fun _ => 0)
    exact (tendsto_inProbability_iff (f := Z)).mp hz
  intro n
  have hd : AEMeasurable (fun ω => B.displacement C Xs b η (n, ω)) P :=
    (((h.measurable (hm n) (he n)).sub (hm n)).const_mul
      (n * (B.loss - C.loss))).sub (he n)
  have hs := (hm n).mul_const (√n)
  exact ((hd.div hs).const_mul u).add (((hd.sub (hs.mul (h.fit_clt.forall_aemeasurable n))).div
    ((hm n).sqrt.const_mul _)).const_mul v)

end Contest

omit [IsProbabilityMeasure P] in
theorem measurable_centeredEnergy (B : Basin q) (hiid : IsIIDSample q Xs P) (n : ℕ)
    (hm : AEMeasurable (fun ω => b (n, ω)) P) :
    AEMeasurable (fun ω => B.centeredEnergy Xs b (n, ω)) P := by
  have hf := adaptive_energy_measurable B.standing.measurable
    (B.prior.continuousOn.integrableOn_compact B.standing.compact) hiid hm n
  have hp := hm.mul (aemeasurable_const (b := (n : ℝ)) |>.mul
      (B.measurable_fit hiid n).aemeasurable)
  have ht := hm.const_mul (n:ℝ)
  exact (hf.sub (hp.sub ((ht.pow_const _).mul
      (ht.log.pow_const _)).log)).add_const (log B.amplitude)

namespace Atlas

variable (A : B.Atlas) (F : C.Atlas)

/-- A CLT for the observed log odds around the two fitted Laplace
approximations. No assumption on the reference losses or their
moments is needed for this centering. -/
theorem odds_clt (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) :
    TendstoInDistribution
      (fun n ω => (C.centeredEnergy Xs b (n, ω) - B.centeredEnergy Xs b (n, ω)) /
        (2 * √(b (n, ω)))) atTop id (fun _ => P)
      (gaussianReal 0 Var[A.influence - F.influence; q].toNNReal) := by
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (A.contrast_clt F hiid) ?_ ?_
  · let Z := fun x => (C.centeredEnergy Xs b x - B.centeredEnergy Xs b x) / (2 * √(b x)) -
      (A.score Xs x - F.score Xs x)
    change TendstoInMeasure P (fun n ω => Z (n, ω)) atTop (fun _ => 0)
    apply (tendsto_inProbability_iff (f := Z)).mp
    have ht := ((F.scaled_energy hiid hb).sub (A.scaled_energy hiid hb)).div_const 2
    rw [sub_zero, zero_div] at ht
    exact ht.congr fun x => by dsimp only [Z, centeredEnergy]; ring
  intro n
  exact ((C.measurable_centeredEnergy hiid n (hm n)).sub
    (B.measurable_centeredEnergy hiid n (hm n))).div ((hm n).sqrt.const_mul 2)

theorem variance_pos (hne : ¬ A.influence =ᵐ[q] F.influence) :
    0 < Var[A.influence - F.influence; q] := by
  by_contra! h
  have he := ae_eq_integral_of_variance_eq_zero (A.memLp_influence.sub F.memLp_influence)
    (le_antisymm h (variance_nonneg _ _))
  rw [integral_sub' (A.memLp_influence.integrable (by norm_num))
    (F.memLp_influence.integrable (by norm_num)), mean_influence, mean_influence, sub_zero] at he
  exact hne (he.mono fun _ hx => sub_eq_zero.mp hx)

/-- Even a complete tie in reference, RLCT, multiplicity and
amplitude-adjusted priors has a stochastic winner. Each basin
strictly wins with limiting probability one half. -/
theorem tie_half (hiid : IsIIDSample q Xs P) (hb : WBICWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hp : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 < b (n, ω))
    (hr : B.reference =ᵐ[q] C.reference) (hl : B.lam = C.lam) (hd : B.m = C.m)
    (hne : ¬ A.influence =ᵐ[q] F.influence) :
    Tendsto (fun n => P.real {ω |
      B.energy (b (n, ω)) Xs (n, ω) + log B.amplitude <
      C.energy (b (n, ω)) Xs (n, ω) + log C.amplitude}) atTop (𝓝 (1 / 2)) := by
  have ht := probability_positive (toNNReal_pos.mpr (A.variance_pos F hne)).ne'
    (A.odds_clt F hiid hb hm)
  refine ht.congr' ?_
  filter_upwards [hp] with n hn
  apply measureReal_congr
  filter_upwards [hn, ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae hr] with ω hω hw
  have he : B.fit Xs (n, ω) = C.fit Xs (n, ω) :=
    congrArg (fun t : ℝ => -t / n) (Finset.sum_congr rfl fun i _ => hw i)
  simp only [lt_div_iff₀ (by positivity : 0 < 2 * √(b (n, ω))),
    zero_mul, centeredEnergy, approximation, he, hl, hd]
  constructor <;> intro h <;> linarith only [h]

end Atlas
end Rati.SLT.Phase.Basin
