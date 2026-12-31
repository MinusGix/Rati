/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.MixedLimit

/-!
# Fixed priors and controlled prior prices at mixed log orders

Separate the reference fit and the Laplace scale from the normalized
empirical evidence in each basin. The module verifies the resulting
price expansion for fixed priors with unequal losses, RLCTs and
multiplicities. Worse fits disappear before every log order, as do
higher RLCTs at a common fit. A smaller multiplicity at the best fit
and RLCT produces an exact integer delay. The winning references must
agree almost surely on the loss tie to exclude a larger stochastic
competition between distinct predictions.

A second construction compensates the individual pole types. Both
allow a common shift, which cancels from the posterior.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Mixed

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open Coexistence (weight referenceWeight total)

variable {X I Ω : Type*} [MeasurableSpace X] {q : Measure X} {B C : Basin q}
  {Xs : ℕ → Ω → X} {b H : ℕ × Ω → ℝ} {d : ℕ × Ω → I → ℝ}
  {D : I → Basin q} {p δ : I → ℝ} {g : I → ℕ} {ρ : ℝ}

local notation "L" => logTime b

/-- Temporary common normalization H, reference fit, prior charges
and leading Laplace scale. Multiplication by normalized evidence
gives the actual Bayesian weight. -/
def price (B : Basin q) (Xs : ℕ → Ω → X) (b H : ℕ × Ω → ℝ)
    (x : ℕ × Ω) (v : ℝ) :=
  exp (H x - b x * (x.1 * B.fit Xs x) - v) *
    laplaceScale B.lam B.m (x.1 * b x)

def anchor [IsProbabilityMeasure q] (D : I → Basin q) (p : I → ℝ) (g : I → ℕ) (i : I) :=
  if g i = 0 then p i * (D i).amplitude else 0

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] [Fintype I]

/-- The auxiliary prices at precision ρ. A drift can enter even at
a component with zero limiting weight. -/
structure Pricing [IsProbabilityMeasure q] (D : I → Basin q) (Xs : ℕ → Ω → X) (P : Measure Ω)
    [IsProbabilityMeasure P] (b H : ℕ × Ω → ℝ) (d : ℕ × Ω → I → ℝ)
    (p : I → ℝ) (g : I → ℕ) (ρ : ℝ) (δ : I → ℝ) : Prop where
  mass : 0 < ∑ i, anchor D p g i
  rate : ∀ i, Tendsto (fun x => (logTime b x)^ρ * (price (D i) Xs b H x (d x i) -
    p i * (1/logTime b x)^(g i))) (inProbability P) (𝓝 (δ i))

namespace Pricing

theorem common [IsProbabilityMeasure q] (h : Pricing D Xs P b H d p g ρ δ) (z : ℕ × Ω → ℝ) :
    Pricing D Xs P b (H+z) (fun x i => d x i + z x) p g ρ δ where
  mass := h.mass
  rate i := (h.rate i).congr fun x => by
    simp only [price, Pi.add_apply, add_sub_right_comm (H x), add_sub_add_right_eq_sub]

/-- Profile at a fixed-prior winner. -/
def fitScale (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  b x * (x.1 * B.fit Xs x) - log (laplaceScale B.lam B.m (x.1 * b x))

omit [MeasurableSpace Ω] in
theorem ratio (B C : Basin q) (Xs : ℕ → Ω → X) {x : ℕ × Ω} (ht : 1 < x.1 * b x)
    (v : ℝ) :
    price C Xs b (fitScale B Xs b) x v =
      exp (-v) * exp (-(x.1*b x * (C.fit Xs x - B.fit Xs x))) *
        (x.1*b x)^(B.lam-C.lam) * (L x)^((C.m:ℝ)-B.m) := by
  have hp := zero_lt_one.trans ht
  have hl := log_pos ht
  rw [price, fitScale, show b x * (x.1 * B.fit Xs x) -
    log (laplaceScale B.lam B.m (x.1*b x)) - b x * (x.1 * C.fit Xs x) - v =
    -v + -(x.1*b x * (C.fit Xs x - B.fit Xs x)) -
      log (laplaceScale B.lam B.m (x.1*b x)) by ring, exp_sub, exp_log (laplaceScale_pos ht),
    exp_add, laplaceScale, laplaceScale, logTime,
    show B.lam-C.lam = -C.lam - -B.lam by ring,
    show (C.m:ℝ)-B.m = ((C.m:ℝ)-1)-(B.m-1 : ℝ) by ring,
    rpow_sub hp, rpow_sub hl ((C.m:ℝ)-1) ((B.m:ℝ)-1)]
  field_simp

omit [Fintype I] in
theorem worse_fit (B C : Basin q) (hb : MomentWindow (inProbability P) b 1)
    {d : ℝ} (hd : 0 < d)
    (hf : Tendsto (fun x => C.fit Xs x - B.fit Xs x) (inProbability P) (𝓝 d))
    (v ρ : ℝ) :
    Tendsto (fun x => (L x)^ρ * price C Xs b (fitScale B Xs b) x v)
      (inProbability P) (𝓝 0) := by
  let θ := 1 - (ρ + ((C.m:ℝ)-B.m))
  have hu := ((tendsto_exp_neg_mul_div_laplaceScale (lam := B.lam-C.lam)
    (theta := θ) (half_pos hd)).comp hb.scale).const_mul (exp (-v))
  rw [mul_zero] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hb.scale.eventually_gt_atTop 1] with x hx
    exact mul_nonneg (rpow_pos_of_pos (log_pos hx) ρ).le
      (mul_pos (exp_pos _) (laplaceScale_pos hx)).le
  filter_upwards [hb.scale.eventually_gt_atTop 1, hf.eventually_const_lt (half_lt_self hd)]
    with x hx he
  have hp := zero_lt_one.trans hx
  have hl := log_pos hx
  rw [ratio _ _ _ hx, comp_apply, laplaceScale, logTime, show θ-1 = -(ρ+((C.m:ℝ)-B.m))
    by unfold θ; ring, rpow_neg hp.le, rpow_neg hl.le, rpow_add hl]
  have hv := exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left he.le hp.le))
  rw [← mul_inv, div_inv_eq_mul]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (exp_pos _).le)
      (rpow_pos_of_pos hp _).le) (rpow_pos_of_pos hl _).le)
      (rpow_pos_of_pos hl _).le).trans_eq (by ring)

omit [Fintype I] in
theorem higher_rlct (B C : Basin q) (hb : MomentWindow (inProbability P) b 1)
    (hf : B.fit Xs =ᶠ[inProbability P] C.fit Xs) (hl : B.lam < C.lam) (v ρ : ℝ) :
    Tendsto (fun x => (L x)^ρ * price C Xs b (fitScale B Xs b) x v)
      (inProbability P) (𝓝 0) := by
  have hh := isLittleO_log_rpow_rpow_atTop (ρ+((C.m:ℝ)-B.m)) (sub_pos.mpr hl)
  have he := (hh.tendsto_div_nhds_zero.comp hb.scale).const_mul (exp (-v))
  rw [mul_zero] at he
  refine he.congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1, hf] with x hx hh
  rw [ratio _ _ _ hx, hh, sub_self, mul_zero, neg_zero, exp_zero, mul_one, logTime,
    comp_apply, rpow_add (log_pos hx), ← neg_sub C.lam,
    rpow_neg (zero_lt_one.trans hx).le]
  ring

omit [MeasurableSpace Ω] in
theorem multiplicity {x : ℕ × Ω} (ht : 1 < x.1 * b x) (hf : B.fit Xs x = C.fit Xs x)
    (hl : B.lam = C.lam) (hm : C.m ≤ B.m) (v : ℝ) :
    price C Xs b (fitScale B Xs b) x v = exp (-v) * (1/L x)^(B.m-C.m) := by
  have hp : 0 < L x := log_pos ht
  rw [ratio _ _ _ ht, hf, hl, sub_self, sub_self, mul_zero, neg_zero, exp_zero, rpow_zero,
    mul_one, mul_one, ← neg_sub (B.m:ℝ), ← Nat.cast_sub hm, rpow_neg hp.le, rpow_natCast,
    one_div, inv_pow]

/-- An admissible winner. Integrability of reference log likelihoods
is needed only to compare different losses. -/
def Ahead (B C : Basin q) : Prop :=
  (B.loss < C.loss ∧ Integrable B.reference q ∧ Integrable C.reference q) ∨
    (B.reference =ᵐ[q] C.reference ∧
      (B.lam < C.lam ∨ B.lam = C.lam ∧ C.m ≤ B.m))

def active (D : I → Basin q) (j : I) (v : I → ℝ) (i : I) :=
  if (D j).loss = (D i).loss ∧ (D j).lam = (D i).lam then exp (-v i) else 0

def delay (D : I → Basin q) (j i : I) := (D j).m - (D i).m

/-- A log charge realizing any specified inverse-log delays. -/
def charge (D : I → Basin q) (b : ℕ × Ω → ℝ) (v : I → ℝ) (g : I → ℕ)
    (x : ℕ × Ω) (i : I) :=
  Coexistence.Balance.poleCharge D b v x i + g i * log (logTime b x)

omit [Fintype I] [IsProbabilityMeasure P] in
theorem measurable_charge (D : I → Basin q) (v : I → ℝ) (g : I → ℕ)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (i : I) (n : ℕ) :
    AEMeasurable (fun ω => charge D b v g (n, ω) i) P :=
  (Coexistence.Balance.poleCharge_measurable D v hm i n).add
    ((((hm n).const_mul (n:ℝ)).log.log).const_mul _)

variable [IsProbabilityMeasure q]
  (hiid : IsIIDSample q Xs P) (hb : MomentWindow (inProbability P) b 1)

private theorem mass_pos {j : I} (hj : g j = 0) (hp : 0 < p j) (h : ∀ i, 0 ≤ p i) :
    0 < ∑ i, anchor D p g i := by
  refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ j, ?_⟩
  · unfold anchor
    split
    · exact mul_nonneg (h _) (D i).amplitude_pos.le
    exact le_rfl
  rw [anchor, ite_eq_left hj]
  exact mul_pos hp (D j).amplitude_pos

include hiid hb

/-- Ordinary fixed priors. The delays are differences of multiplicity
at the best loss and learning coefficient. Lower tiers contribute
nothing at any log order. -/
theorem fixed (j : I) (v : I → ℝ) (hj : ∀ i, Ahead (D j) (D i)) (ρ : ℝ) :
    Pricing D Xs P b (fitScale (D j) Xs b) (fun _ => v) (active D j v) (delay D j) ρ 0 where
  mass := by
    refine mass_pos (j := j) (by simp [delay]) (by simp [active, exp_pos]) ?_
    intro i
    unfold active
    split <;> positivity
  rate i := by
    rcases hj i with ⟨hl, h₁, h₂⟩ | ⟨hr, hh⟩
    · have ht := ((D i).fit_tendsto hiid h₂).sub ((D j).fit_tendsto hiid h₁)
      simpa only [active, hl.ne, false_and, ite_false, zero_mul, sub_zero, Pi.zero_apply]
        using worse_fit _ _ hb (sub_pos.mpr hl) ht (v i) ρ
    have hf : (D j).fit Xs =ᶠ[inProbability P] (D i).fit Xs :=
      eventually_of_ae (.of_forall fun n =>
        (Coexistence.Window.fit_agrees hiid hr).mono fun _ h => h n)
    rcases hh with hl | ⟨hl, hm⟩
    · simpa only [active, hl.ne, and_false, ite_false, zero_mul, sub_zero, Pi.zero_apply]
        using higher_rlct _ _ hb hf hl (v i) ρ
    have he : (D j).loss = (D i).loss := congrArg Neg.neg (integral_congr_ae hr)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.scale.eventually_gt_atTop 1, hf] with x hx hx'
    rw [multiplicity hx hx' hl hm, active, ite_eq_left (And.intro he hl), delay,
      sub_self, mul_zero, Pi.zero_apply]

/-- When the empirical fits agree there is no integrability assumption
on them. The prior correction can match unequal pole types, or
deliberately place a basin at a later order. -/
theorem delayed (j : I) (v : I → ℝ) (g : I → ℕ) (hj : g j = 0)
    (hr : ∀ i, (D j).reference =ᵐ[q] (D i).reference) (ρ : ℝ) :
    Pricing D Xs P b (Coexistence.Balance.fitCost (D j) Xs b)
      (charge D b v g) (fun i => exp (-v i)) g ρ 0 where
  mass := mass_pos hj (exp_pos _) (fun _ => (exp_pos _).le)
  rate i := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hb.scale.eventually_gt_atTop 1,
      eventually_of_ae (p := fun x => (D j).fit Xs x = (D i).fit Xs x)
        (.of_forall fun n => (Coexistence.Window.fit_agrees hiid (hr i)).mono fun _ h => h n)]
      with x ht hf
    have hl : 0 < L x := log_pos ht
    have hp : 0 < laplaceScale (D i).lam (D i).m (x.1 * b x) := laplaceScale_pos ht
    rw [price, Coexistence.Balance.fitCost, hf, sub_self, zero_sub, charge,
      Coexistence.Balance.poleCharge, neg_add, neg_add, exp_add, exp_add, exp_neg (log _),
      exp_log hp, exp_neg (_ * _), exp_nat_mul, exp_log hl, one_div, inv_pow,
      mul_right_comm _ _ (laplaceScale _ _ _), mul_assoc (exp _), inv_mul_cancel₀ hp.ne',
      mul_one, sub_self, mul_zero, Pi.zero_apply]

theorem balanced (j : I) (v : I → ℝ) (hr : ∀ i, (D j).reference =ᵐ[q] (D i).reference) (ρ : ℝ) :
    Pricing D Xs P b (Coexistence.Balance.fitCost (D j) Xs b)
      (Coexistence.Balance.poleCharge D b v) (fun i => exp (-v i)) 0 ρ 0 := by
  have he : charge D b v 0 = Coexistence.Balance.poleCharge D b v := by
    funext x i
    simp [charge]
  rw [← he]
  exact delayed hiid hb j v 0 rfl hr ρ

omit hiid hb [MeasurableSpace Ω] [Fintype I] in
theorem weight_eq {x : ℕ × Ω} (ht : 1 < x.1 * b x) (i : I) :
    weight D Xs b H d x i = price (D i) Xs b H x (d x i) * (D i).normalized Xs b x := by
  have hp : 0 < laplaceScale (D i).lam (D i).m (x.1*b x) := laplaceScale_pos ht
  rw [weight, referenceWeight, price, factor, normalized, mul_assoc, mul_assoc,
    mul_div_cancel₀ _ ((D i).population_pos _).ne', mul_div_cancel₀ _ hp.ne']

variable (hp : Pricing D Xs P b H d p g ρ δ) (hr : 0 < ρ)

include hp

/-- Replacing each price by its proposed log monomial leaves a drift
at the target order. The amplitude converts price drift into mass. -/
theorem weight_error (i : I) :
    Tendsto (fun x => (L x)^ρ * (weight D Xs b H d x i -
      p i * (1/L x)^(g i) * (D i).normalized Xs b x)) (inProbability P)
      (𝓝 (δ i * (D i).amplitude)) := by
  refine ((hp.rate i).mul ((D i).tempering hiid hb.zero hb.scale).relative_limit).congr' ?_
  filter_upwards [hb.scale.eventually_gt_atTop 1] with x hx
  rw [weight_eq hx, normalized, mul_assoc, sub_mul]

include hr

omit hiid in
theorem price_limit (i : I) :
    Tendsto (fun x => price (D i) Xs b H x (d x i)) (inProbability P)
      (𝓝 (if g i = 0 then p i else 0)) := by
  have hv := (hp.rate i).div_atTop ((tendsto_rpow_atTop hr).comp hb.log_top)
  have hv' : Tendsto (fun x => price (D i) Xs b H x (d x i) - p i * (1/L x)^(g i))
      (inProbability P) (𝓝 0) := by
    refine hv.congr' ?_
    filter_upwards [hb.log_top.eventually_gt_atTop 0] with x hx
    exact mul_div_cancel_left₀ _ (rpow_pos_of_pos hx _).ne'
  have ht := ((tendsto_const_nhds (x := (1:ℝ))).div_atTop hb.log_top |>.pow (g i)).const_mul (p i)
  by_cases hi : g i = 0
  · simpa only [sub_add_cancel, hi, pow_zero, mul_one, ite_true, zero_add] using hv'.add ht
  simpa only [sub_add_cancel, zero_pow hi, mul_zero, ite_eq_right hi, zero_add] using hv'.add ht

theorem weight_limit (i : I) :
    Tendsto (fun x => weight D Xs b H d x i) (inProbability P)
      (𝓝 (anchor D p g i)) := by
  have ht := (hp.price_limit hb hr i).mul ((D i).tempering hiid hb.zero hb.scale).relative_limit
  rw [ite_mul, zero_mul] at ht
  exact ht.congr' ((hb.scale.eventually_gt_atTop 1).mono fun _ hx => (weight_eq hx i).symm)

theorem total_limit :
    Tendsto (total D Xs b H d) (inProbability P) (𝓝 (∑ i, anchor D p g i)) :=
  tendsto_finsetSum _ fun i _ => hp.weight_limit hiid hb hr i

theorem probabilities [Nonempty I] (i : I) :
    Tendsto (fun x : ℕ × Ω => Coexistence.empirical D Xs b d x.1 x.2 i) (inProbability P)
      (𝓝 (((∑ j, anchor D p g j)⁻¹ • anchor D p g) i)) := by
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul]
  refine ((hp.weight_limit hiid hb hr i).div (hp.total_limit hiid hb hr) hp.mass.ne').congr' ?_
  filter_upwards [Coexistence.Balance.valid hiid D] with x hx
  exact (Coexistence.empirical_eq hx b H d i).symm

/-- Resolve a component with vanishing posterior weight. At precision
τ it can enter through its own multiplicity delay, through the price
drift, or through both. This includes inactive components. -/
theorem mass_scale [Nonempty I] (i : I) {τ : ℝ} (ht : τ ≤ g i) (hd : τ ≤ ρ) :
    Tendsto (fun x => (L x)^τ * Coexistence.empirical D Xs b d x.1 x.2 i)
      (inProbability P) (𝓝 (((if τ = g i then p i else 0) +
        (if τ = ρ then δ i else 0)) * (D i).amplitude / ∑ j, anchor D p g j)) := by
  have h₁ : Tendsto (fun x => (L x)^τ *
      (price (D i) Xs b H x (d x i) - p i * (1/L x)^(g i))) (inProbability P)
      (𝓝 (if τ = ρ then δ i else 0)) := by
    split_ifs with he
    · exact he.symm ▸ hp.rate i
    exact decrease (bounded (hp.rate i)) hb.log_top (lt_of_le_of_ne hd he)
  have h₂ : Tendsto (fun x => (L x)^τ * (p i * (1/L x)^(g i))) (inProbability P)
      (𝓝 (if τ = g i then p i else 0)) := by
    have hl : Tendsto (fun x => (L x)^(τ - g i)) (inProbability P)
        (𝓝 (if τ = g i then 1 else 0)) := by
      split_ifs with he
      · simp [he]
      simpa only [comp_def, neg_sub] using
        (tendsto_rpow_neg_atTop (sub_pos.mpr (lt_of_le_of_ne ht he))).comp hb.log_top
    have hv := hl.const_mul (p i)
    simp only [mul_ite, mul_one, mul_zero] at hv
    refine hv.congr' ?_
    filter_upwards [hb.log_top.eventually_gt_atTop 0] with x hx
    rw [rpow_sub hx, rpow_natCast, one_div, inv_pow]
    ring
  have he := (((h₂.add h₁).mul
    ((D i).tempering hiid hb.zero hb.scale).relative_limit).div
    (hp.total_limit hiid hb hr) hp.mass.ne')
  refine he.congr' ?_
  filter_upwards [Coexistence.Balance.valid hiid D, hb.scale.eventually_gt_atTop 1] with x hx hx'
  rw [Coexistence.empirical_eq hx b H d, weight_eq hx', Pi.div_apply, normalized]
  ring

end Pricing
end Rati.SLT.Phase.Basin.Mixed
