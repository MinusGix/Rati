/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OrderedRounding
import RatiSLT.ScoreTail

/-! # The mass of a single action record

Every signal in the prior gives probability at most qⁿ to any one
record, where q is the larger action probability at unit signal.
The same bound holds under each report-weighted fair sampling law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Irrationality Rati.Learning MeasureTheory Set ProductModel Atom Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a b : ι → Bool} {r ρ p z : ℝ}

def actionCap := choice 1 true

theorem actionCap_mem : actionCap ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨choice_pos _ _, ?_⟩
  have hh := (choice 1).sum_eq_one
  rw [Fintype.sum_bool] at hh
  unfold actionCap
  linarith only [hh, choice_pos 1 false]

theorem choice_le_cap (hz : |z| ≤ 1) (i : Bool) : choice z i ≤ actionCap := by
  have h (y : ℝ) (hy : y ≤ 1) : choice y true ≤ choice 1 true := by
    simp only [choice, boltzPolicy_apply, Fintype.sum_bool, sign, ↓reduceIte, one_mul, neg_mul,
      mul_one, Bool.false_eq_true]
    rw [div_le_div_iff₀ (by positivity) (by positivity), mul_add, mul_add,
      mul_comm (Real.exp y) (Real.exp 1), add_le_add_iff_left, ← Real.exp_add,
      ← Real.exp_add, Real.exp_le_exp]
    linarith
  cases i
  · have he : choice z false = choice (-z) true := by simp [choice, sign, add_comm]
    rw [he]
    exact h _ (neg_le.mpr (abs_le.mp hz).1)
  exact h _ (abs_le.mp hz).2

theorem likelihood_cap (hd : ∀ i, |d i| ≤ 1) (hz : |z| ≤ 1) (a : ι → Bool) :
    likelihood d a z ≤ actionCap ^ Fintype.card ι := by
  unfold likelihood
  refine (Finset.prod_le_prod₀ (fun _ _ => (choice_pos _ _).le)
    (fun i _ => choice_le_cap (z := d i * z) ?_ (a i))).trans_eq (by simp)
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) hz).trans (hd i)

variable [DecidableEq ι]

variable {α : Type*} [Fintype α] {φ : α → ι → Bool} {δ : ℝ}

/-- The likelihood share of one record within the chosen family of completions. -/
def BlockBound (d : ι → ℝ) (φ : α → ι → Bool) (δ : ℝ) : Prop :=
  ∀ z, |z| ≤ 1 → ∀ a, likelihood d (φ a) z ≤ δ * ∑ b, likelihood d (φ b) z

theorem whole_bound (hd : ∀ i, |d i| ≤ 1) :
    BlockBound d (fun a => a) (actionCap ^ Fintype.card ι) := by
  intro x hx a
  have he : ∑ b : ι → Bool, likelihood d b x = 1 := (probeChannel d x).sum_eq_one
  rw [he, mul_one]
  exact likelihood_cap hd hx a

omit [DecidableEq ι] in
theorem BlockBound.direct_bound {f : ℝ → ℝ}
    (hd : BlockBound d φ δ) (hf : IntegrableOn f ProductModel.unitInterval)
    (hn : ∀ x, |x| ≤ 1 → 0 ≤ f x) (a : α) :
    direct (likelihood d (φ a)) f ≤ δ *
      ∑ b, direct (likelihood d (φ b)) f := by
  classical
  have hi (b : α) : IntegrableOn (fun x => f x * likelihood d (φ b) x)
      ProductModel.unitInterval :=
    hf.mul_continuousOn (continuous_likelihood _ _).continuousOn isCompact_Icc
  unfold direct
  rw [← Finset.sum_div, ← integral_finsetSum _ (f := fun b x => f x * likelihood d (φ b) x)
    (fun b _ => hi b), ← mul_div_assoc, ← integral_const_mul]
  apply div_le_div_of_nonneg_right _ zero_le_two
  refine setIntegral_mono_on (hi a) ((integrable_finsetSum _ (fun b _ => hi b)).const_mul _)
    measurableSet_Icc ?_
  intro x hx
  rw [← Finset.mul_sum, mul_left_comm δ]
  exact mul_le_mul_of_nonneg_left (hd x (abs_le.mpr hx) a) (hn x (abs_le.mpr hx))

omit [DecidableEq ι] in
theorem fair_likelihood (d : ι → ℝ) (a : ι → Bool) :
    likelihood d a 0 = (2 : ℝ)⁻¹ ^ Fintype.card ι := by
  simp [likelihood, choice_zero, ProbDist.uniform_apply]

def mixedDen (d : ι → ℝ) (r ρ : ℝ) (a : ι → Bool) :=
  r * likelihood d a 0 + mixture ρ (likelihood d a) 1

omit [DecidableEq ι] in
theorem mixedDen_mono (hρ : 0 ≤ ρ) (he : |score d 0 a| ≤ |score d 0 b|) (r : ℝ) :
    mixedDen d r ρ a ≤ mixedDen d r ρ b := by
  have h₀ (u : ι → Bool) :
      direct (likelihood d u) (signalDensity ρ 0) = mixture ρ (likelihood d u) 1 := by
    rw [← signal_density (continuous_likelihood d u) ρ le_rfl]
    have ht : signalTilt 0 (likelihood d u) = likelihood d u := by ext; simp [signalTilt]
    simp [signalNumerator, ht, mixture, Pi.one_def]
  have hm := (density_even ρ le_rfl).evidence_mono (fun x hx =>
    mul_nonneg (Real.rpow_nonneg (abs_nonneg x) _) (priorDensity_pos hρ hx).le) he
  rw [h₀, h₀, fair_likelihood d b, ← fair_likelihood d a,
    div_le_div_iff_of_pos_right (likelihood_pos _ _ _)] at hm
  simp only [mixedDen, fair_likelihood]
  exact add_le_add le_rfl hm

omit [DecidableEq ι] in
theorem BlockBound.mixed_atom (hd : BlockBound d φ δ) (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ)
    {f : ℝ → ℝ} {g : (ι → Bool) → ℝ}
    (hf : IntegrableOn f ProductModel.unitInterval) (hn : ∀ x, |x| ≤ 1 → 0 ≤ f x)
    (he : ∀ a, g a = direct (likelihood d a) f / mixedDen d r ρ a)
    (hg : ∀ a, 0 ≤ g a) (ho : ∀ a b, |score d 0 a| ≤ |score d 0 b| → g a ≤ g b)
    (a : α) : g (φ a) ≤ δ * ∑ b, g (φ b) := by
  have hh (u : ι → Bool) : 0 < mixedDen d r ρ u := mixed_evidence_pos hr hρ _ _
  refine ratio_atom_bound (Z := fun a => |score d 0 (φ a)|) (f := g ∘ φ) (B := mixedDen d r ρ ∘ φ)
    (fun x => hh _) (fun x => hg _) (fun _ _ h => mixedDen_mono hρ h _)
    (fun _ _ => ho _ _) hδ (fun x => ?_) a
  have hx (u) : g u * mixedDen d r ρ u = direct (likelihood d u) f :=
    (div_eq_iff (hh u).ne').mp (he u).symm |>.symm
  simp only [Function.comp_apply, hx]
  exact hd.direct_bound hf hn x

private theorem lift_ratio {u v x y : ℝ} (hu : 0 < u) (he : u ≤ v) (hx : 0 ≤ x)
    (hc : x * v ≤ u * y) : x ≤ y :=
  (mul_le_mul_iff_left₀ hu).mp ((mul_le_mul_of_nonneg_left he hx).trans
    (hc.trans_eq (mul_comm _ _)))

omit [DecidableEq ι] in
theorem fullMoment_mono (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (he : |score d 0 a| ≤ |score d 0 b|) :
    fullMoment r ρ p (likelihood d a) ≤ fullMoment r ρ p (likelihood d b) :=
  lift_ratio (signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ le_rfl)
    (nonnull_mono hr hρ he)
    (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hρ hp hr).1.le
    ((reward_rank_iff hr hρ hp).mpr he)

omit [DecidableEq ι] in
theorem signalMoment_mono (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
    (he : |score d 0 a| ≤ |score d 0 b|) :
    signalMoment r ρ p (likelihood d a) ≤ signalMoment r ρ p (likelihood d b) := by
  rcases hp.eq_or_lt with rfl | hp'
  · exact nonnull_mono hr hρ he
  exact lift_ratio (signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ le_rfl)
    (nonnull_mono hr hρ he)
    (signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ hp).le
    ((signal_rank_iff hr hρ le_rfl hp').mpr he)

omit [DecidableEq ι] in
theorem BlockBound.signal_atom (hd : BlockBound d φ δ) (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
    (a : α) :
    signalMoment r ρ p (likelihood d (φ a)) ≤
      δ * ∑ b, signalMoment r ρ p (likelihood d (φ b)) := by
  refine hd.mixed_atom hδ hr hρ (density_even ρ hp).integrable (fun x hx => ?_) (fun u => ?_)
    (fun _ => (signalMoment_pos (continuous_likelihood _ _) (likelihood_pos _ _) hr hρ hp).le)
    (fun _ _ => signalMoment_mono hr hρ hp) a
  · by_cases h : x = 0
    · simpa [signalDensity, h] using Real.rpow_nonneg (le_refl (0 : ℝ)) p
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (priorDensity_pos hρ ⟨abs_pos.mpr h, hx⟩).le
  rw [signalMoment, signal_density (continuous_likelihood d u) ρ hp, mixedDen]

omit [DecidableEq ι] in
theorem BlockBound.reward_atom (hd : BlockBound d φ δ) (hδ : 0 ≤ δ)
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (a : α) :
    fullMoment r ρ p (likelihood d (φ a)) ≤
      δ * ∑ b, fullMoment r ρ p (likelihood d (φ b)) := by
  refine hd.mixed_atom hδ hr hρ (reward_even ρ hp.le).integrable (fun x hx => ?_) (fun u => ?_)
    (fun _ => (fullMoment_mem (continuous_likelihood _ _) (likelihood_pos _ _) hρ hp hr).1.le)
    (fun _ _ => fullMoment_mono hr hρ hp) a
  · exact add_nonneg (Real.rpow_nonneg (abs_nonneg _) _) (mul_nonneg (div_nonneg hρ hp.le)
      (sub_nonneg.mpr (Real.rpow_le_one (abs_nonneg _) hx hp.le)))
  rw [fullMoment, reward_density (continuous_likelihood d u) ρ hp, mixedDen]

theorem signal_atom (hd : ∀ i, |d i| ≤ 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 ≤ p)
    (a : ι → Bool) :
    signalMoment r ρ p (likelihood d a) ≤
      actionCap ^ Fintype.card ι * ∑ b, signalMoment r ρ p (likelihood d b) :=
  (whole_bound hd).signal_atom (pow_nonneg actionCap_mem.1.le _) hr hρ hp a

theorem reward_atom (hd : ∀ i, |d i| ≤ 1) (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hp : 0 < p)
    (a : ι → Bool) :
    fullMoment r ρ p (likelihood d a) ≤
      actionCap ^ Fintype.card ι * ∑ b, fullMoment r ρ p (likelihood d b) :=
  (whole_bound hd).reward_atom (pow_nonneg actionCap_mem.1.le _) hr hρ hp a

end Rati.SLT.DiscountProbe.Local
