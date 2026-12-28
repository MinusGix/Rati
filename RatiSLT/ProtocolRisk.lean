/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProtocolTransfer

/-!
# The adaptive threshold for point estimation

Divergence of accumulated strength in probability at any one signal
is equivalent to uniform mean-square estimation on [-1,1]. It is even
equivalent to distinguishing one fixed pair of different signals there.
The estimator uses only the actual record of chosen probes and actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Protocol
open Rati.Learning Filter
open scoped Topology

variable {n : ℕ} {A : Type*} [Fintype A] (P : Protocol n A)

def risk (est : A → ℝ) (u : ℝ) := (P.law u).expect fun x => (est x - u) ^ 2

def estimate (x : A) := DiscountProbe.estimate (P.design x) (P.actions x)

/-- Even controlling only expected strength, a short experiment
cannot distinguish two nearby rewards reliably. -/
theorem pair_risk_lower {h : ℝ} (hsmall : (P.law (-h)).expect P.strength * h ^ 2 ≤ 1 / 4)
    (est : A → ℝ) : h ^ 2 / 2 ≤ max (P.risk est (-h)) (P.risk est h) := by
  have hp := pinsker_ineq (P.law (-h)) (P.law h) (P.absCont _ _)
  have ht : tvDist (P.law (-h)) (P.law h) ≤ 1 / 2 := by
    nlinarith only [hp, P.kl_upper (-h) h, hsmall]
  refine le_trans ?_ (two_point_square_loss (P.law (-h)) (P.law h) (-h) h est)
  rw [show (-h - h) ^ 2 / 4 = h ^ 2 by ring]
  nlinarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg h)]

/-- Truncation at any fixed K. A uniform mean bound after multiplication
by the square root of the realized scale suffices for consistency. -/
theorem mean_le_weakMass {g : A → ℝ} {u b C : ℝ} (hb : ∀ x, 0 ≤ g x ∧ g x ≤ b)
    (hc : (P.law u).expect (fun x => Real.sqrt (2 + P.strength x) * g x) ≤ C)
    {K : ℝ} (hK : 0 ≤ K) :
    (P.law u).expect g ≤ b * P.weakMass u K + C / Real.sqrt (2 + K) := by
  let J (x : A) : ℝ := if P.strength x ≤ K then 1 else 0
  have hj : (P.law u).expect J = P.weakMass u K := by
    simp [J, ProbDist.expect, weakMass, mul_ite]
  have ht : 0 < Real.sqrt (2 + K) := by positivity
  have h (x : A) : g x ≤ b * J x +
      (Real.sqrt (2 + K))⁻¹ * (Real.sqrt (2 + P.strength x) * g x) := by
    unfold J
    by_cases hx : P.strength x ≤ K
    · rw [ite_eq_left hx, mul_one]
      exact (hb x).2.trans (le_add_of_nonneg_right
        (mul_nonneg (inv_pos.mpr ht).le (mul_nonneg (Real.sqrt_nonneg _) (hb x).1)))
    rw [ite_eq_right hx, mul_zero, zero_add, le_inv_mul_iff₀ ht]
    exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (by linarith)) (hb x).1
  have he := (P.law u).expect_mono h
  rw [ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_const_mul, hj,
    inv_mul_eq_div] at he
  exact he.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hc ht.le))

private theorem estimation_square {B s u v : ℝ} (hb : 0 ≤ B) (hu : |u| ≤ 1)
    (he : (curvature * (1 + B)) ^ 2 * (v - u) ^ 2 ≤ (s - u) ^ 2) :
    (2 + B) * (v - u) ^ 2 ≤ 16 / curvature ^ 2 * Real.exp (s ^ 2 / (2 * (B + 2))) := by
  have hk := curvature_pos
  have ht : 0 < 2 + B := by linarith
  have hu' : u ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hs : (s - u) ^ 2 ≤ 2 * (s ^ 2 + 1) := by nlinarith only [hu', sq_nonneg (s + u)]
  have ha : (curvature * (2 + B)) ^ 2 * (v - u) ^ 2 ≤ 8 * (s ^ 2 + 1) := by
    have hle : (curvature * (2 + B)) ^ 2 ≤ (2 * (curvature * (1 + B))) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by nlinarith only [hk,hb]) _
    linarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg (v - u)), he, hs]
  have hlow := Real.add_one_le_exp (s ^ 2 / (2 * (B + 2)))
  have hlow' : s ^ 2 + 1 ≤ 2 * (2 + B) * Real.exp (s ^ 2 / (2 * (B + 2))) := by
    rw [add_comm B 2] at hlow ⊢
    field_simp at hlow
    linarith only [hb, hlow]
  have hfinal : (2 + B) * (v - u) ^ 2 ≤ 16 / curvature ^ 2 * Real.exp (s ^ 2 / (2 * (B + 2))) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    apply (mul_le_mul_iff_left₀ ht).mp
    linarith only [ha, hlow']
  exact hfinal

private theorem estimation_comparison {B s u v : ℝ} (hb : 0 ≤ B) (hu : |u| ≤ 1)
    (he : (curvature * (1 + B)) ^ 2 * (v - u) ^ 2 ≤ (s - u) ^ 2) :
    Real.sqrt (2 + B) * (v - u) ^ 2 ≤ 16 / curvature ^ 2 *
      (Real.exp (s ^ 2 / (2 * (B + 2))) * Real.sqrt (2 / (B + 2))) := by
  have hfinal := estimation_square hb hu he
  have ht : 0 < 2 + B := by linarith
  have hk := curvature_pos
  rw [add_comm B 2] at hfinal ⊢
  rw [← mul_assoc, Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), ← mul_div_assoc,
    le_div_iff₀ (by positivity), mul_right_comm, ← sq, Real.sq_sqrt ht.le]
  exact hfinal.trans (le_mul_of_one_le_right (by positivity) (by
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_nonneg 2]))

theorem estimate_weighted_risk (hP : P.Bounded) {u : ℝ} (hu : |u| ≤ 1) :
    (P.law u).expect (fun x => Real.sqrt (2 + P.strength x) * (P.estimate x - u) ^ 2) ≤
      16 / curvature ^ 2 := by
  have h (x : A) := estimation_comparison (P.strength_nonneg x) hu
    (estimate_score_bound (hP x) hu (P.actions x))
  have he := (P.law u).expect_mono h
  rw [ProbDist.expect_const_mul] at he
  exact he.trans (mul_le_of_le_one_right (by positivity) (P.score_mixture u (by norm_num)))

theorem estimate_risk_le (hP : P.Bounded) {u : ℝ} (hu : |u| ≤ 1)
    {K : ℝ} (hK : 0 ≤ K) :
    P.risk P.estimate u ≤ 4 * P.weakMass u K + (16 / curvature ^ 2) / Real.sqrt (2 + K) := by
  refine P.mean_le_weakMass (fun x => ⟨sq_nonneg _, ?_⟩) (P.estimate_weighted_risk hP hu) hK
  have he : |P.estimate x| ≤ 1 := estimate_mem _ _
  have h := (abs_sub (P.estimate x) u).trans (add_le_add he hu)
  rw [← sq_abs]
  nlinarith [abs_nonneg (P.estimate x - u)]

variable {E : ℕ → Type*} [∀ n, Fintype (E n)] {Q : ∀ n, Protocol n (E n)}

/-- Growth at one signal makes bounded experiments uniformly improbable
over all admissible signals. -/
theorem Grows.uniform_weakMass {v : ℝ} (h : Grows Q v) {K δ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ 1 → (Q n).weakMass u K < δ := by
  have he := ((h.at_signal 0) K hK).const_mul (Real.exp K)
  rw [mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds (sq_pos_of_pos hδ))] with n hn u hu
  have hs : (0 - u) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hu 2
  have ht : (Q n).weakMass u K ^ 2 < δ ^ 2 := by
    exact ((Q n).weakMass_transfer u 0 K).trans_lt
      ((mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hs))
        ((Q n).weakMass_nonneg _ _)).trans_lt hn)
  exact lt_of_not_ge fun h' => ht.not_ge (pow_le_pow_left₀ hδ.le h' 2)

/-- A convenient truncation scale for the inverse square root bound. -/
theorem exists_cutoff {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∃ K ≥ (0 : ℝ), C / Real.sqrt (2 + K) < δ := by
  have ht : Tendsto (fun K : ℝ => 2 + K) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_left (by norm_num)) tendsto_id
  have h := (Real.tendsto_sqrt_atTop.comp ht).inv_tendsto_atTop.const_mul C
  rw [mul_zero] at h
  simpa only [Pi.inv_apply, Function.comp_apply, div_eq_mul_inv] using
    ((eventually_ge_atTop (0 : ℝ)).and (h.eventually (gt_mem_nhds hδ))).exists

theorem Grows.uniform_estimate {v : ℝ} (h : Grows Q v) (hb : ∀ n, (Q n).Bounded)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ u : ℝ, |u| ≤ 1 → (Q n).risk (Q n).estimate u < ε := by
  obtain ⟨K, hK, hc⟩ := exists_cutoff (half_pos hε) (16 / curvature ^ 2)
  filter_upwards [h.uniform_weakMass hK (by positivity : 0 < ε / 8)] with n hn u hu
  exact ((Q n).estimate_risk_le (hb n) hu hK).trans_lt (by linarith only [hn u hu, hc])

theorem Grows.estimate_tendsto {v : ℝ} (h : Grows Q v) (hb : ∀ n, (Q n).Bounded)
    {u : ℝ} (hu : |u| ≤ 1) :
    Tendsto (fun n => (Q n).risk (Q n).estimate u) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun _ he => Eventually.of_forall fun n => he.trans_le ?_,
    fun _ he => (h.uniform_estimate hb he).mono fun n hn => hn u hu⟩
  exact Finset.sum_nonneg fun x _ => mul_nonneg (((Q n).law u).nonneg x) (sq_nonneg _)

theorem tv_of_pair_estimation {u v : ℝ} (huv : u ≠ v) (est : ∀ n, E n → ℝ)
    (hu : Tendsto (fun n => (Q n).risk (est n) u) atTop (𝓝 0))
    (hv : Tendsto (fun n => (Q n).risk (est n) v) atTop (𝓝 0)) :
    Tendsto (fun n => tvDist ((Q n).law u) ((Q n).law v)) atTop (𝓝 1) := by
  have ht := (hu.max hv).div_const ((u - v) ^ 2 / 4)
  rw [max_self, zero_div] at ht
  have ht' := ht.const_sub 1
  rw [sub_zero] at ht'
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le ht' tendsto_const_nhds ?_
    (fun _ => tvDist_le_one _ _)
  intro n
  rw [sub_le_comm, le_div_iff₀ (by have := sub_ne_zero.mpr huv; positivity), mul_comm]
  exact two_point_square_loss _ _ u v (est n)

/-- Distinguishing *one* pair of admissible signals is already equivalent
to growing strength, defined at any fixed reference signal. -/
theorem tv_tendsto_one_iff (hb : ∀ n, (Q n).Bounded) {u v : ℝ}
    (hu : |u| ≤ 1) (hv : |v| ≤ 1) (huv : u ≠ v) (z : ℝ) :
    Tendsto (fun n => tvDist ((Q n).law u) ((Q n).law v)) atTop (𝓝 1) ↔ Grows Q z := by
  refine ⟨fun h => (grows_of_tv h).at_signal z, fun h => ?_⟩
  exact tv_of_pair_estimation huv (fun n => (Q n).estimate)
    (h.estimate_tendsto hb hu) (h.estimate_tendsto hb hv)

/-- Pointwise consistency for every reward is equivalent to the
information threshold. The constructive direction even gives uniform
mean-square consistency via Grows.uniform_estimate. -/
theorem consistent_iff (hb : ∀ n, (Q n).Bounded) (z : ℝ) :
    (∃ est : ∀ n, E n → ℝ, ∀ u : ℝ, |u| ≤ 1 →
      Tendsto (fun n => (Q n).risk (est n) u) atTop (𝓝 0)) ↔ Grows Q z := by
  constructor
  · rintro ⟨est, h⟩
    exact (grows_of_tv (tv_of_pair_estimation zero_ne_one est (h 0 (by norm_num))
      (h 1 (by norm_num)))).at_signal z
  · exact fun h => ⟨fun n => (Q n).estimate, fun _ hu => h.estimate_tendsto hb hu⟩

end Rati.SLT.DiscountProbe.Protocol
