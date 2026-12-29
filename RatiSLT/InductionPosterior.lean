/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import RatiSLT.InductionGibbs
import RatiSLT.InductionLogWealth

/-!
# Predictions about the next success

Assume the datum is always a success. At parameter w its probability
is exp(-K(w)), so K really is the excess log loss relative to a perfect
fit. The posterior probability of failure is the discount. We prove a
quadratic summability estimate using the normalization alone.
-/

noncomputable section
namespace Rati.SLT.Disclosure

open MeasureTheory Filter SingularLearningTheory Asymptotics
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
    {K : W → ℝ} {l m : ℝ}

def Z (μ : Measure W) (S : Set W) (K : W → ℝ) : Pay :=
  fun n => laplaceIntegral μ S K n

def failure (K : W → ℝ) : W → ℝ := fun w => 1 - Real.exp (-K w)

private theorem weight_step (x t : ℝ) :
    Real.exp (-(t*x)) - Real.exp (-((t+1)*x)) =
      (1-Real.exp (-x)) * Real.exp (-(t*x)) := by
  rw [sub_mul, one_mul, ← Real.exp_add]
  ring_nf

private theorem weight_bound {t : ℝ} (ht : 0 ≤ t) (x : ℝ) :
    (t/2) * (Real.exp (-(t*x)) - Real.exp (-((t+1)*x))) ≤ Real.exp (-(t/2*x)) := by
  rw [weight_step, ← mul_assoc]
  have a : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have e : t/2*x ≤ Real.exp (t/2*x) := by linarith [Real.add_one_le_exp (t/2*x)]
  refine (mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ t/2)).trans e)
    (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  ring_nf

namespace Volume

variable (h : Volume μ S K l m)
include h

theorem evidence : Evidence (Z μ S K) where
  pos n := h.positive (Nat.cast_nonneg n)
  step n := decreasing h.region h.finite h.measurable h.nonneg (Nat.cast_nonneg n)
    (by exact_mod_cast n.le_succ)

theorem failure_cost : Cost μ S (failure K) := by
  refine ⟨by unfold failure; have := h.measurable; fun_prop, fun w hw => ?_,
    weightedPrior_finite h.region h.finite (c := 1) (fun w _ => sub_le_self _ (Real.exp_pos _).le)⟩
  exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (h.nonneg w hw)))

theorem missing_eq : missing (Z μ S K) = curve μ S (failure K) K 1 := by
  funext n
  have hp := (h.evidence.pos n).ne'
  have ha := kernel h.region h.finite h.measurable h.nonneg (Nat.cast_nonneg (α := ℝ) n)
  have hb := kernel h.region h.finite h.measurable h.nonneg
    (by positivity : (0:ℝ) ≤ n+1)
  unfold missing curve gibbsCost
  rw [Real.rpow_one, ← div_self hp, ← sub_div]
  simp only [Z, laplaceIntegral, Nat.cast_add, Nat.cast_one]
  rw [← integral_sub ha hb]
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun w => weight_step _ _)

theorem posterior_exploit : Exploit (missing (Z μ S K)) blind := by
  rw [h.missing_eq]
  exact h.exploits h.failure_cost zero_lt_one

theorem discount_bound :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, missing (Z μ S K) n ≤ C / n := by
  obtain ⟨A, ha, hb⟩ := h.dilation (D := 2) (by norm_num)
  have ht : Tendsto (fun n : ℕ => (n:ℝ)/2) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num : (0:ℝ) < 2)
  refine ⟨2*A, by positivity, ?_⟩
  filter_upwards [ht.eventually hb, eventually_gt_atTop 0] with n hn hn'
  have hi := kernel h.region h.finite h.measurable h.nonneg (Nat.cast_nonneg (α := ℝ) n)
  have hj := kernel h.region h.finite h.measurable h.nonneg
    (by positivity : (0:ℝ) ≤ n+1)
  have hk := kernel h.region h.finite h.measurable h.nonneg
    (by positivity : (0:ℝ) ≤ n/2)
  have hw := setIntegral_mono_on ((hi.sub hj).const_mul ((n:ℝ)/2)) hk h.region
    (fun w _ => weight_bound (Nat.cast_nonneg n) (K w))
  simp only [Pi.sub_apply, integral_const_mul, integral_sub hi hj] at hw
  have hm : (n:ℝ)/2 * (Z μ S K n - Z μ S K (n+1)) ≤ A * Z μ S K n := by
    simp only [Z, Nat.cast_add, Nat.cast_one]
    rw [show (2:ℝ)*((n:ℝ)/2) = n by ring] at hn
    exact hw.trans hn
  have hp := h.evidence.pos n
  rw [missing, le_div_iff₀ (by positivity : (0:ℝ) < n)]
  field_simp
  linarith

theorem square_sum : Summable (fun n => (missing (Z μ S K) n)^2) := by
  obtain ⟨C, _, hC⟩ := h.discount_bound
  apply Summable.of_norm_bounded_eventually
    ((Real.summable_nat_pow_inv.mpr (by decide : 1 < 2)).mul_left (C^2))
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hC] with n hn
  rw [Real.norm_of_nonneg (sq_nonneg _), ← div_eq_mul_inv, ← div_pow]
  exact pow_le_pow_left₀ (h.evidence.nonneg _) hn 2

theorem tracking :
    ∃ a : ℝ, 0 ≤ a ∧ Tendsto (fun n => Real.log (Z μ S K 0 / Z μ S K n) -
      profit (missing (Z μ S K)) (fun _ => 1) n) atTop (𝓝 a) :=
  h.evidence.log_gap h.square_sum

/-- The learning coefficient and multiplicity in a trader's actual
cumulative profit. This trader buys one share each day. -/
theorem one_share :
    (fun n => profit (missing (Z μ S K)) (fun _ => 1) n -
      (l * Real.log n - (m-1) * Real.log (Real.log n))) =O[atTop] (fun _ => (1:ℝ)) := by
  obtain ⟨a, _, ha⟩ := h.tracking
  have hz := h.law.log_laplace_sub_isBigO_nat h.measurable.aemeasurable
    ((ae_restrict_mem h.region).mono h.nonneg) h.finite
  have hc := isBigO_const_const (Real.log (Z μ S K 0)) (one_ne_zero' ℝ) (atTop : Filter ℕ)
  refine ((hc.sub (ha.isBigO_one ℝ)).sub hz).congr (fun n => ?_) (fun _ => rfl)
  rw [Real.log_div (h.evidence.pos 0).ne' (h.evidence.pos n).ne']
  unfold Z laplaceIntegral
  ring

end Volume

end Rati.SLT.Disclosure
