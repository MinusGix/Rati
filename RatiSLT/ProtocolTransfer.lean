/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Protocol

/-!
# Comparing experiments on records of bounded strength

Even with feedback, bounded strength cannot occur with appreciable
probability at one fixed signal and negligible probability at another.
The comparison uses the likelihood at the reflected signal 2u - v.
It also shows that distinguishing any pair of signals requires growing
strength.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Protocol
open Rati.Learning Finset Filter
open scoped Topology

variable {n : ℕ} {A : Type*} [Fintype A] (P : Protocol n A)

/-- Probability of accumulating at most K units of squared mismatch. -/
def weakMass (u K : ℝ) := ∑ x, if P.strength x ≤ K then P.law u x else 0

theorem weakMass_nonneg (u K : ℝ) : 0 ≤ P.weakMass u K :=
  Finset.sum_nonneg fun x _ => by split <;> [exact (P.law u).nonneg x; exact le_rfl]

theorem weakMass_le_one (u K : ℝ) : P.weakMass u K ≤ 1 := by
  refine le_trans ?_ (P.law u).sum_eq_one.le
  exact Finset.sum_le_sum fun x _ => by split <;> [exact le_rfl; exact (P.law u).nonneg x]

/-- The two score terms cancel on reflecting the comparison signal
about the reference signal. No bound on either signal is required. -/
theorem reflected_likelihood (u v : ℝ) (x : A) {K : ℝ} (hx : P.strength x ≤ K) :
    P.law u x ^ 2 ≤ Real.exp (K * (v - u) ^ 2) * P.law (2 * u - v) x * P.law v x := by
  have h₁ := divergence_upper (P.design x) u v
  have h₂ := divergence_upper (P.design x) u (2 * u - v)
  rw [show (2 * u - v - u) ^ 2 = (v - u) ^ 2 by ring] at h₂
  have hc := mul_le_mul_of_nonneg_right hx (sq_nonneg (v - u))
  unfold strength at hc
  have hd : 0 ≤ K * (v - u) ^ 2 +
      (P.score u x * (2 * u - v - u) - divergence (P.design x) u (2 * u - v)) +
      (P.score u x * (v - u) - divergence (P.design x) u v) := by linarith
  rw [P.reweight u (2 * u - v), P.reweight u v]
  have he := Real.one_le_exp_iff.mpr hd
  rw [Real.exp_add, Real.exp_add] at he
  exact (le_mul_of_one_le_right (sq_nonneg (P.law u x)) he).trans_eq (by ring)

/-- Changing the true signal costs only a constant on a fixed
bounded-strength event, uniformly in the horizon and the plan. -/
theorem weakMass_transfer (u v K : ℝ) :
    P.weakMass u K ^ 2 ≤ Real.exp (K * (v - u) ^ 2) * P.weakMass v K := by
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset A)
    (r := fun x => if P.strength x ≤ K then P.law u x else 0)
    (f := fun x => Real.exp (K * (v - u) ^ 2) * P.law (2 * u - v) x)
    (g := fun x => if P.strength x ≤ K then P.law v x else 0)
    (fun x _ => mul_nonneg (Real.exp_pos _).le ((P.law _).nonneg x))
    (fun x _ => by split <;> [exact (P.law v).nonneg x; exact le_rfl])
    (fun x _ => by
      by_cases hx : P.strength x ≤ K
      · simp only [ite_eq_left hx]
        exact P.reflected_likelihood u v x hx
      · simp [hx])
  rw [← Finset.mul_sum, (P.law _).sum_eq_one, mul_one] at he
  exact he

/-- Non-negligible probability of a bounded experiment forces overlap
of the two complete transcript laws. -/
theorem weakMass_overlap (u v K : ℝ) :
    P.weakMass u K ^ 2 ≤
      (1 + Real.exp (K * (v - u) ^ 2)) * (1 - tvDist (P.law u) (P.law v)) := by
  let C := Real.exp (K * (v - u) ^ 2)
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset A)
    (r := fun x => if P.strength x ≤ K then P.law u x else 0)
    (f := fun x => P.law u x + C * P.law (2 * u - v) x)
    (g := fun x => min (P.law u x) (P.law v x))
    (fun x _ => add_nonneg ((P.law _).nonneg x)
      (mul_nonneg (Real.exp_pos _).le ((P.law _).nonneg x)))
    (fun x _ => le_min ((P.law _).nonneg x) ((P.law _).nonneg x))
    (fun x _ => by
      have hu := (P.law u).nonneg x
      have hv := (P.law v).nonneg x
      have hw : 0 ≤ C * P.law (2 * u - v) x := mul_nonneg (Real.exp_pos _).le ((P.law _).nonneg x)
      by_cases hx : P.strength x ≤ K
      · rw [ite_eq_left hx]
        rcases le_total (P.law u x) (P.law v x) with h | h
        · rw [min_eq_left h, sq]
          exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hw) hu
        · rw [min_eq_right h]
          exact (P.reflected_likelihood u v x hx).trans
            (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hu) hv)
      · rw [ite_eq_right hx, zero_pow (by decide : (2:ℕ) ≠ 0)]
        exact mul_nonneg (add_nonneg hu hw) (le_min hu hv))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, (P.law _).sum_eq_one, (P.law _).sum_eq_one,
    mul_one, sum_min_eq_one_sub_tvDist] at he
  exact he

variable {E : ℕ → Type*} [∀ n, Fintype (E n)] {Q : ∀ n, Protocol n (E n)}

/-- Divergence in probability under the actual sequence of experiment
laws. The sample spaces and the policy may change with n. -/
def Grows (Q : ∀ n, Protocol n (E n)) (u : ℝ) : Prop :=
  ∀ K : ℝ, 0 ≤ K → Tendsto (fun n => (Q n).weakMass u K) atTop (𝓝 0)

private theorem of_square_le {u K : ℝ} {g : ℕ → ℝ} (hg : Tendsto g atTop (𝓝 0))
    (hle : ∀ n, (Q n).weakMass u K ^ 2 ≤ g n) :
    Tendsto (fun n => (Q n).weakMass u K) atTop (𝓝 0) := by
  have hs : Tendsto (fun n => (Q n).weakMass u K ^ 2) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg (fun _ => sq_nonneg _) hle
  simpa only [Real.sqrt_zero, Real.sqrt_sq ((Q _).weakMass_nonneg _ _)] using hs.sqrt

/-- Growth at a single signal implies growth at every fixed signal. -/
theorem Grows.at_signal {v : ℝ} (h : Grows Q v) (u : ℝ) : Grows Q u := by
  intro K hK
  refine of_square_le ?_ (fun n => (Q n).weakMass_transfer u v K)
  simpa only [mul_zero] using (h K hK).const_mul (Real.exp (K * (v - u) ^ 2))

theorem grows_of_tv {u v : ℝ}
    (h : Tendsto (fun n => tvDist ((Q n).law u) ((Q n).law v)) atTop (𝓝 1)) :
    Grows Q u := by
  intro K hK
  refine of_square_le ?_ (fun n => (Q n).weakMass_overlap u v K)
  simpa only [sub_self, mul_zero] using
    (h.const_sub 1).const_mul (1 + Real.exp (K * (v - u) ^ 2))

theorem grows_fixed_iff (D : Design) (u : ℝ) :
    Protocol.Grows (fun n => Protocol.feedback (FeedbackPlan.fixed (D n))) u ↔
      Tendsto (fun n => DiscountProbe.strength (D n)) atTop atTop := by
  have he (n : ℕ) (K : ℝ) :
      (Protocol.feedback (FeedbackPlan.fixed (D n))).weakMass u K =
      if DiscountProbe.strength (D n) ≤ K then 1 else 0 := by
    let P := Protocol.feedback (FeedbackPlan.fixed (D n))
    change (∑ x, if DiscountProbe.strength (D n) ≤ K then P.law u x else 0) = _
    split <;> simp [*, (P.law u).sum_eq_one]
  simp only [Protocol.Grows, he]
  constructor
  · intro h
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [(h (max k 0) (le_max_right _ _)).eventually (gt_mem_nhds
      (by norm_num : (0 : ℝ) < 1))] with n hn
    split at hn
    · exact (lt_irrefl _ hn).elim
    · exact (le_max_left k 0).trans (by order)
  · intro h K _
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h.eventually (eventually_gt_atTop K)] with n hn
    exact (ite_eq_right hn.not_ge).symm

end Rati.SLT.DiscountProbe.Protocol
