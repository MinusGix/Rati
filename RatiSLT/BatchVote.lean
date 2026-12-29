/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchKernel

/-!
# Majority with a deterministic tie rule

For s fair signs their sum Z has second moment s and fourth
moment 3s²−2s. The majority sign is unbiased, even at even s,
when the first sign breaks ties. Its linear response is E|Z|,
which lies between √(s/3) and √s.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {s : ℕ}

def tally (w : Row s) := ∑ j, sign (w j)

/-- Break ties by the first action. -/
def vote (hs : 0 < s) (w : Row s) : Bool :=
  if tally w = 0 then w ⟨0, hs⟩ else decide (0 < tally w)

def slope (s : ℕ) := (fair s).expect fun w => |tally w|

theorem tally_cons (b : Bool) (w : Row s) :
    tally (Fin.cons b w : Row (s + 1)) = sign b + tally w := by
  simp [tally, Fin.sum_univ_succ]

theorem tally_mean (m : ℕ) (z : ℝ) :
    ((choice z).iid m).expect tally = m * tanh z := by
  change (ProbDist.pi (fun _ : Fin m => choice z)).expect (fun w => ∑ i, sign (w i)) = _
  rw [ProbDist.expect_sum _ (fun (i : Fin m) (w : Row m) => sign (w i))]
  simp only [ProbDist.expect_pi_eval (fun _ : Fin m => choice z) _ sign,
    expect_sign, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem fair_succ (f : Row (s + 1) → ℝ) :
    (fair (s + 1)).expect f = (fair s).expect (fun w =>
      (f (Fin.cons true w) + f (Fin.cons false w)) / 2) := by
  rw [ProbDist.expect, ← (Fin.consEquiv (fun _ => Bool)).sum_comp, Fintype.sum_prod_type,
    Fintype.sum_bool, ProbDist.expect, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Fin.consEquiv_apply, fair, ProbDist.iid_apply, Fin.prod_univ_succ,
    choice_zero, ProbDist.uniform_apply, Fintype.card_bool,
    Nat.cast_ofNat]
  ring

theorem fair_moments (s : ℕ) :
    (fair s).expect (fun w => tally w ^ 2) = s ∧
    (fair s).expect (fun w => tally w ^ 4) = 3 * (s : ℝ) ^ 2 - 2 * s := by
  induction s with
  | zero => simp [tally, ProbDist.expect_const]
  | succ s ih =>
    rw [fair_succ, fair_succ]
    have a (w : Row s) : (tally (Fin.cons true w : Row (s + 1)) ^ 2 +
        tally (Fin.cons false w : Row (s + 1)) ^ 2) / 2 = tally w ^ 2 + 1 := by
      rw [tally_cons, tally_cons]
      norm_num [DiscountProbe.sign]
      ring
    have b (w : Row s) : (tally (Fin.cons true w : Row (s + 1)) ^ 4 +
        tally (Fin.cons false w : Row (s + 1)) ^ 4) / 2 =
        tally w ^ 4 + 6 * tally w ^ 2 + 1 := by
      rw [tally_cons, tally_cons]
      norm_num [DiscountProbe.sign]
      ring
    simp only [a, b, ProbDist.expect_add, ProbDist.expect_const,
      ProbDist.expect_const_mul, ih, Nat.cast_succ]
    exact ⟨trivial, by ring⟩

theorem slope_nonneg (s : ℕ) : 0 ≤ slope s :=
  Finset.sum_nonneg fun _ _ => mul_nonneg ((fair s).nonneg _) (abs_nonneg _)

theorem slope_upper (s : ℕ) : slope s ^ 2 ≤ s := by
  unfold slope
  rw [← (fair_moments s).1, ← mul_one ((fair s).expect (fun w => tally w ^ 2)),
    ← (fair s).sum_eq_one]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun a _ => mul_nonneg ((fair s).nonneg _) (sq_nonneg _)
  · exact fun a _ => (fair s).nonneg _
  intro a _
  dsimp only
  rw [mul_pow, sq_abs]
  exact le_of_eq (by ring)

theorem slope_lower (s : ℕ) : (s : ℝ) ≤ 3 * slope s ^ 2 := by
  let t := (fair s).expect fun w => |tally w| ^ 3
  have c (k : ℕ) :
      ((fair s).expect (fun w => |tally w| ^ (k + 1))) ^ 2 ≤
        (fair s).expect (fun w => |tally w| ^ k) *
          (fair s).expect (fun w => |tally w| ^ (k + 2)) := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun a _ => mul_nonneg ((fair s).nonneg _) (by dsimp only; positivity)
    · exact fun a _ => mul_nonneg ((fair s).nonneg _) (by dsimp only; positivity)
    intro a _
    dsimp only
    rw [pow_succ, pow_succ, pow_succ]
    exact le_of_eq (by ring)
  have h := c 1
  have u := c 2
  simp only [show 1 + 1 = 2 by rfl, show 1 + 2 = 3 by rfl,
    show 2 + 2 = 4 by rfl, pow_one, sq_abs, (fair_moments s).1, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 from
      fun x => by rw [← abs_pow, abs_of_nonneg (by positivity : 0 ≤ x ^ 4)],
    (fair_moments s).2] at h u
  change (s : ℝ)^2 ≤ slope s * t at h
  change t ^ 2 ≤ (s : ℝ) * (3 * (s : ℝ)^2 - 2 * s) at u
  by_cases a : s = 0
  · rw [a, Nat.cast_zero]; positivity
  have b := pow_le_pow_left₀ (sq_nonneg _) h 2
  rw [mul_pow] at b
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (s : ℝ)^3)
  nlinarith only [b, mul_le_mul_of_nonneg_left u (sq_nonneg (slope s)),
    mul_nonneg (sq_nonneg (s : ℝ)) (sq_nonneg (slope s))]

def reverseSigns (s : ℕ) : Row s ≃ Row s where
  toFun w i := !(w i)
  invFun w i := !(w i)
  left_inv _ := funext fun _ => Bool.not_not _
  right_inv _ := funext fun _ => Bool.not_not _

theorem tally_reverse (w : Row s) : tally (reverseSigns s w) = -tally w := by
  rw [tally, tally, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  change sign (!(w j)) = _
  cases w j <;> norm_num [DiscountProbe.sign]

theorem vote_reverse (hs : 0 < s) (w : Row s) :
    sign (vote hs (reverseSigns s w)) = -sign (vote hs w) := by
  rw [vote, vote, tally_reverse]
  by_cases h : tally w = 0
  · rw [ite_eq_left h, ite_eq_left (by simp [h])]
    change sign (!(w ⟨0, hs⟩)) = _
    cases w ⟨0, hs⟩ <;> norm_num [DiscountProbe.sign]
  rcases lt_or_gt_of_ne h with h | h
  · simp [h.ne, h.not_gt, h, DiscountProbe.sign]
  simp [h.ne', h.not_gt, h, DiscountProbe.sign]

theorem vote_center (hs : 0 < s) : (fair s).expect (fun w => sign (vote hs w)) = 0 := by
  have e := (reverseSigns s).sum_comp (fun w => fair s w * sign (vote hs w))
  have u (w : Row s) : fair s (reverseSigns s w) = fair s w := by
    simp [fair, ProbDist.iid_apply, choice_zero, ProbDist.uniform_apply]
  simp only [u, vote_reverse, mul_neg, Finset.sum_neg_distrib] at e
  unfold ProbDist.expect
  linarith only [e]

theorem vote_tally (hs : 0 < s) (w : Row s) : tally w * sign (vote hs w) = |tally w| := by
  rcases lt_trichotomy (tally w) 0 with h | h | h
  · simp [vote, h.ne, h.not_gt, DiscountProbe.sign, abs_of_neg h]
  · simp [h]
  simp [vote, h.ne', h, DiscountProbe.sign, abs_of_pos h]

end Rati.SLT.DiscountProbe.FreshPanel
