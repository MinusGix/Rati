/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchVote

/-!
# The leading term of a majority vote in a weak batch

Under fair signs the likelihood ratio has projection 1 + z Z onto
constants and the sum Z of the signs, where z is the mean sign.
The kernel identity gives an explicit L² bound on the remainder.
This controls the expectation of any signed bit, including majority.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

variable {s : ℕ}

def ratio (p : ProbDist (Row s) ℝ) (w : Row s) := p w / fair s w

theorem ratio_mean (p : ProbDist (Row s) ℝ) (f : Row s → ℝ) :
    (fair s).expect (fun w => ratio p w * f w) = p.expect f := by
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [ratio]
  rw [← mul_assoc, mul_div_cancel₀ _ (fair_pos s w).ne']

theorem ratio_sq (p : ProbDist (Row s) ℝ) : (fair s).expect (fun w => ratio p w ^ 2) =
    cross p p := by
  refine Finset.sum_congr rfl fun w _ => ?_
  dsimp only [ratio]
  rw [sq, ← mul_assoc, mul_div_cancel₀ _ (fair_pos s w).ne', ← mul_div_assoc]

def linearVote (s : ℕ) (z : ℝ) (w : Row s) := 1 + z * tally w

theorem linearVote_sq (s : ℕ) (z : ℝ) :
    (fair s).expect (fun w => linearVote s z w ^ 2) = 1 + s * z ^ 2 := by
  have e : (fair s).expect tally = 0 := by simp [fair, tally_mean]
  have a (w : Row s) : linearVote s z w ^ 2 =
      1 + 2 * z * tally w + z ^ 2 * tally w ^ 2 := by unfold linearVote; ring
  simp only [a, ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul,
    e, (fair_moments s).1]
  ring

theorem projected (s : ℕ) (d : ℝ) (x : Signal) :
    let p := (records s d).law x
    let z := tanh (d * x.val)
    (fair s).expect (fun w => (ratio p w - linearVote s z w)^2) =
      (1 + z^2)^s - 1 - s * z^2 := by
  intro p z
  have e : p.expect (linearVote s z) = 1 + s * z^2 := by
    unfold linearVote
    rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul]
    change 1 + z * ((choice (d * x.val)).iid s).expect tally = _
    rw [tally_mean]
    unfold z
    ring
  have a (w : Row s) : (ratio p w - linearVote s z w)^2 =
      ratio p w ^ 2 - 2 * (ratio p w * linearVote s z w) + linearVote s z w ^ 2 := by ring
  simp only [a, ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_const_mul,
    ratio_mean, ratio_sq, e, linearVote_sq]
  unfold p z
  rw [conditional_cross, ← sq, add_comm _ 1]
  ring

theorem projected_bound {d : ℝ} (x : Signal) (h : info s d ≤ 1) :
    (fair s).expect (fun w => (ratio ((records s d).law x) w -
      linearVote s (tanh (d * x.val)) w)^2) ≤ (info s d)^2 := by
  have a : |tanh (d * x.val)| ≤ |d| := (tanh_abs_le _).trans
    (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (signal_bound x))
  let z := tanh (d * x.val)
  have t : s * z ^ 2 ≤ info s d := mul_le_mul_of_nonneg_left (sq_le_sq.mpr a) (by positivity)
  have u : 0 ≤ (s : ℝ) * z ^ 2 := by positivity
  have b := (abs_le.mp (abs_exp_sub_one_sub_id_le
    (show |(s : ℝ) * z^2| ≤ 1 by rw [abs_of_nonneg u]; exact t.trans h))).2
  have p : (1 + z ^ 2) ^ s ≤ exp ((s : ℝ) * z ^ 2) := by
    rw [exp_nat_mul, add_comm 1]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _
  rw [projected]
  exact (sub_le_sub (sub_le_sub p le_rfl) le_rfl).trans (b.trans (pow_le_pow_left₀ u t 2))

/-- No signed bit can have a larger first-order coefficient than
majority. The remainder estimate is uniform over the choice of bit. -/
theorem bit_linear {d : ℝ} (x : Signal) (h : info s d ≤ 1) (b : Row s → Bool) :
    let f := fun w => sign (b w)
    |((records s d).law x).expect f -
      ((fair s).expect f + tanh (d * x.val) * (fair s).expect (fun w => tally w * f w))|
        ≤ info s d := by
  intro f
  let p := (records s d).law x
  let z := tanh (d * x.val)
  let v (w : Row s) := ratio p w - linearVote s z w
  have e : (fair s).expect (fun w => v w * f w) =
      p.expect f - ((fair s).expect f + z * (fair s).expect (fun w => tally w * f w)) := by
    have e' (w : Row s) : v w * f w = ratio p w * f w - (f w + z * (tally w * f w)) := by
      unfold v linearVote
      ring
    simp only [e', ProbDist.expect_sub, ProbDist.expect_add, ProbDist.expect_const_mul,
      ratio_mean]
  have g : ((fair s).expect (fun w => v w * f w)) ^ 2 ≤
      (fair s).expect (fun w => v w ^ 2) * ∑ w, fair s w := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · exact fun _ _ => mul_nonneg ((fair s).nonneg _) (sq_nonneg _)
    · exact fun _ _ => (fair s).nonneg _
    intro w _
    dsimp only [f]
    rw [mul_pow, mul_pow, sign_sq]
    exact le_of_eq (by ring)
  rw [(fair s).sum_eq_one, mul_one, e] at g
  exact (sq_le_sq.mp (g.trans (projected_bound x h))).trans_eq
    (abs_of_nonneg (by unfold info; positivity))

theorem vote_leads (b : Row s → Bool) :
    |(fair s).expect (fun w => tally w * sign (b w))| ≤ slope s := by
  unfold slope ProbDist.expect
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun w _ => ?_
  rw [abs_mul, abs_of_nonneg ((fair s).nonneg w), abs_mul]
  cases b w <;> simp [DiscountProbe.sign]

theorem vote_linear {d : ℝ} (hs : 0 < s) (x : Signal) (h : info s d ≤ 1) :
    |((records s d).law x).expect (fun w => sign (vote hs w)) -
      tanh (d * x.val) * slope s| ≤ info s d := by
  simpa only [vote_center, vote_tally, zero_add, slope] using bit_linear x h (vote hs)

end Rati.SLT.DiscountProbe.FreshPanel
