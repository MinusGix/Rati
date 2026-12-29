/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CoinStationary

/-!
# Exact worst-case square error for a coin

The rule with half a square root of n extra successes and
failures has constant risk. At some interior bias, every other
rule incurs exactly this risk plus the expected square of its
difference from the rule. This proves uniqueness on full words.
-/

noncomputable section
namespace Rati.Learning.CoinRisk
open Set Real Filter Topology ProbDist CountSimulation

variable {n : ℕ} {a b : ℝ}

def loss (Q : ProbDist Bool ℝ) (f : Word n → ℝ) :=
  (Q.iid n).expect fun w => (f w-Q true)^2

theorem comparison (f : Word n → ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∃ Q : ProbDist Bool ℝ, Q true ∈ Ioo (0 : ℝ) 1 ∧
      loss Q f = loss Q (smooth a b (n:=n)) +
        (Q.iid n).expect (fun w => (f w-smooth a b w)^2) := by
  obtain ⟨Q,h,hg⟩ := orthogonal (fun w => f w-smooth a b w) ha hb
  refine ⟨Q,h,?_⟩
  have he (w : Word n) : (f w-Q true)^2 =
      (smooth a b w-Q true)^2 + (f w-smooth a b w)^2 +
        2*((smooth a b w-Q true)*(f w-smooth a b w)) := by ring
  unfold loss
  simp_rw [he]
  rw [expect_add,expect_add,expect_const_mul,hg,mul_zero,add_zero]

theorem strict (ha : 0 < a) (hb : 0 < b) {f : Word n → ℝ} (hne : f ≠ smooth a b) :
    ∃ Q : ProbDist Bool ℝ, Q true ∈ Ioo (0 : ℝ) 1 ∧
      loss Q (smooth a b (n:=n)) < loss Q f := by
  obtain ⟨Q,h,he⟩ := comparison f ha hb
  refine ⟨Q,h,?_⟩
  rw [he,lt_add_iff_pos_right,expect]
  obtain ⟨w,hw⟩ := Function.ne_iff.mp hne
  refine Finset.sum_pos' (fun i _ => mul_nonneg ((Q.iid n).nonneg _) (sq_nonneg _))
    ⟨w,Finset.mem_univ _,mul_pos ?_ (sq_pos_of_ne_zero (sub_ne_zero.mpr hw))⟩
  rw [iid_apply]
  refine Finset.prod_pos fun i _ => ?_
  cases w i
  · rw [complement]
    exact sub_pos.mpr h.2
  exact h.1

def rule (w : Word n) := smooth (√n/2) (√n/2) w

def price (n : ℕ) := 1 / (4 * (1+√n)^2)

theorem equalizer (Q : ProbDist Bool ℝ) (hn : 0 < n) :
    loss Q (rule (n:=n)) = price n := by
  let r := √(n:ℝ)
  let t := Q true
  let c := r/2 - r*t
  let s := (n:ℝ) + r
  have hr : r^2 = n := Real.sq_sqrt (Nat.cast_nonneg _)
  have hr₀ : 0 < r := by unfold r; positivity
  have hs : 0 < s := by unfold s; positivity
  have he (w : Word n) :
      s^2 * (rule w-Q true)^2 =
        (count w - n*Q true)^2 + (2*c) * (count w - n*Q true) + c^2 := by
    rw [← mul_pow,show rule w = (count w+r/2)/s by
      unfold rule smooth s r
      ring_nf]
    rw [mul_sub,mul_div_cancel₀ _ hs.ne']
    unfold c s t
    ring
  rw [loss]
  apply mul_left_cancel₀ (pow_ne_zero 2 hs.ne')
  rw [← expect_const_mul]
  simp_rw [he]
  rw [expect_add,expect_add,expect_const_mul,expect_const,count_variance,
    expect_sub,expect_const,count_mean,sub_self,mul_zero,add_zero]
  change (n:ℝ) * (t*(1-t)) + (r/2-r*t)^2 = ((n:ℝ)+r)^2 * (1/(4*(1+r)^2))
  rw [← hr]
  field_simp
  ring

theorem unique (hn : 0 < n) (f : Word n → ℝ) :
    (∀ Q, loss Q f ≤ price n) ↔ f = rule := by
  refine ⟨fun h => ?_,by rintro rfl; exact fun Q => (equalizer Q hn).le⟩
  by_contra he
  have hp : 0 < √(n:ℝ)/2 := by positivity
  obtain ⟨Q,_,hlt⟩ := strict hp hp (show f ≠ smooth _ _ from he)
  exact hlt.not_ge ((h Q).trans_eq (equalizer Q hn).symm)

theorem sharp (hn : 0 < n) :
    IsLeast {r : ℝ | ∃ f : Word n → ℝ, ∀ Q, loss Q f ≤ r} (price n) := by
  refine ⟨⟨rule,fun Q => (equalizer Q hn).le⟩,?_⟩
  rintro r ⟨f,h⟩
  by_contra! hl
  have he := (unique hn f).mp (fun Q => (h Q).trans hl.le)
  rw [he] at h
  exact hl.not_ge ((equalizer (dirac false) hn).symm.le.trans (h _))

end Rati.Learning.CoinRisk
