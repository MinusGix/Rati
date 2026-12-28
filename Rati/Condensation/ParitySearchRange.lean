/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityReturn
import Rati.Condensation.ParityPeakCertificate

/-!
# A small square for the equal-cost marks at every noise level

Use the first and second marks that spend the optimum on both
singletons. They lie in the same small square even when the agreement
gate realizes the minimum. The capped joint cost equals the optimum
at this pair.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

/-- Both search coordinates use this interval. -/
abbrev domain := Icc (0 : ℝ) (1/6)

theorem unit {x : ℝ} (h : x ∈ domain) : x ∈ Icc (0 : ℝ) 1 :=
  ⟨h.1,h.2.trans (by norm_num)⟩

variable (n : Noise)

/-- Earlier and later eligibility probabilities at the optimal budget. -/
def first := firstMark n (optimum n)
def other := secondMark n (optimum n)

def gate := binEntropy n.p / 2

/-- Cap just the joint cost at the price of the gate. -/
def capped (x y : ℝ) := min (gate n) (joint n.p x y)

theorem budget : optimum n ∈ budgets n := by
  rw [optimum_eq_pinScore]
  exact pinScore_budget n

private theorem low_test : binEntropy 0.11 ≤ 5/6 * binEntropy ((1-0.11)/6) := by
  have a := binary_spec (show (0.11 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have b := binary_spec (show ((1-0.11)/6 : ℚ) ∈ Ioo 0 1 by decide +kernel)
  have h := a.lt (b.scale (by norm_num : (0:ℚ) ≤ 5/6)) (by decide +kernel)
  norm_num at h ⊢
  exact h.le

private theorem high_test : (0.219 : ℝ) ≤ left 0.11 (1/6) (1/6) := by
  have h := (Trial.estimates 0.11 (1/6) (1/6) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)).1.1
  have k := ((Rat.cast_le (K := ℝ)).mpr
    (show 0.219 ≤ (Trial.firstB 0.11 (1/6) (1/6)).lo by decide +kernel)).trans h
  norm_num at k ⊢
  exact k

/-- At the top corner the smaller singleton already pays enough.
Split at eleven percent only in the proof of this initial enclosure. -/
theorem corner : optimum n ≤ left n.p (1/6) (1/6) := by
  rcases le_total n.p 0.11 with h|h
  · have f := binEntropy_strictMonoOn.monotoneOn
      ⟨n.pos.le,by linarith only [n.small]⟩ (by norm_num) h
    have g : binEntropy ((1-0.11)/6) ≤ binEntropy ((1-n.p)*(1/6)) :=
      binEntropy_strictMonoOn.monotoneOn (by norm_num)
        ⟨by linarith only [h], by linarith only [n.pos]⟩ (by linarith only [h])
    have k := binEntropy_nonneg (show 0 ≤ n.p * (1/6) by have := n.pos; positivity)
      (by linarith only [n.small])
    have v : optimum n ≤ binEntropy n.p / 2 := (budget n).2
    rw [left]
    linarith only [v,low_test,f,g,k]
  let m : Noise := ⟨0.11,by norm_num,by norm_num⟩
  have k := left_noise (n := m) (m := n) h (by norm_num : (1/6:ℝ) ∈ Icc 0 1)
    (by norm_num : (1/6:ℝ) ∈ Icc 0 1)
  exact (peak n).1.trans (Trial.peak_short.1.2.trans ((show (0.2189670498:ℝ) ≤ 0.219
    by norm_num).trans (high_test.trans k)))

theorem first_mem : first n ∈ domain := by
  have h := budget n
  refine ⟨(first_spec n h).1.1,(fill_le_iff n h zero_lt_one (by norm_num)).mpr ?_⟩
  exact (corner n).trans (left_anti n (by norm_num) (by norm_num))

theorem other_mem : other n ∈ domain := by
  have h := budget n
  refine ⟨(second_spec n h).1.1,
    (fill_le_iff n h (first_spec n h).1.2 (by norm_num)).mpr ?_⟩
  exact (corner n).trans (left_anti n (first_mem n).2 (by norm_num))

variable {x y : ℝ}

theorem joint_le_info (hx : x ∈ domain) (hy : y ∈ domain) :
    joint n.p x y ≤ log 2 - binEntropy n.p := by
  have a := joint_anti n hx.1 (unit hx).2 hy.1 (unit hy).2
  simpa [joint,side,left,entropy,second] using a

theorem capped_eq (hx : x ∈ domain) (hy : y ∈ domain) :
    capped n x y = min n.target (joint n.p x y) := by
  rw [capped,gate,Noise.target,min_assoc,min_eq_right (joint_le_info n hx hy)]

/-- The three scalar comparisons agree at every optimum. -/
theorem equal :
    side n.p (first n) = optimum n ∧ left n.p (first n) (other n) = optimum n ∧
    capped n (first n) (other n) = optimum n := by
  rw [capped_eq n (first_mem n) (other_mem n)]
  exact ⟨(first_spec n (budget n)).2,(second_spec n (budget n)).2,
    ((Budget.optimum_iff n).mp rfl).2⟩

end Rati.Condensation.NoisyParity.Masks.Priority.Search
