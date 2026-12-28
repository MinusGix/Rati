/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProjectionTails

/-!
# Recovering a target from a few weighted sign sums

The target can be any scalar function of a parameter, including a
coordinate in the presence of nuisance parameters. If one of the
expected sums separates each pair of targets, extend the target
from expected sums to observed ones by the McShane formula. This
works even for an infinite model and nonidentifiable parameters.
-/

noncomputable section
namespace Rati.SLT.BinaryRegression.Contrast

open Rati.Learning DiscountProbe Finset Set

variable {W ι J : Type*} [Fintype ι] [Fintype J]

def observe (d : J → ι → ℝ) (a : ι → Bool) (j : J) := projection 0 (d j) a

def residual (d : J → ι → ℝ) (v : ι → ℝ) (b : J → ℝ) :=
  Real.sqrt (∑ j, (b j - drift v (d j)) ^ 2)

def Separates (S : Set W) (v : W → ι → ℝ) (g : W → ℝ) (d : J → ι → ℝ) (s : ℝ) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ∃ j, s * |g x - g y| ≤ |drift (v x) (d j) - drift (v y) (d j)|

/-- Only the summaries b enter this real-valued rule. -/
def read (S : Set W) (v : W → ι → ℝ) (g : W → ℝ) (d : J → ι → ℝ) (s : ℝ) (b : J → ℝ) :=
  sInf ((fun x => g x + residual d (v x) b / s) '' S)

variable {S : Set W} {v : W → ι → ℝ} {g : W → ℝ} {d : J → ι → ℝ} {s : ℝ} {x : W}

theorem residual_ge (d : J → ι → ℝ) (u : ι → ℝ) (b : J → ℝ) (j : J) :
    |b j - drift u (d j)| ≤ residual d u b :=
  Real.abs_le_sqrt (single_le_sum (f := fun i => (b i - drift u (d i)) ^ 2)
    (fun _ _ => sq_nonneg _) (mem_univ j))

theorem Separates.error (h : Separates S v g d s) (hs : 0 < s) (hx : x ∈ S) (b : J → ℝ) :
    |read S v g d s b - g x| ≤ residual d (v x) b / s := by
  let T := (fun y => g y + residual d (v y) b / s) '' S
  have hn : g x + residual d (v x) b / s ∈ T := ⟨x, hx, rfl⟩
  have hl : g x - residual d (v x) b / s ∈ lowerBounds T := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨j, hj⟩ := h x hx y hy
    have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (g x - g y)) hs.le
    have h₂ := abs_sub_le (drift (v x) (d j)) (b j) (drift (v y) (d j))
    rw [abs_sub_comm (drift (v x) (d j)) (b j)] at h₂
    have he := (h₁.trans hj).trans (h₂.trans (add_le_add
      (residual_ge d (v x) b j) (residual_ge d (v y) b j)))
    have ht := (le_div_iff₀' hs).mpr he
    rw [add_div] at ht
    linarith only [ht]
  change |sInf T - _| ≤ _
  exact abs_le.mpr ⟨by linarith only [le_csInf ⟨_, hn⟩ hl],
    by linarith only [csInf_le (show BddBelow T from ⟨_, hl⟩) hn]⟩

theorem residual_sq (d : J → ι → ℝ) (u : ι → ℝ) (a : ι → Bool) :
    residual d u (observe d a) ^ 2 = ∑ j, projection u (d j) a ^ 2 := by
  unfold residual observe
  simp_rw [projection_shift u, add_sub_cancel_right]
  exact Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

theorem Separates.record_error (h : Separates S v g d s) (hs : 0 < s)
    (hx : x ∈ S) (a : ι → Bool) :
    (read S v g d s (observe d a) - g x) ^ 2 ≤
      (∑ j, projection (v x) (d j) a ^ 2) / s ^ 2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.error hs hx (observe d a)) 2
  rwa [sq_abs, div_pow, residual_sq] at he

/-- The bound only uses marginal second moments. The contrasts may
overlap and can be strongly correlated. -/
theorem Separates.risk [DecidableEq ι] (h : Separates S v g d s) (hs : 0 < s)
    (hx : x ∈ S) :
    (law (v x)).expect (fun a => (read S v g d s (observe d a) - g x) ^ 2) ≤
      (∑ j, strength (d j)) / s ^ 2 := by
  refine ((law (v x)).expect_mono (h.record_error hs hx)).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ProbDist.expect_sum _ (fun j a => projection (v x) (d j) a ^ 2)]
  exact mul_le_mul_of_nonneg_right (sum_le_sum fun _ _ => projection_moment_le _ _) (by positivity)

theorem residual_approx_sq (u : ι → ℝ) (a : ι → Bool) {b : J → ℝ}
    (hb : ∀ j, |b j - observe d a j| ≤ 1) :
    residual d u b ^ 2 ≤ 2 * ((∑ j, projection u (d j) a ^ 2) + Fintype.card J) := by
  rw [residual, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  rw [show (Fintype.card J : ℝ) = ∑ _ : J, (1 : ℝ) by simp, ← sum_add_distrib, mul_sum]
  refine sum_le_sum fun j _ => ?_
  have ht : (b j - observe d a j) ^ 2 ≤ 1 :=
    by simpa using pow_le_pow_left₀ (abs_nonneg _) (hb j) 2
  have hg : b j - drift u (d j) = b j - observe d a j + projection u (d j) a := by
    rw [observe, projection_shift u]
    ring
  rw [hg]
  linarith only [ht, sq_nonneg (b j - observe d a j - projection u (d j) a)]

/-- Unit errors in each observed count are harmless when the total
strength dominates the number of counts. No independence or unbiasedness
of the roundoff is needed. -/
theorem Separates.approx_error (h : Separates S v g d s) (hs : 0 < s)
    (hx : x ∈ S) (a : ι → Bool) {b : J → ℝ}
    (hb : ∀ j, |b j - observe d a j| ≤ 1) :
    (read S v g d s b - g x) ^ 2 ≤
      (2 * ((∑ j, projection (v x) (d j) a ^ 2) + Fintype.card J)) / s ^ 2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) (h.error hs hx b) 2
  rw [sq_abs, div_pow] at he
  exact he.trans (div_le_div_of_nonneg_right (residual_approx_sq _ a hb) (sq_nonneg _))

theorem Separates.approx_risk [DecidableEq ι] (h : Separates S v g d s) (hs : 0 < s)
    (hx : x ∈ S) {B : (ι → Bool) → J → ℝ} (hb : ∀ a j, |B a j - observe d a j| ≤ 1) :
    (law (v x)).expect (fun a => (read S v g d s (B a) - g x) ^ 2) ≤
      2 * ((∑ j, strength (d j)) + Fintype.card J) / s ^ 2 := by
  refine ((law (v x)).expect_mono (fun a => h.approx_error hs hx a (hb a))).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [ProbDist.expect_mul_const, ProbDist.expect_const_mul, ProbDist.expect_add,
    ProbDist.expect_const, ProbDist.expect_sum _ (fun j a => projection (v x) (d j) a ^ 2)]
  gcongr 2 * (?_ + _) * _
  exact sum_le_sum fun j _ => projection_moment_le (v x) (d j)

end Rati.SLT.BinaryRegression.Contrast
