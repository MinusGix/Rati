/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityThreshold

/-!
# Interpolation certificates for the four-report bound

One nonzero vector of nonnegative prices must work throughout each
group of corners. The comparison is separately concave in the two axes
and the noise after replacing the score and the joint offset by affine
bounds. The original tangent at the crossing is one such choice.
A component is allowed to omit zero-probability reports.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Rati.Learning Priority

def tangent (p : ℝ) :=
  (binEntropy star.p + (p - star.p) * (log (1 - star.p) - log star.p)) / 2

theorem tangent_upper (n : Noise) : binEntropy n.p / 2 ≤ tangent n.p := by
  have a : 0 < star.p := by linarith [star.hp.1]
  have b : 0 < 1 - star.p := by linarith [star.hp.2]
  have c : 0 < 1 - n.p := by linarith [n.small]
  have h := sub_le_mul_log_div n.pos.le a.le (fun _ => a.ne')
  have k := sub_le_mul_log_div c.le b.le (fun _ => b.ne')
  rw [log_div n.pos.ne' a.ne'] at h
  rw [log_div c.ne' b.ne'] at k
  simp only [tangent, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog]
  linarith only [h,k]

structure Prices where
  a : ℝ
  b : ℝ
  c : ℝ
  d : ℝ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  pos : 0 < a + b + c + d

namespace Prices

variable {E S X Y K : Type} [Fintype E] [Fintype K]

/-- Subtract an upper bound u on the target. In the joint term, use
a lower bound v on the mutual information minus the target. -/
def adjusted (w : Prices) (u v : ℝ) (μ : Law E) (x : E → X) (y : E → Y) (s : E → S) (z : S) :=
  let A := μ.given s x
  let B := μ.given s y
  w.a * (A - u) + w.b * (B - u) + w.c * (v + A + B - μ.H s) +
    w.d * (1 - μ.mass s z - 0.356)

def margin (w : Prices) (p : ℝ) (μ : Law E) (x : E → X) (y : E → Y) (s : E → S) (z : S) :=
  w.adjusted (tangent p) (log 2 - 3 * tangent p) μ x y s z

private theorem affine (θ : ProbDist K ℝ) (p : K → ℝ) :
    θ.expect (fun k => tangent (p k)) = tangent (θ.expect p) := by
  simp only [tangent, div_eq_mul_inv, ProbDist.expect_mul_const, ProbDist.expect_add,
    ProbDist.expect_sub, ProbDist.expect_const]

/-- One interpolation step. Mixing row weights fixes the column marginal,
mixing column weights fixes the row marginal, and varying p fixes both.
The price vector is the same for all the corners in this step. -/
theorem expect_adjusted_le (w : Prices) {A : K → Type} [∀ k, Fintype (A k)]
    {θ : ProbDist K ℝ} {ν : ∀ k, Law (A k)} {e : ∀ k, A k → E} {μ : Law E}
    (mix : μ.Mixture θ ν e) (x : E → X) (y : E → Y) (s : E → S) (z : S) (u v : K → ℝ)
    (fixed : (∀ k, (ν k).H (x ∘ e k) = μ.H x) ∨ (∀ k, (ν k).H (y ∘ e k) = μ.H y)) :
    θ.expect (fun k => w.adjusted (u k) (v k) (ν k) (x ∘ e k) (y ∘ e k) (s ∘ e k) z) ≤
      w.adjusted (θ.expect u) (θ.expect v) μ x y s z := by
  have a := mix.given s x
  have b := mix.given s y
  have both :
      θ.expect (fun k => (ν k).given (s ∘ e k) (x ∘ e k)) +
      θ.expect (fun k => (ν k).given (s ∘ e k) (y ∘ e k)) -
      θ.expect (fun k => (ν k).H (s ∘ e k)) ≤ μ.given s x + μ.given s y - μ.H s := by
    rcases fixed with left | right
    · have h := mix.difference s x left
      rw [ProbDist.expect_sub] at h
      linarith only [b,h]
    · have h := mix.difference s y right
      rw [ProbDist.expect_sub] at h
      linarith only [a,h]
  simp only [adjusted, ProbDist.expect_add, ProbDist.expect_sub, ProbDist.expect_const_mul,
    ProbDist.expect_const, mix.mass]
  linarith only [mul_le_mul_of_nonneg_left a w.ha, mul_le_mul_of_nonneg_left b w.hb,
    mul_le_mul_of_nonneg_left both w.hc]

theorem interpolate_adjusted (w : Prices) {A : K → Type} [∀ k, Fintype (A k)]
    {θ : ProbDist K ℝ} {ν : ∀ k, Law (A k)} {e : ∀ k, A k → E} {μ : Law E}
    (mix : μ.Mixture θ ν e) (x : E → X) (y : E → Y) (s : E → S) (z : S) (u v : K → ℝ)
    (fixed : (∀ k, (ν k).H (x ∘ e k) = μ.H x) ∨ (∀ k, (ν k).H (y ∘ e k) = μ.H y))
    (ok : ∀ k, 0 ≤ w.adjusted (u k) (v k) (ν k) (x ∘ e k) (y ∘ e k) (s ∘ e k) z) :
    0 ≤ w.adjusted (θ.expect u) (θ.expect v) μ x y s z := by
  refine le_trans ?_ (w.expect_adjusted_le mix x y s z u v fixed)
  exact Finset.sum_nonneg (fun k _ => mul_nonneg (θ.nonneg k) (ok k))

/-- A single strict corner of positive weight rules out equality.
This includes mixtures with zero weights on arbitrary corners. -/
theorem interpolate_strict (w : Prices) {A : K → Type} [∀ k, Fintype (A k)]
    {θ : ProbDist K ℝ} {ν : ∀ k, Law (A k)} {e : ∀ k, A k → E} {μ : Law E}
    (mix : μ.Mixture θ ν e) (x : E → X) (y : E → Y) (s : E → S) (z : S) (u v : K → ℝ)
    (fixed : (∀ k, (ν k).H (x ∘ e k) = μ.H x) ∨ (∀ k, (ν k).H (y ∘ e k) = μ.H y))
    (ok : ∀ k, 0 ≤ w.adjusted (u k) (v k) (ν k) (x ∘ e k) (y ∘ e k) (s ∘ e k) z)
    (one : ∃ k, 0 < θ k ∧ 0 < w.adjusted (u k) (v k) (ν k) (x ∘ e k) (y ∘ e k) (s ∘ e k) z) :
    0 < w.adjusted (θ.expect u) (θ.expect v) μ x y s z := by
  refine lt_of_lt_of_le ?_ (w.expect_adjusted_le mix x y s z u v fixed)
  obtain ⟨k,hk,pos⟩ := one
  exact Finset.sum_pos' (fun i _ => mul_nonneg (θ.nonneg i) (ok i))
    ⟨k,Finset.mem_univ _,mul_pos hk pos⟩

/-- Specialization to the tangent used on the low side of the crossing. -/
theorem interpolate (w : Prices) {A : K → Type} [∀ k, Fintype (A k)]
    {θ : ProbDist K ℝ} {ν : ∀ k, Law (A k)} {e : ∀ k, A k → E} {μ : Law E}
    (mix : μ.Mixture θ ν e) (x : E → X) (y : E → Y) (s : E → S) (z : S) (p : K → ℝ)
    (fixed : (∀ k, (ν k).H (x ∘ e k) = μ.H x) ∨ (∀ k, (ν k).H (y ∘ e k) = μ.H y))
    (ok : ∀ k, 0 ≤ w.margin (p k) (ν k) (x ∘ e k) (y ∘ e k) (s ∘ e k) z) :
    0 ≤ w.margin (θ.expect p) μ x y s z := by
  simpa only [margin, ProbDist.expect_sub, ProbDist.expect_const_mul, ProbDist.expect_const,
    affine] using w.interpolate_adjusted mix x y s z (fun k => tangent (p k))
      (fun k => log 2 - 3 * tangent (p k)) fixed ok

private theorem negative (w : Prices) {a b c d : ℝ}
    (ha : a < 0) (hb : b < 0) (hc : c < 0) (hd : d < 0) :
    w.a*a + w.b*b + w.c*c + w.d*d < 0 := by
  let m := max (max a b) (max c d)
  have neg : m < 0 := max_lt (max_lt ha hb) (max_lt hc hd)
  have low : max a b ≤ m := le_max_left _ _
  have high : max c d ≤ m := le_max_right _ _
  linarith only [mul_neg_of_pos_of_neg w.pos neg,
    mul_le_mul_of_nonneg_left ((le_max_left a b).trans low) w.ha,
    mul_le_mul_of_nonneg_left ((le_max_right a b).trans low) w.hb,
    mul_le_mul_of_nonneg_left ((le_max_left c d).trans high) w.hc,
    mul_le_mul_of_nonneg_left ((le_max_right c d).trans high) w.hd]

/-- A nonnegative margin at the actual law excludes simultaneous strict improvement. -/
theorem exclude_adjusted (w : Prices) {I J : Type} [Fintype I] [Fintype J]
    (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) (z : S)
    {t u v : ℝ} (hu : t ≤ u) (hv : v ≤ log 2 - binEntropy n.p - t)
    (rare : 1 - (Axis.table n x y).mass s z < 0.356)
    (ok : 0 ≤ w.adjusted u v (Axis.table n x y) Prod.fst Prod.snd s z) :
    t ≤ Axis.cost n x y s := by
  by_contra! cheap
  unfold Axis.cost at cheap
  dsimp only at cheap
  rw [max_lt_iff, max_lt_iff] at cheap
  apply ok.not_gt
  exact w.negative (sub_neg.mpr (cheap.1.1.trans_le hu)) (sub_neg.mpr (cheap.1.2.trans_le hu))
    (by linarith only [hv, cheap.2]) (sub_neg.mpr rare)

/-- A strictly positive weighted margin excludes a tie as well. -/
theorem exclude_tie (w : Prices) {I J : Type} [Fintype I] [Fintype J]
    (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) (z : S)
    {t u v : ℝ} (hu : t ≤ u) (hv : v ≤ log 2 - binEntropy n.p - t)
    (rare : 1 - (Axis.table n x y).mass s z ≤ 0.356)
    (ok : 0 < w.adjusted u v (Axis.table n x y) Prod.fst Prod.snd s z) :
    t < Axis.cost n x y s := by
  by_contra! cheap
  rw [Axis.cost,max_le_iff,max_le_iff] at cheap
  apply ok.not_ge
  exact add_nonpos (add_nonpos (add_nonpos
    (mul_nonpos_of_nonneg_of_nonpos w.ha (sub_nonpos.mpr (cheap.1.1.trans hu)))
    (mul_nonpos_of_nonneg_of_nonpos w.hb (sub_nonpos.mpr (cheap.1.2.trans hu))))
    (mul_nonpos_of_nonneg_of_nonpos w.hc (by linarith only [hv,cheap.2])))
    (mul_nonpos_of_nonneg_of_nonpos w.hd (sub_nonpos.mpr rare))

theorem exclude (w : Prices) {I J : Type} [Fintype I] [Fintype J]
    (n : Noise) (x : Axis I) (y : Axis J) (s : I × J → S) (z : S)
    (rare : 1 - (Axis.table n x y).mass s z < 0.356)
    (ok : 0 ≤ w.margin n.p (Axis.table n x y) Prod.fst Prod.snd s z) :
    binEntropy n.p / 2 ≤ Axis.cost n x y s := by
  exact w.exclude_adjusted n x y s z (tangent_upper n)
    (by linarith only [tangent_upper n]) rare ok

end Prices

/-- A sufficient condition for the four-report bound. The prices may depend on the table.
The checker handles whole regions together using `Prices.interpolate`. -/
theorem bound_of_prices
    (cover : ∀ (n : Noise), 0.11 ≤ n.p → n.p ≤ star.p →
      ∀ {I J : Type} [Fintype I] [Fintype J] (x : Axis I) (y : Axis J) (s : I × J → Fin 16),
        Fintype.card I ≤ 4 → Fintype.card J ≤ 4 →
        ∀ z, 1 - (Axis.table n x y).mass s z < 0.356 →
          ∃ w : Prices, 0 ≤ w.margin n.p (Axis.table n x y) Prod.fst Prod.snd s z) :
    FourReportBound := by
  rintro n lo hi I J _ _ x y s a b ⟨z,h⟩
  obtain ⟨w,ok⟩ := cover n lo hi x y s a b z h
  exact w.exclude n x y s z h ok

end Rati.Condensation.NoisyParity.Masks
