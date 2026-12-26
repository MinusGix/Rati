/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySweepStep
import Rati.Condensation.ParityPeakError

/-!
# Computing the crossing from the four costs

One evaluation gives an updated noise and both marks. Each iteration
buys a factor of ten in the error bound. Approximate iterations have
a separate bound in terms of their local errors.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Sweep
open Real Set Filter Topology

variable {z w : Point}

theorem fixed_iff (h : InWide z) : step z = z ↔ z = root := by
  refine ⟨fun e => dist_eq_zero.mp ?_,fun e => e.symm ▸ step_root⟩
  have a := wide_contraction h root_mem.wider
  rw [e,step_root] at a
  exact le_antisymm (by linarith only [a]) dist_nonneg

/-- A rounded update w within δ of the exact update gives an error bar
on w itself. Only the starting point needs to be in the box. -/
theorem posterior (h : InBox z) {δ : ℝ} (r : dist w (step z) ≤ δ) :
    dist w root ≤ (dist z w + 10*δ) / 9 := by
  linarith only [decrease h,dist_triangle z w root,dist_triangle w (step z) root,r]

/-- The true answer lies within 10/9 times the size of the correction. -/
theorem residual (h : InBox z) : dist z root ≤ 10/9 * dist z (step z) := by
  linarith only [decrease h,dist_triangle z (step z) root]

theorem iterate_mem (h : InBox z) (k : ℕ) : InBox (step^[k] z) := by
  induction k with
  | zero => exact h
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.step_mem

theorem iterate_bound (h : InBox z) (k : ℕ) :
    dist (step^[k] z) root ≤ (1 / 10 : ℝ)^k * dist z root := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ]
    exact (decrease (iterate_mem h k)).trans (by linarith only [ih])

/-- Start from the first rational improvement in the worked example. -/
def trial (k : ℕ) : Point := step^[k] start

theorem trial_error (k : ℕ) : dist (trial k) root ≤ (1 / 10 : ℝ)^k / 200 :=
  (iterate_bound start_mem k).trans (by
    linarith only [mul_le_mul_of_nonneg_left initial (by positivity : 0 ≤ (1 / 10 : ℝ)^k)])

theorem converges (h : InBox z) :
    Tendsto (fun k : ℕ => step^[k] z) atTop (𝓝 root) := by
  rw [tendsto_iff_dist_tendsto_zero]
  exact squeeze_zero (fun _ => dist_nonneg) (iterate_bound h) (by
    simpa only [zero_mul] using (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 10) (by norm_num)).mul_const (dist z root))

/-- The limit is exactly the threshold and its two optimal marks. -/
theorem trial_limit : Tendsto trial atTop (𝓝 (star.p,star.q,star.r)) :=
  converges start_mem

/-- Per-step errors of size δ contribute at most 10δ/9 in total. The
hypothesis on δ keeps all subsequent points inside the contraction box. -/
theorem rounding {a : ℕ → Point} {δ : ℝ} (small : δ ≤ 0.001) (first : InBox (a 0))
    (localError : ∀ i, dist (a (i + 1)) (step (a i)) ≤ δ) (k : ℕ) :
    InBox (a k) ∧ dist (a k) root ≤
      (1 / 10 : ℝ)^k * (dist (a 0) root - 10*δ/9) + 10*δ/9 := by
  induction k with
  | zero => exact ⟨first,by simp⟩
  | succ k ih =>
    have h := decrease ih.1
    have e := dist_triangle (a (k + 1)) (step (a k)) root
    rw [pow_succ]
    exact ⟨mem_of_close (by linarith only [ih.1.wider.close,h,e,small,localError k]),
      by linarith only [ih.2,h,e,localError k]⟩

/-- All coefficients of each correction sum to zero and its positive
coefficients sum to at most one. Only the range of the four costs matters. -/
theorem correction_bound {a b c j l u : ℝ} (ha : a ∈ Icc l u) (hb : b ∈ Icc l u)
    (hc : c ∈ Icc l u) (hj : j ∈ Icc l u) :
    dist (correction a b c j) 0 ≤ u-l := by
  rw [dist_le]
  simp only [correction,Prod.fst_zero,Prod.snd_zero,sub_zero]
  refine ⟨abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ha.1,ha.2,hb.1,hb.2,hc.1,hc.2,hj.1,hj.2]

variable (n : Noise) (x y : ℝ)

/-- The size of one step never exceeds the four-cost spread. -/
theorem step_le : dist (n.p, x, y) (step (n.p, x, y)) ≤ peakSpread n x y := by
  have u : cost n.p x y ≤ peakUpper n x y := le_max_right _ _
  have l : lowerEnd n x y ≤ minCost n.p x y := min_le_right _ _
  simp only [cost,max_le_iff] at u
  simp only [minCost,le_min_iff] at l
  have e (z w : Point) : dist (z+w) z = dist w 0 := by simp
  rw [dist_comm,step,e]
  exact correction_bound ⟨min_le_left _ _,le_max_left _ _⟩
    ⟨l.1.2,u.1.2⟩ ⟨l.1.1,u.1.1⟩ ⟨l.2,u.2⟩

/-- One set of four costs controls all three errors at once. The
corrected triple has a ninefold smaller error bar than the spread. -/
theorem spread_bound (h : InBox (n.p, x, y)) :
    dist (n.p, x, y) root ≤ 10/9 * peakSpread n x y ∧
    dist (step (n.p, x, y)) root ≤ peakSpread n x y / 9 := by
  have r := (residual h).trans (mul_le_mul_of_nonneg_left (step_le n x y) (by norm_num))
  exact ⟨r,by linarith only [decrease h,r]⟩

/-- A bound on the cost spread also suffices throughout the larger box. -/
theorem wide_spread_bound (h : InWide (n.p, x, y)) :
    dist (n.p, x, y) root ≤ 5/4 * peakSpread n x y ∧
    dist (step (n.p, x, y)) root ≤ peakSpread n x y / 4 := by
  have c := wide_contraction h root_mem.wider
  rw [step_root] at c
  have t := dist_triangle (n.p, x, y) (step (n.p, x, y)) root
  constructor <;> linarith only [c,t,step_le n x y]

end Rati.Condensation.NoisyParity.Masks.Priority.Sweep
