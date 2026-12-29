/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.ObservableOrder
public import Mathlib.Analysis.SpecialFunctions.Artanh

/-! # Recovering derivatives of half log odds from mean derivatives

If the mean sign is m = tanh f, then m' = f' - f' m². The Leibniz
rule gives a triangular system. Its diagonal 1 - m(0)² is positive.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.ProbeResponse
open Filter Set
open scoped Topology

variable {u : ℕ → ℕ → ℝ} {a : ℕ → ℝ} {k : ℕ}

/-- The derivatives of the square, given the derivatives of the function. -/
def squareDeriv (a : ℕ → ℝ) (k : ℕ) :=
  ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * a j * a (k - j)

theorem squareDeriv_zero (a : ℕ → ℝ) : squareDeriv a 0 = a 0 ^ 2 := by
  simp [squareDeriv, sq]

theorem squareDeriv_limit (h : ∀ j ≤ k, Tendsto (fun n => u n j) atTop (𝓝 (a j))) :
    Tendsto (fun n => squareDeriv (u n) k) atTop (𝓝 (squareDeriv a k)) := by
  refine tendsto_finsetSum _ fun j hj => ?_
  exact ((h j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).const_mul _).mul
    (h _ (Nat.sub_le _ _))

/-- The input sequence consists of derivatives, without factorial scaling. -/
def inverseDeriv (a : ℕ → ℝ) : ℕ → ℝ
  | 0 => Real.artanh (a 0)
  | k + 1 => (a (k + 1) + ∑ j : Fin k, (k.choose j : ℝ) *
      inverseDeriv a (j + 1) * squareDeriv a (k - j)) / (1 - a 0 ^ 2)
termination_by k => k
decreasing_by exact Nat.succ_lt_succ j.isLt

theorem inverseDeriv_limit (ha : a 0 ∈ Ioo (-1 : ℝ) 1)
    (h : ∀ j ≤ k, Tendsto (fun n => u n j) atTop (𝓝 (a j))) :
    Tendsto (fun n => inverseDeriv (u n) k) atTop (𝓝 (inverseDeriv a k)) := by
  have hp : 0 < 1 - a 0 := sub_pos.mpr ha.2
  have hq : 0 < 1 + a 0 := by linarith [ha.1]
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have ht := h 0 (Nat.zero_le k)
    cases k with
    | zero =>
      simp only [inverseDeriv, Real.artanh]
      exact (((ht.const_add 1).div (ht.const_sub 1) hp.ne').sqrt).log
        (Real.sqrt_pos_of_pos (div_pos hq hp)).ne'
    | succ k =>
      have hn : 1 - a 0 ^ 2 ≠ 0 := by nlinarith only [mul_pos hp hq]
      simp only [inverseDeriv.eq_2 (k := k)]
      refine ((h _ le_rfl).add (tendsto_finsetSum _ fun j _ => ?_)).div
        ((ht.pow 2).const_sub 1) hn
      have hj : j.val + 1 < k + 1 := Nat.succ_lt_succ j.isLt
      exact ((ih (j + 1) hj (fun i hi => h i (hi.trans hj.le))).const_mul _).mul
        (squareDeriv_limit fun i hi =>
          h i (hi.trans ((Nat.sub_le _ _).trans (Nat.le_succ k))))

end Rati.Learning.ProbeResponse
