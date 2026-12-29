/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountReplacement

/-!
# From a real score to a randomized finite report

Interpolate between the reports at adjacent integers. Three
forward averages give a randomized report which is smooth for
every bounded decision on its output alphabet.
-/

noncomputable section
namespace Rati.Learning.CountSimulation
open Set Real ProbDist

open Rati.Math.MovingAverage Filter Topology

variable {A B : Type*} [Fintype A] [Fintype B] {h x : ℝ}
    (G : ℤ → ProbDist B ℝ)

def blend (x : ℝ) : ProbDist B ℝ :=
  mix (Int.fract x) (Int.fract_nonneg x) (Int.fract_lt_one x).le (G ⌊x⌋) (G (⌊x⌋ + 1))

theorem blend_int (k : ℤ) : blend G k = G k := by
  ext i
  simp [blend]

theorem blend_interval (k : ℤ) (hx : x ∈ Icc (k : ℝ) (k + 1)) (i : B) :
    blend G x i = (1 - (x - k)) * G k i + (x - k) * G (k + 1) i := by
  rcases hx.2.eq_or_lt with e|he
  · rw [e, show (k:ℝ) + 1 = (↑(k+1:ℤ) : ℝ) by push_cast; rfl, blend_int]
    push_cast
    ring
  simp only [blend, mix_apply, Int.fract, Int.floor_eq_iff.mpr ⟨hx.1, he⟩]

theorem blend_cont (i : B) : Continuous (fun x => blend G x i) := by
  have hs (k : ℤ) : ContinuousOn (fun t => blend G t i) (Icc (k:ℝ) (k + 1)) :=
    (continuousOn_congr fun t ht => blend_interval G k ht i).mpr (by fun_prop)
  rw [continuous_iff_continuousAt]
  intro x
  let k := ⌊x⌋
  have hu : x < (k:ℝ) + 1 := Int.lt_floor_add_one x
  rcases (Int.floor_le x).lt_or_eq with hl|hl
  · exact (hs k).continuousAt (Icc_mem_nhds hl hu)
  have hl' : (↑(k-1 : ℤ) : ℝ) < x := by
    push_cast
    dsimp [k]
    linarith
  have hh : (↑(k-1 : ℤ) : ℝ) + 1 = x := by
    push_cast
    dsimp [k]
    linarith
  have h₁ := hs (k-1)
  rw [hh] at h₁
  have h₂ := hs k
  rw [continuousAt_iff_continuous_left_right]
  constructor
  · exact (h₁ x ⟨hl'.le, le_rfl⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsLE hl')
  have he : (k : ℝ) = x := hl
  rw [show Icc (k:ℝ) (k + 1) = Icc x (k + 1) by rw [he]] at h₂
  exact (h₂ x ⟨le_rfl, hu.le⟩).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE hu)

def render (hh : 0 < h) (x : ℝ) : ProbDist B ℝ where
  prob i := smooth h (fun t => blend G t i) x
  nonneg i := smooth_lower hh (blend_cont G i) fun t _ => (blend G t).nonneg i
  sum_eq_one := by
    have he := smooth_sum (fun i t => blend G t i) (fun _ => 1) (blend_cont G) h x
    simp only [one_mul, sum_eq_one, smooth_const hh] at he
    exact he.symm

theorem render_expect (hh : 0 < h) (x : ℝ) (z : B → ℝ) :
    (render G hh x).expect z = smooth h (fun t => (blend G t).expect z) x := by
  have he := smooth_sum (fun i t => blend G t i) z (blend_cont G) h x
  simpa only [mul_comm (z _), expect, render] using he.symm

theorem blend_test (z : B → ℝ) :
    Continuous (fun t => (blend G t).expect z) := by
  unfold expect
  exact continuous_finsetSum _ fun i _ => (blend_cont G i).mul continuous_const

theorem test_mem (P : ProbDist A ℝ) {z : A → ℝ} (hz : ∀ i, z i ∈ Icc (0 : ℝ) 1) :
    P.expect z ∈ Icc (0 : ℝ) 1 :=
  ⟨(P.expect_const 0).symm.le.trans (P.expect_mono fun i => (hz i).1),
   (P.expect_mono fun i => (hz i).2).trans_eq (P.expect_const 1)⟩

theorem tv_test {P Q : ProbDist B ℝ} {e : ℝ}
    (h : ∀ z : B → ℝ, (∀ i, z i ∈ Icc (0 : ℝ) 1) → P.expect z ≤ Q.expect z + e) :
    tvDist P Q ≤ e := by
  let z (i) : ℝ := if Q i ≤ P i then 1 else 0
  have he := h z (by intro i; unfold z; split <;> constructor <;> norm_num)
  rw [← sub_le_iff_le_add', expect, expect, ← Finset.sum_sub_distrib] at he
  rw [tvDist_eq_sum_pos, Finset.sum_filter]
  refine le_trans (le_of_eq (Finset.sum_congr rfl ?_)) he
  intro i _
  unfold z
  split <;> simp

end Rati.Learning.CountSimulation
