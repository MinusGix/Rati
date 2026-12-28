/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorSimulation

/-!
# From a prior average to a fixed truth

Suppose a fixed finite experiment can simulate the growing records with
vanishing error. A bounded statistic that vanishes in the prior average
then vanishes under each truth whose finite output law is supported by
the prior predictive. The prior needs no atom at that truth.
-/

noncomputable section
namespace Rati.SLT.LawFamily

open Rati.Learning MeasureTheory Filter Set
open scoped Topology

variable {W B : Type*} [MeasurableSpace W] [Fintype B] {ν : Measure W}
  [IsProbabilityMeasure ν] {I : ℕ → Type*} [∀ n, Fintype (I n)]

theorem transfer_tv {p q : ∀ n, ProbDist (I n) ℝ} {f : ∀ n, I n → ℝ}
    (hf : ∀ n a, f n a ∈ Icc (0 : ℝ) 1)
    (h : Tendsto (fun n => tvDist (p n) (q n)) atTop (𝓝 0))
    (ht : Tendsto (fun n => (q n).expect (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => (p n).expect (f n)) atTop (𝓝 0) := by
  have hu := h.add ht
  rw [zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => Finset.sum_nonneg fun a _ => mul_nonneg ((p n).nonneg a) (hf n a).1) fun n => ?_
  exact sub_le_iff_le_add.mp ((le_abs_self _).trans
    (abs_expect_sub_le_tvDist _ _ _ (fun a => (hf n a).1) (fun a => (hf n a).2)))

theorem transfer_support {p q : ProbDist B ℝ} (h : AbsCont p q)
    {f : ℕ → B → ℝ} (hf : ∀ n b, 0 ≤ f n b)
    (ht : Tendsto (fun n => q.expect (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => p.expect (f n)) atTop (𝓝 0) := by
  let C := ∑ b, p b / q b
  have he (b) : p b ≤ C * q b := by
    by_cases hp : p b = 0
    · rw [hp]
      exact mul_nonneg (Finset.sum_nonneg fun i _ => div_nonneg (p.nonneg _) (q.nonneg _))
        (q.nonneg _)
    have hb : p b / q b ≤ C := Finset.single_le_sum (f := fun i => p i / q i)
      (fun i _ => div_nonneg (p.nonneg i) (q.nonneg i)) (Finset.mem_univ b)
    exact (div_le_iff₀ (h.pos_of_pos (lt_of_le_of_ne (p.nonneg b) (Ne.symm hp)))).mp hb
  have hu := ht.const_mul C
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun n => Finset.sum_nonneg fun b _ => mul_nonneg (p.nonneg b) (hf n b)) fun n => ?_
  unfold ProbDist.expect
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun b _ =>
    (mul_le_mul_of_nonneg_right (he b) (hf n b)).trans_eq (mul_assoc _ _ _)

variable (F : ∀ n, LawFamily W (I n)) (G : LawFamily W B) (L : ∀ n, Channel B (I n) ℝ)
  {x : W}

/-- The relevant support condition refers only to the smaller experiment. -/
theorem transfer_prior (hs : AbsCont (G.law x) (G.average ν))
    (hl : ∀ᵐ w ∂ν, Tendsto (fun n => tvDist ((G.law w).bind (L n).kernel)
      ((F n).law w)) atTop (𝓝 0))
    (hx : Tendsto (fun n => tvDist ((G.law x).bind (L n).kernel) ((F n).law x)) atTop (𝓝 0))
    {f : ∀ n, I n → ℝ} (hf : ∀ n a, f n a ∈ Icc (0 : ℝ) 1)
    (ht : Tendsto (fun n => ((F n).average ν).expect (f n)) atTop (𝓝 0)) :
    Tendsto (fun n => ((F n).law x).expect (f n)) atTop (𝓝 0) := by
  have hu := average_tv_tendsto ν (F := fun n => G.postprocess (L n)) (G := F) hl
  simp_rw [average_postprocess] at hu
  have hg := transfer_tv hf hu ht
  refine transfer_tv (q := fun n => (G.law x).bind (L n).kernel) hf
    (by simp_rw [tvDist_symm ((F _).law x)]; exact hx) ?_
  simp_rw [ProbDist.expect_bind] at hg ⊢
  exact transfer_support hs (fun n b => Finset.sum_nonneg fun a _ =>
    mul_nonneg ((L n b).nonneg a) (hf n a).1) hg

end Rati.SLT.LawFamily
