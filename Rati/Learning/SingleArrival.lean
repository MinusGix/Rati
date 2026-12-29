/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ConversionRange

/-!
# The first appearance of a rare observation

At mixture weight s, a test on m independent observations has
a first-order contribution that is a nonnegative table on a
single observation. The error is bounded by its probability at
the background and the square of the expected number of arrivals.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.Rare
open Set Real Filter Topology CountSimulation Channel.MixtureBudget ProbDist

variable {A : Type*} [Fintype A] {m : ℕ} {s : ℝ}

theorem average_mem (P : ProbDist A ℝ) {g : A → ℝ} {u : ℝ}
    (h : ∀ i, g i ∈ Icc (0 : ℝ) u) : P.expect g ∈ Icc (0 : ℝ) u :=
  ⟨(P.expect_const 0).symm.le.trans (P.expect_mono fun i => (h i).1),
    (P.expect_mono fun i => (h i).2).trans_eq (P.expect_const u)⟩

def prepend (g : (Fin (m + 1) → A) → ℝ) (a : A) (w : Fin m → A) :=
  g (Fin.cons a w)

theorem first (P : ProbDist A ℝ) (g : (Fin (m + 1) → A) → ℝ) :
    (P.iid (m + 1)).expect g =
      P.expect (fun a => (P.iid m).expect (prepend g a)) := by
  rw [expect, ← (Fin.consEquiv (fun _ : Fin (m + 1) => A)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, iid_apply, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, expect, prepend, Finset.mul_sum, mul_assoc]

def skip (P : ProbDist A ℝ) (g : (Fin (m + 1) → A) → ℝ) (w : Fin m → A) :=
  P.expect (fun a => prepend g a w)

theorem mix_first (P Q : ProbDist A ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (g : (Fin (m + 1) → A) → ℝ) :
    ((mix s hs.1 hs.2 P Q).iid (m + 1)).expect g =
      (1 - s) * ((mix s hs.1 hs.2 P Q).iid m).expect (skip P g) +
      s * ((mix s hs.1 hs.2 P Q).iid m).expect (skip Q g) := by
  rw [first, expect_mix, expect_swap P _ (prepend g), expect_swap Q _ (prepend g)]
  rfl

theorem skip_mem (P : ProbDist A ℝ) {g : (Fin (m + 1) → A) → ℝ}
    (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1) (w : Fin m → A) :
    skip P g w ∈ Icc (0 : ℝ) 1 :=
  average_mem P fun a => hg (Fin.cons a w)

theorem skip_mean (P : ProbDist A ℝ) (g : (Fin (m + 1) → A) → ℝ) :
    (P.iid (m + 1)).expect g = (P.iid m).expect (skip P g) :=
  (first P g).trans (expect_swap P _ (prepend g))

theorem perturbation (P Q : ProbDist A ℝ) (hs : s ∈ Icc (0 : ℝ) 1)
    (g : (Fin m → A) → ℝ) (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    |((mix s hs.1 hs.2 P Q).iid m).expect g - (P.iid m).expect g| ≤ m * s := by
  induction m with
  | zero => simp [expect,iid_apply]
  | succ m ih =>
    let R := (mix s hs.1 hs.2 P Q).iid m
    have hp := average_mem R (skip_mem P hg)
    have hq := average_mem R (skip_mem Q hg)
    have hh := abs_le.mp (ih (skip P g) (skip_mem P hg))
    rw [mix_first P Q hs, skip_mean P, abs_le, Nat.cast_succ]
    constructor <;> linarith only [hh.1, hh.2, hs.1,
      mul_le_mul_of_nonneg_left hp.2 hs.1, mul_le_mul_of_nonneg_left hq.2 hs.1,
      mul_nonneg hs.1 hp.1, mul_nonneg hs.1 hq.1]

/-- A nonnegative table giving the first-order contribution
from a single new observation, for every alternative law. -/
theorem first_order (P : ProbDist A ℝ) (g : (Fin m → A) → ℝ)
    (hg : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    ∃ f : A → ℝ, (∀ a, f a ∈ Icc (0 : ℝ) m) ∧
      ∀ (Q : ProbDist A ℝ) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      |((mix s hs.1 hs.2 P Q).iid m).expect g - s * Q.expect f| ≤
        (P.iid m).expect g + (m * s)^2 := by
  induction m with
  | zero =>
    refine ⟨fun _ => 0,fun _ => by simp,fun Q s hs => ?_⟩
    have he : (mix s hs.1 hs.2 P Q).iid 0 = P.iid 0 := by ext; simp [iid_apply]
    simp only [he,expect_const,mul_zero,sub_zero,Nat.cast_zero,zero_mul,
      zero_pow (by decide : 2 ≠ 0),add_zero,abs_of_nonneg (average_mem _ hg).1, le_refl]
  | succ m ih =>
    obtain ⟨f,hf,he⟩ := ih (skip P g) (skip_mem P hg)
    let u a := (P.iid m).expect (prepend g a)
    refine ⟨fun a => f a + u a, fun a => ?_, fun Q s hs => ?_⟩
    · have hu : u a ∈ Icc (0:ℝ) 1 := average_mem _ fun w => hg _
      rw [Nat.cast_succ]
      exact ⟨add_nonneg (hf a).1 hu.1,add_le_add (hf a).2 hu.2⟩
    have hu : Q.expect u = (P.iid m).expect (skip Q g) := expect_swap Q _ (prepend g)
    have hh := abs_le.mp (he Q s hs)
    have hj := abs_le.mp (perturbation P Q hs (skip Q g) (skip_mem Q hg))
    have hq := average_mem Q hf
    have hd := (average_mem (P.iid m) (skip_mem P hg)).1
    have hx := mul_nonneg hs.1 (show 0 ≤ (P.iid m).expect (skip P g) + ((m:ℝ)*s)^2
      from add_nonneg hd (sq_nonneg _))
    rw [mix_first P Q hs, skip_mean P, expect_add, hu, abs_le,Nat.cast_succ]
    constructor <;> linarith only [mul_le_mul_of_nonneg_left hh.1 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hh.2 (sub_nonneg.mpr hs.2),
      mul_le_mul_of_nonneg_left hj.1 hs.1, mul_le_mul_of_nonneg_left hj.2 hs.1,
      mul_le_mul_of_nonneg_left hq.2 (sq_nonneg s), mul_nonneg (sq_nonneg s) hq.1,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) (sq_nonneg s),hx,sq_nonneg s]

end Rati.Learning.SampleConversion.Rare
