/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryLink

/-!
# An information bound allowing noiseless feedback

A sender observes the previous outputs before choosing the next
input. Conditional distributions can be arbitrary. The product
of the fair-input output laws is one reference for all policies.
Relative to this reference, the second moment of each transcript
density is at most the exponential of the sum of strengths.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

variable {Y : Type*} [Fintype Y] {N : ℕ}

def total (K : Fin N → Channel Bool Y ℝ) := ∑ j, strength (K j)

def baseline (K : Fin N → Channel Bool Y ℝ) := ProbDist.pi fun j => reference (K j)

/-- At each step choose a distribution of the next input bit given
all outputs received so far. The channel at that step is fixed. -/
def Feedback : ∀ {n : ℕ}, (Fin n → Channel Bool Y ℝ) → ProbDist (Fin n → Y) ℝ → Prop
  | 0, _, _ => True
  | n + 1, K, p => ∃ (b : ProbDist Bool ℝ) (v : Y → ProbDist (Fin n → Y) ℝ),
      (∀ y, Feedback (fun i => K i.succ) (v y)) ∧
      ∀ w, p w = (b.bind (K 0).kernel) (w 0) * v (w 0) (Fin.tail w)

variable {K : Fin N → Channel Bool Y ℝ}

theorem independent_feedback (K : Fin N → Channel Bool Y ℝ) (p : Fin N → ProbDist Bool ℝ) :
    Feedback K (ProbDist.pi fun i => (p i).bind (K i).kernel) := by
  induction N with
  | zero => trivial
  | succ n ih =>
    refine ⟨p 0, fun _ => ProbDist.pi fun i : Fin n =>
      (p i.succ).bind (K i.succ).kernel, fun _ => ih _ _, fun w => ?_⟩
    exact Fin.prod_univ_succ _

theorem baseline_cons (K : Fin (N + 1) → Channel Bool Y ℝ) (w : Fin (N + 1) → Y) :
    baseline K w = reference (K 0) (w 0) * baseline (fun j : Fin N => K j.succ) (Fin.tail w) :=
  Fin.prod_univ_succ _

theorem baseline_expect (K : Fin (N + 1) → Channel Bool Y ℝ) (f : (Fin (N + 1) → Y) → ℝ) :
    (baseline K).expect f = (reference (K 0)).expect (fun y =>
      (baseline (fun j : Fin N => K j.succ)).expect (fun w => f (Fin.cons y w))) := by
  rw [ProbDist.expect, ← (Fin.consEquiv (fun _ => Y)).sum_comp, Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, baseline_cons, Fin.cons_zero, Fin.tail_cons, ProbDist.expect,
    Finset.mul_sum, mul_assoc]

theorem Feedback.moment {p : ProbDist (Fin N → Y) ℝ} (h : Feedback K p) :
    ∃ f : (Fin N → Y) → ℝ, (∀ w, p w = baseline K w * f w) ∧
      (baseline K).expect (fun w => f w ^ 2) ≤ Real.exp (total K) := by
  induction N with
  | zero =>
    refine ⟨fun _ => 1, fun w => ?_, ?_⟩
    · have a := p.sum_eq_one
      have b := (baseline K).sum_eq_one
      rw [Fintype.sum_unique] at a b
      rw [Subsingleton.elim w default, mul_one, a, b]
    · simp [total, ProbDist.expect_const]
  | succ n ih =>
    obtain ⟨b, v, hv, e⟩ := h
    let L (i : Fin n) := K i.succ
    choose g hg ht using fun y => ih (K := L) (p := v y) (hv y)
    refine ⟨fun w => density (K 0) b (w 0) * g (w 0) (Fin.tail w), fun w => ?_, ?_⟩
    · rw [e, output, hg, baseline_cons]
      unfold L
      ring
    rw [baseline_expect]
    simp only [Fin.cons_zero, Fin.tail_cons, mul_pow, ProbDist.expect_const_mul]
    have he : total K = strength (K 0) + total L := Fin.sum_univ_succ _
    rw [he, Real.exp_add]
    apply le_trans _ (mul_le_mul_of_nonneg_right ((density_moment (K 0) b).trans
      (by rw [add_comm]; exact Real.add_one_le_exp _)) (Real.exp_pos (total L)).le)
    rw [← ProbDist.expect_mul_const]
    exact ProbDist.expect_mono _ fun y => mul_le_mul_of_nonneg_left (ht y) (sq_nonneg _)

end Rati.Learning.BinaryLink
