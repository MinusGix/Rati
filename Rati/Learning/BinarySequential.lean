/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryContraction
import Rati.Learning.BinaryLimit

/-!
# Sequential surveys with one new respondent per step

A local randomized test of the next record can depend arbitrarily
on earlier received answers. It cannot see earlier raw records. All
links are known. This protocol lies between preassigned tests and a
central sender with feedback.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Panel.RandomReport

variable {U Y : Type*} [Fintype Y] {N : ℕ}

/-- A fresh private coin is allowed at each node. The tail policy
sees the first received answer. -/
def Sequential : ∀ {n : ℕ}, (Fin n → Channel Bool Y ℝ) →
    ((Fin n → U) → ProbDist (Fin n → Y) ℝ) → Prop
  | 0, _, _ => True
  | n + 1, K, H => ∃ (G : Channel U Bool ℝ) (A : Y → (Fin n → U) → ProbDist (Fin n → Y) ℝ),
      (∀ y, Sequential (fun i => K i.succ) (A y)) ∧
      ∀ w z, H w z = (K 0).comp G (w 0) (z 0) * A (z 0) (Fin.tail w) (Fin.tail z)

theorem predetermined (K : Fin N → Channel Bool Y ℝ) (G : Fin N → Channel U Bool ℝ) :
    Sequential K (fun w => ProbDist.pi fun i => (K i).comp (G i) (w i)) := by
  induction N with
  | zero => trivial
  | succ n ih =>
    refine ⟨G 0, fun _ w => ProbDist.pi fun i : Fin n =>
      (K i.succ).comp (G i.succ) (w i), fun _ => ih _ _, fun w z => ?_⟩
    exact Fin.prod_univ_succ _

variable {K : Fin N → Channel Bool Y ℝ} {H : (Fin N → U) → ProbDist (Fin N → Y) ℝ}

theorem Sequential.feedback (h : Sequential K H) (w : Fin N → U) : Feedback K (H w) := by
  induction N with
  | zero => trivial
  | succ n ih =>
    obtain ⟨G, A, a, e⟩ := h
    exact ⟨G (w 0), fun y => A y (Fin.tail w), fun y => ih (a y) _, e w⟩

variable [Fintype U]

theorem step (p : ProbDist U ℝ) {K : Fin (N + 1) → Channel Bool Y ℝ}
    {H : (Fin (N + 1) → U) → ProbDist (Fin (N + 1) → Y) ℝ} {G : Channel U Bool ℝ}
    {A : Y → (Fin N → U) → ProbDist (Fin N → Y) ℝ}
    (h : ∀ w z, H w z = (K 0).comp G (w 0) (z 0) * A (z 0) (Fin.tail w) (Fin.tail z))
    (z : Fin (N + 1) → Y) :
    (p.iid (N + 1)).bind H z =
      transmit G (K 0) p (z 0) * (p.iid N).bind (A (z 0)) (Fin.tail z) := by
  rw [bind_apply, ← (Fin.consEquiv (fun _ => U)).sum_comp, Fintype.sum_prod_type,
    transmit, ProbDist.bind_assoc, bind_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  rw [bind_apply (p.iid N), Finset.mul_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [h, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons, iid_apply, iid_apply,
    Fin.prod_univ_succ]
  simp only [Fin.cons_succ, Fin.cons_zero, Channel.comp]
  ring

/-- Multiplicative affinity bound. It holds even if the next local
test is selected by the recipient using the entire output transcript. -/
theorem Sequential.affinity (h : Sequential K H) {p q r : ProbDist U ℝ} {η : ℝ}
    (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a)
    (hq : ∀ a, η * r a ≤ q a) (hη : 0 < η) :
    exp (-(referenceDistance r p q * total K) / η ^ 2) ≤
      bhattacharyya ((p.iid N).bind H) ((q.iid N).bind H) := by
  induction N with
  | zero =>
    have a := ((p.iid 0).bind H).sum_eq_one
    have b := ((q.iid 0).bind H).sum_eq_one
    rw [Fintype.sum_unique] at a b
    rw [bhattacharyya, Fintype.sum_unique, a, b]
    simp [total]
  | succ n ih =>
    obtain ⟨G, A, a, e⟩ := h
    let L (j : Fin n) := K j.succ
    have ht : total K = strength (K 0) + total L := Fin.sum_univ_succ _
    rw [ht, mul_add, neg_add, add_div, Real.exp_add]
    apply le_trans (mul_le_mul_of_nonneg_right (affinity_bound G (K 0) hr hp hq hη)
      (exp_pos _).le)
    rw [bhattacharyya, bhattacharyya, Finset.sum_mul,
      ← (Fin.consEquiv (fun _ => Y)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_le_sum fun y _ => ?_
    refine (mul_le_mul_of_nonneg_left (ih (a y)) (sqrt_nonneg _)).trans ?_
    rw [bhattacharyya, Finset.mul_sum]
    refine Finset.sum_le_sum fun z _ => ?_
    rw [step p (K := K) e, step q (K := K) e, Fin.consEquiv_apply, Fin.cons_zero, Fin.tail_cons,
      ← Real.sqrt_mul (mul_nonneg ((transmit G (K 0) p).nonneg _) ((transmit G (K 0) q).nonneg _))]
    exact le_of_eq (congrArg Real.sqrt (by ring))

end Rati.Learning.BinaryLink
