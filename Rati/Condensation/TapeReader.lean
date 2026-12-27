/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeTrim
import Rati.Condensation.ObservationLaw

/-!
# Averaging the cost of a private report

Reading a private report costs the entropy of the short list plus
its conditional entropy given the forecast. Single-position tests
on the labels recover the average of the latter exactly.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Tape
open Real Set Rati.Learning

variable {E F U J : Type} [Fintype E] [Fintype F] [Fintype U]
    {w : Law F} {κ : Law U} {μ : Law E} {z : J → F → U → E} {C M : ℝ}
    {n r : ℕ} {s : Finset (Fin n)} {f : (Fin n → E) → ℝ} {j : Fin n → J}
    {d : J → F → U → E → ℝ}
    {v e : Draw (LabelRow F U n)} {η m R : ℝ} {b : (Fin n → F) → ℝ}
    {Q X : Type} {q : J → F → U → Q} {D : ℝ}

theorem rate_nonneg (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E)
    (q : J → F → U → Q) (i : J) : 0 ≤ rate w κ μ z q i := by
  classical
  refine expect_nonnegative w.p fun y => ?_
  let x := z i y
  have b : κ.given x (q i y) ≤ κ.given (id ∘ x) ((fun _ : E => ()) ∘ x) :=
    κ.given_le x (fun _ _ _ => rfl)
  unfold labelCost score
  rw [ProbDist.expect_sub,κ.expect_charge,sub_nonneg]
  refine b.trans ((μ.given_le_charge κ x id (fun _ => ())).trans_eq ?_)
  exact κ.p.expect_congr fun u => by simp [x,Law.charge,Law.mass,μ.p.sum_eq_one]

def reader (z : J → F → U → E) (j : Fin n → J) (x : J → E → X) (a : LabelRow F U n) :=
  a.2.law.H (applyWord (fun i => x (j i)) ∘ project z j a.1 ∘ a.2.get)

def privateRate (w : Law F) (κ : Law U) (z : J → F → U → E) (q : J → F → U → Q)
    (x : J → E → X) (i : J) :=
  w.p.expect (fun y => κ.given (x i ∘ z i y) (q i y))

omit [Fintype E] in
theorem reader_le (a : Matched w (fun _ => κ) r v) (k : 1 ≤ r)
    (b : ∀ i, list q j r (v.get i)) (z : J → F → U → E) (x : J → E → X) :
    v.eval (reader z j x) ≤ listCost (Fintype.card U) n r +
      ∑ i, privateRate w κ z q x (j i) := by
  let f := fun i y => κ.given (x (j i) ∘ z (j i) y) (q (j i) y)
  let g := fun i t => f i ((v.get t).1 i)
  have e (i) : v.law.p.expect (g i) = privateRate w κ z q x (j i) := by
    have h := a.labels (s := {i}) (by simpa using k) (fun y => f i (y i))
      (fun _ _ h => congrArg _ (h i (by simp)))
    exact h.trans ((w.iid_at n i).expect (f i))
  refine (v.law.p.expect_mono (g := fun t => listCost (Fintype.card U) n r + ∑ i, g i t)
    (fun t => Short.given (b t) k (a.row t)
      (fun i => x (j i) ∘ z (j i) ((v.get t).1 i)))).trans_eq ?_
  rw [ProbDist.expect_add,ProbDist.expect_const,← v.law.sum_expect g]
  simp only [e]

theorem reader_mix (a : Matched w (fun _ => κ) r v) (k : 1 ≤ r)
    (b : ∀ i, list q j r (v.get i)) (z : J → F → U → E) (x : J → E → X)
    (o : m ∈ Ioo (0 : ℝ) 1) (l : 1 - m ≤ 2 * η) :
    (v.mix e o).eval (reader z j x) ≤ listCost (Fintype.card U) n r +
      (∑ i, privateRate w κ z q x (j i)) + 2 * η * (n * log (Fintype.card E)) := by
  have t : 0 ≤ v.eval (reader z j x) :=
    expect_nonnegative v.law.p fun i => (v.get i).2.law.H_nonneg _
  have h : e.eval (reader z j x) ≤ n * log (Fintype.card E) := by
    refine (e.law.p.expect_mono (g := fun _ => n * log (Fintype.card E)) (fun i => ?_)).trans_eq
      (e.law.p.expect_const _)
    let A := e.get i
    let p := project z j A.1 ∘ A.2.get
    have h' : reader z j x A ≤ A.2.law.H p :=
      A.2.law.H_mono fun _ _ w => congrArg (applyWord (fun i => x (j i))) w
    exact h'.trans ((A.2.law.H_card p).trans (by simp [log_pow]))
  have d : 0 ≤ n * log (Fintype.card E) :=
    le_trans (expect_nonnegative e.law.p fun i => (e.get i).2.law.H_nonneg _) h
  rw [Draw.mix_eval]
  exact add_le_add ((mul_le_of_le_one_left t o.2.le).trans (reader_le a k b z x))
    ((mul_le_mul_of_nonneg_left h (sub_pos.mpr o.2).le).trans
      (mul_le_mul_of_nonneg_right l d))

end Rati.Condensation.Law.Marginal.Tape
