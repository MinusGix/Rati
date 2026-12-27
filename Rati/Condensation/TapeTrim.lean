/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TapeSparse

/-!
# Budgeting information across public and private draws

Balance the expected score of the label word first. Then balance
the remaining score on the private tape conditional on that word.
Only the sum over the word is constrained.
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

def labelCost (κ : Law U) (μ : Law E) (z : J → F → U → E) (q : J → F → U → Q)
    (i : J) (y : F) := κ.p.expect (score κ μ (z i y) (q i y))

def rate (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E) (q : J → F → U → Q)
    (i : J) := w.p.expect (labelCost κ μ z q i)

def bill (w : Law F) (κ : Law U) (μ : Law E) (z : J → F → U → E) (q : J → F → U → Q)
    (j : Fin n → J) (D η : ℝ) := (∑ i, rate w κ μ z q (j i)) + n * D * √(modulus η)

def list (q : J → F → U → Q) (j : Fin n → J) (r : ℕ) (t : LabelRow F U n) :=
  Short (fun i => q (j i) (t.1 i)) r t.2

variable [Finite J] (w κ μ z q) in
theorem trim :
    ∃ D : ℝ, 0 < D ∧ ∀ {n r : ℕ} {η : ℝ}, Scale n r η → ∀ j : Fin n → J,
      ∃ b v, Plan w κ μ z j r ((1 - η)^2) η (2 * exp (bill w κ μ z q j D η))
        (list q j r) b v := by
  let f := fun (_ : Unit) i y => labelCost κ μ z q i y - rate w κ μ z q i
  let g := fun (_ : Unit) (t : J × F) u =>
    score κ μ (z t.1 t.2) (q t.1 t.2) u - labelCost κ μ z q t.1 t.2
  obtain ⟨A,a,h⟩ := balance_family (fun _ => w) f
    (fun _ _ => by simp [f,rate,ProbDist.expect_sub,ProbDist.expect_const])
  obtain ⟨B,d,k⟩ := normalized_family (fun _ => κ) g
    (fun _ _ => by simp [g,labelCost,ProbDist.expect_sub,ProbDist.expect_const])
  refine ⟨A+B,add_pos a d,?_⟩
  intro n r η s j
  obtain ⟨b,l,o⟩ := h s j
  have t : Share w r (1-η) b := ⟨fun y => ⟨(l.range y).1,(l.range y).2.trans
    (sub_le_self _ (half_pos s.mem.1).le)⟩,l.moments⟩
  let R := 2 * exp (bill w κ μ z q j (A+B) η)
  have loc (y : Fin n → F) : ∃ v : Lot U n, 0 < b y →
      (∀ i, Same r (v.get i) (Draw.ofLaw (κ.iid n)) ∧ list q j r (y,v.get i) ∧
        ∀ x, atom z j (y,v.get i) x ≤ R * (μ.iid n).p x) ∧
      ∀ u, (1 - η) * lotMass v u ≤ (κ.iid n).p u := by
    by_cases c : 0 < b y
    · obtain ⟨p,P,e⟩ := k s (fun i => (j i,y i))
      have bound (u) (m : 0 < p u) :
          (∑ i, score κ μ (z (j i) (y i)) (q (j i) (y i)) (u i)) ≤
            bill w κ μ z q j (A+B) η := by
        have h₁ := o y c ()
        have h₂ := e u m ()
        simp only [f,g,Finset.sum_sub_distrib] at h₁ h₂
        unfold bill
        linarith only [h₁,h₂]
      obtain ⟨v,hv⟩ := sparse (x := fun i => z (j i) (y i))
        (q := fun i => q (j i) (y i)) P bound
      exact ⟨v,fun _ => hv⟩
    exact ⟨Draw.pure (Draw.ofLaw (κ.iid n)),fun u => (c u).elim⟩
  choose v hv using loc
  refine ⟨_,v,t.shrink s.mem,fun y => ?_,fun y hy =>
    (hv y (pos_of_mul_pos_right hy (by linarith only [s.mem.2]))).1,fun y u => ?_⟩
  · exact (mul_le_of_le_one_left (t.mem y).1 (sub_le_self _ s.mem.1.le)).trans_lt
      ((l.range y).2.trans_lt (sub_lt_self _ (half_pos s.mem.1)))
  have nn := (κ.iid n).p.nonneg u
  rcases (t.mem y).1.eq_or_lt with i|i
  · rw [← i,mul_zero,zero_mul]
    exact mul_nonneg (by linarith only [s.mem.2]) nn
  rw [mul_comm (1 - η),mul_assoc]
  exact (mul_le_mul_of_nonneg_left ((hv y i).2 u) i.le).trans
    (mul_le_mul_of_nonneg_right (l.range y).2 nn)

end Rati.Condensation.Law.Marginal.Tape
