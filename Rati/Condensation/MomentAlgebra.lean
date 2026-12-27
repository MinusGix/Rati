/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LowDegreeTests
import Rati.Condensation.MarginalTests
import Rati.Condensation.SupportBound

/-!
# Products of local tests and equality of moments
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r k : ℕ} {E : Type} {A B : Finset (Fin n)}
    {u v : (Fin n → E) → ℝ} {i : Fin n}

theorem Degree.mono (a : Degree r u) (b : r ≤ k) : Degree k u := by
  induction a with
  | term l t => exact .term (l.trans b) t
  | add _ _ s t => exact s.add t

theorem Degree.mul (a : Degree r u) (b : Degree k v) :
    Degree (r+k) (fun x => u x * v x) := by
  induction a with
  | @term s f l t =>
    induction b with
    | @term w g m y =>
      refine .term (s := s ∪ w) ((Finset.card_union_le _ _).trans (Nat.add_le_add l m)) ?_
      intro x z e
      dsimp only
      rw [t (x := x) (y := z) (fun j h => e j (Finset.mem_union_left _ h)),
        y (x := x) (y := z) (fun j h => e j (Finset.mem_union_right _ h))]
    | add _ _ p q => simp only [mul_add]; exact p.add q
  | add _ _ p q => simp only [add_mul]; exact p.add q

theorem Degree.scale (a : Degree r u) (c : ℝ) : Degree r (fun x => c * u x) :=
  ((Degree.const c).mul a).mono (Nat.zero_add r).le

theorem Degree.sub (a : Degree r u) (b : Degree r v) : Degree r (fun x => u x - v x) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using a.add (b.scale (-1))

theorem Degree.letter (i : Fin n) (f : E → ℝ) : Degree 1 (fun x => f (x i)) :=
  .term (s := {i}) (by simp) (fun _ _ e => congrArg f (e i (by simp)))

theorem Uses.mul (a : Uses A u) (b : Uses B v) : Uses (A ∪ B) (fun x => u x * v x) :=
  fun _ _ h => congrArg₂ (· * ·) (a fun j t => h j (Finset.mem_union_left _ t))
    (b fun j t => h j (Finset.mem_union_right _ t))

theorem uses_letter (i : Fin n) (f : E → ℝ) : Uses {i} (fun x => f (x i)) :=
  fun _ _ e => congrArg f (e i (by simp))

variable [Fintype E]

theorem Agree.degree {p q : (Fin n → E) → ℝ} (a : Agree r p q) (b : Degree r u) :
    ∑ x, p x * u x = ∑ x, q x * u x := by
  induction b with
  | term l t => exact a l _ t
  | add _ _ v w => simp only [mul_add,Finset.sum_add_distrib,v,w]

theorem Uses.factor (p : Fin n → Law E) (a : Uses A u) (b : Uses B v) (e : Disjoint A B) :
    (tensor p).p.expect (fun x => u x * v x) = (tensor p).p.expect u * (tensor p).p.expect v := by
  induction A using Finset.induction_on generalizing u with
  | empty =>
    obtain ⟨y⟩ := (tensor p).nonempty
    have g : u = fun _ => u y := funext fun x => a (by simp)
    rw [g,ProbDist.expect_const_mul,ProbDist.expect_const]
  | @insert j T m ih =>
    obtain ⟨l,t⟩ := Finset.disjoint_insert_left.mp e
    have f : Marginal.avg p j v = v := by
      ext x
      simp only [Marginal.avg,b.update_other l,ProbDist.expect_const]
    have w : Uses T (Marginal.avg p j u) := by simpa [m] using a.avg p j
    have q := ih w t
    rw [avg_adjoint,f,avg_expect] at q
    exact q

theorem expect_letter (p : Fin n → Law E) (i : Fin n) (f : E → ℝ) :
    (tensor p).p.expect (fun x => f (x i)) = (p i).p.expect f := by
  rw [← avg_expect p i]
  unfold avg
  simp only [Function.update_self,ProbDist.expect_const]

end Rati.Condensation.Law.Marginal
