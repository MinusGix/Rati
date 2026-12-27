/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseRows

/-!
# A sparse mixture, both publicly and privately

A single table has the prescribed small marginals. Its public
rows and private entries both have polynomial cardinality. Mixing
these tables restores the entire iid auxiliary word exactly.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {F D : Type} [Fintype F] {w : Law F} {t : F → D}

abbrev Table (F : Type) (n : ℕ) := Draw (Draw (Fin n → F))

def flatten (d : Table F n) := d.bind id

omit [Fintype F] in
theorem flatten_eval (d : Table F n) (u : (Fin n → F) → ℝ) :
    (flatten d).eval u = d.eval (fun q => q.eval u) := d.bind_eval id u

structure Valid (w : Law F) (t : F → D) (r : ℕ) (d : Table F n) : Prop where
  small : d.size ≤ listSize (Fintype.card F) n r
  rows : ∀ i, Row w t r (d.get i)
  local_law : Same r (flatten d) (Draw.ofLaw (w.iid n))

theorem tables (w : Law F) (t : F → D) (r : ℕ) :
    ∃ v : Draw (Table F n), v.size ≤ Fintype.card F ^ n + 1 ∧
      (∀ i, Valid w t r (v.get i)) ∧
      ∀ f, v.eval (fun q => (flatten q).eval f) = (w.iid n).p.expect f := by
  classical
  obtain ⟨u,a,b⟩ := rows (n := n) w t r
  obtain ⟨v,l,e⟩ := u.split (fun k : Queries F n r => fun d => d.eval (test k))
    (good := Row w t r) a
  have z (i) : Valid w t r (v.get i) := by
    refine ⟨(l i).1.trans_eq (query_size _ _ _),(l i).2.1,Same.of_tests fun k => ?_⟩
    rw [flatten_eval]
    exact ((l i).2.2 k).trans (b (test k))
  let cell := fun (x : Fin n → F) (y : Fin n → F) => if y = x then (1 : ℝ) else 0
  obtain ⟨s,g,h,j⟩ := v.thin (fun x d => (flatten d).eval (cell x)) (good := Valid w t r) z
  refine ⟨s,by simpa using g,h,fun f => ?_⟩
  have m (x : Fin n → F) : s.eval (fun d => (flatten d).eval (cell x)) =
      (w.iid n).p x := by
    rw [j x]
    simp_rw [flatten_eval,e,b]
    simp [cell,ProbDist.expect,mul_ite]
  have p (d : Table F n) : (flatten d).eval f =
      ∑ x, (flatten d).eval (cell x) * f x := by
    simp only [Draw.eval,ProbDist.expect,Function.comp_apply,Finset.sum_mul]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → F)))]
    exact Finset.sum_congr rfl fun i _ => by simp [cell,mul_ite,ite_mul]
  simp_rw [p]
  change (∑ i, s.law.p i * ∑ x, (flatten (s.get i)).eval (cell x) * f x) = _
  simp only [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_mul]
  exact congrArg (· * f x) (m x)

end Rati.Condensation.Law.Marginal
