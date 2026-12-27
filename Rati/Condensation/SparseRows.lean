/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SparseMixture
import Rati.Condensation.MarginalTests
import Rati.Condensation.ConditionalSlice

/-!
# Conditional lists preserving every small marginal

A row is a short list of fine words with a common coarse word.
On the tested positions the conditional law is unchanged.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {F D : Type} [Fintype F] {w : Law F} {t : F → D}

/-- Agreement of draws on local tests. -/
def Same (r : ℕ) (a b : Draw (Fin n → F)) :=
  ∀ ⦃s : Finset (Fin n)⦄, s.card ≤ r → ∀ f : (Fin n → F) → ℝ, Uses s f →
    a.eval f = b.eval f

omit [Fintype F] in
theorem Same.of_tests [Finite F] {a b : Draw (Fin n → F)}
    (h : ∀ k : Queries F n r, a.eval (test k) = b.eval (test k)) : Same r a b := by
  let _ := Fintype.ofFinite F
  have e (d : Draw (Fin n → F)) (u : (Fin n → F) → ℝ) :
      ∑ x, d.law.mass d.get x * u x = d.eval u :=
    d.law.group_on _ _ (fun _ => Finset.mem_univ _) _
  have m := Agree.of_tests (p := a.law.mass a.get) (q := b.law.mass b.get)
    (fun k : Queries F n r => (e _ _).trans ((h k).trans (e _ _).symm))
  exact fun _ l f v => (e _ _).symm.trans ((m l f v).trans (e _ _))

def listSize (N n r : ℕ) := n.choose (min n r) * N ^ min n r + 1

theorem query_size (F : Type) [Fintype F] (n r : ℕ) :
    Fintype.card (Queries F n r) + 1 = listSize (Fintype.card F) n r := by
  simp [Queries,Positions,listSize]

structure Row (w : Law F) (t : F → D) (r : ℕ) (a : Draw (Fin n → F)) : Prop where
  small : a.size ≤ listSize (Fintype.card F) n r
  read : ∀ i j, word n t (a.get i) = word n t (a.get j)
  model : ∃ d : Draw (Fin n → F), (w.iid n).Slice (word n t) d.law d.get ∧
    (∀ i j, word n t (a.get i) = word n t (d.get j)) ∧ Same r a d

theorem split_row (r : ℕ) {d : Draw (Fin n → F)}
    (a : (w.iid n).Slice (word n t) d.law d.get) :
    ∃ v : Draw (Draw (Fin n → F)), (∀ i, Row w t r (v.get i)) ∧
      ∀ f, v.eval (fun q => q.eval f) = d.eval f := by
  obtain ⟨v,l,g⟩ := d.split (test (r := r))
    (good := fun x => ∀ j, word n t x = word n t (d.get j)) a.same
  obtain ⟨j⟩ := d.law.nonempty
  exact ⟨v,fun i => ⟨(l i).1.trans_eq (query_size _ _ _),fun x y =>
    ((l i).2.1 x j).trans ((l i).2.1 y j).symm,
    d,a,(l i).2.1,Same.of_tests (l i).2.2⟩,g⟩

theorem rows (w : Law F) (t : F → D) (r : ℕ) :
    ∃ v : Draw (Draw (Fin n → F)), (∀ i, Row w t r (v.get i)) ∧
      ∀ f, v.eval (fun q => q.eval f) = (w.iid n).p.expect f := by
  obtain ⟨K,i,μ,A,j,ν,p,h,b,_⟩ := (w.iid n).decompose (word n t)
  let d := fun k => (⟨_,ν k,fun x => p ⟨k,x⟩⟩ : Draw (Fin n → F))
  choose v s g using fun k => split_row r (d := d k) (compound_slice h b k)
  refine ⟨(Draw.ofLaw μ).bind v,fun a => s a.1 a.2,fun f => ?_⟩
  rw [Draw.bind_eval]
  exact (μ.p.expect_congr (fun k => g k f)).trans
    ((μ.compound_expect ν (f ∘ p)).symm.trans (h.expect f))

end Rati.Condensation.Law.Marginal
