/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PublishedSource
import Rati.Condensation.ProductView

/-!
# Joint law of the hidden and observed subwords

A single reference law suffices for joint tests on all tuples of
distinct positions up to the design order.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E F D : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {w : Law F} {P : F → Law E} {μ : Law E} {t : F → D} {d : Draw (RowData F E n)}
    {k : ℕ} {j : Fin k → Fin n}

open Record Function

theorem Mixture.push (a : Mixture w P μ) : (w.compound P).Push μ Sigma.snd := by
  intro x
  rw [compound_mass,← a]
  exact w.p.expect_congr fun i => (P i).push_id x

omit [Fintype E] [Fintype F] in
private def zip : ((Fin k → F) × (Fin k → E)) ≃ (Fin k → Σ _ : F, E) where
  toFun a i := ⟨a.1 i,a.2 i⟩
  invFun a := (fun i => (a i).1, fun i => (a i).2)
  left_inv _ := rfl
  right_inv _ := rfl

theorem compound_words (w : Law F) (P : F → Law E)
    (g : (Fin k → F) → (Fin k → E) → ℝ) :
    (w.iid k).p.expect (fun y => (tensor (P ∘ y)).p.expect (g y)) =
      ((w.compound P).iid k).p.expect (fun u => g (word k Sigma.fst u) (word k Sigma.snd u)) := by
  rw [ProbDist.expect,ProbDist.expect,← zip.sum_comp,Fintype.sum_prod_type]
  simp only [ProbDist.expect,iid_apply,tensor_apply,Finset.mul_sum,zip,Equiv.coe_fn_mk,
    comp_apply,compound,Finset.prod_mul_distrib,mul_assoc]
  rfl

theorem PublishedRows.tuple (h : PublishedRows w P μ t r d) (p : Injective j) (b : k ≤ r) :
    (law d).SameLaw (fun v => (view j (hidden d v),view j (state d v)))
      ((w.compound P).iid k) (fun u => (word k Sigma.fst u,word k Sigma.snd u)) := by
  apply SameLaw.of_expect
  intro g
  let f := fun y x => g (y,x)
  refine (h.joint ((view_card j).trans b) (fun y x => f (view j y) (view j x))
    (fun y => (uses_view j).comp (f (view j y)))
    (fun x => (uses_view j).comp (fun y => f y (view j x)))).trans ?_
  refine Eq.trans ?_ (compound_words w P f)
  refine Eq.trans ?_ ((tensor_view (fun _ => w) p).expect
    (fun y => (tensor (P ∘ y)).p.expect (f y)))
  exact (w.iid n).p.expect_congr fun y => (tensor_view (P ∘ y) p).expect (f (view j y))

theorem PublishedRows.single (h : PublishedRows w P μ t r d) (b : 1 ≤ r) (i : Fin n) :
    (law d).Push (w.compound P) (fun v => ⟨hidden d v i,state d v i⟩) := by
  have q := h.tuple (j := fun _ : Fin 1 => i) (fun _ _ _ => Subsingleton.elim _ _) b
  have a := q.map (fun u => (⟨u.1 0,u.2 0⟩ : Σ _ : F,E))
  exact fun x => (a x).trans ((w.compound P).iid_at 1 0 x)

end Rati.Condensation.Law.Marginal
