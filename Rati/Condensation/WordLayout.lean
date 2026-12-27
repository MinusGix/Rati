/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ObservationProjection

/-!
# Grouping independent positions and sampling a group
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] (μ : Law E) {k l : ℕ}

theorem push_equiv {ν : Law F} (e : E ≃ F) (h : ∀ w, μ.p w = ν.p (e w)) :
    μ.Push ν e := by
  intro a
  rw [mass,Finset.sum_eq_single (e.symm a)]
  · simp [h]
  · exact fun y _ g => ite_eq_right (fun r => g ((e.eq_symm_apply).mpr r))
  simp

/-- Row-major indexing of k groups of l letters. -/
def flatten (E : Type) (k l : ℕ) : (Fin k → Fin l → E) ≃ (Fin (k*l) → E) :=
  (Equiv.curry (Fin k) (Fin l) E).symm.trans (finProdFinEquiv.arrowCongr (Equiv.refl E))

omit [Fintype E] in
@[simp] theorem flatten_apply (w : Fin k → Fin l → E) (i : Fin k) (j : Fin l) :
    flatten E k l w (finProdFinEquiv (i,j)) = w i j := by
  change Function.uncurry w (finProdFinEquiv.symm (finProdFinEquiv (i,j))) = w i j
  rw [Equiv.symm_apply_apply]
  rfl

theorem iid_groups (k l : ℕ) :
    ((μ.iid l).iid k).Push (μ.iid (k*l)) (flatten E k l) := by
  apply push_equiv
  intro w
  simp only [iid_apply]
  rw [← Fintype.prod_prod_type (fun a : Fin k × Fin l => μ.p (w a.1 a.2))]
  exact Fintype.prod_equiv finProdFinEquiv _ _ (by rintro ⟨i,j⟩; simp)

def append (E : Type) (k l : ℕ) :
    ((Fin k → E) × (Fin l → E)) ≃ (Fin (k+l) → E) :=
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin l) E).symm.trans
    (finSumFinEquiv.arrowCongr (Equiv.refl E))

omit [Fintype E] in
@[simp] theorem append_apply (u : Fin k → E) (v : Fin l → E) (i : Fin k ⊕ Fin l) :
    append E k l (u,v) (finSumFinEquiv i) = Sum.elim u v i := by
  change Sum.elim u v (finSumFinEquiv.symm (finSumFinEquiv i)) = _
  rw [Equiv.symm_apply_apply]

theorem iid_append (k l : ℕ) :
    ((μ.iid k).prod (μ.iid l)).Push (μ.iid (k+l)) (append E k l) := by
  apply push_equiv
  rintro ⟨u,v⟩
  simp only [prod_apply,iid_apply]
  refine (Fintype.prod_sum_type (fun i : Fin k ⊕ Fin l => μ.p (Sum.elim u v i))).symm.trans ?_
  exact Fintype.prod_equiv finSumFinEquiv _ _ (fun i => by rw [append_apply])

end Rati.Condensation.Law
