/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SavingRefinement
import Rati.Condensation.BlockMasks

/-!
# The total saving over silence can only grow with word length
-/

noncomputable section
namespace Rati.Condensation
open Real Set Rati.Learning

variable {E X U V : Type} [Fintype E] [Fintype U] [Fintype V]
  (μ : Law E) (x : Bool → E → X) (α : Law U) (β : Law V)

theorem Law.iid_tail (k : ℕ) :
    (μ.iid (k+1)).Push (μ.iid k) (Fin.tail (α := fun _ => E)) := by
  classical
  intro w
  rw [Law.mass,← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (k+1) => E)),Fintype.sum_prod_type]
  have b : (∑ u, μ.p u * (μ.iid k).p w) = (μ.iid k).p w := by
    rw [← Finset.sum_mul,μ.p.sum_eq_one,one_mul]
  refine Eq.trans ?_ b
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single w]
  · rw [Fin.consEquiv_apply,Fin.tail_cons,ite_eq_left rfl,Law.iid_apply,Fin.prod_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Law.iid_apply]
  · intro y _ ne
    rw [Fin.consEquiv_apply,Fin.tail_cons,ite_eq_right ne]
  · simp

namespace TwoReader

/-- A strict improvement cannot disappear at a later word length. -/
theorem saving_words :
    Monotone fun k => savingOverSilence (μ.iid k) (words k x) := by
  apply monotone_nat_of_le_succ
  intro k
  apply saving_of_refinement (μ.iid_tail k)
  intro i u v h
  exact funext fun j => congrFun h j.succ

/-- The same conclusion holds for a fixed pair of independent
private laws, with one draw at each reader per word. -/
theorem saving_masked_words :
    Monotone fun k => savingOverSilence ((μ.iid k).prod (α.prod β)) (masked (words k x)) := by
  apply monotone_nat_of_le_succ
  intro k
  have p : ((μ.iid (k+1)).prod (α.prod β)).Push ((μ.iid k).prod (α.prod β))
      (Prod.map (Fin.tail (α := fun _ => E)) id) := by
    intro w
    rw [Law.prod_mass,μ.iid_tail k,(α.prod β).push_id]
    rfl
  apply saving_of_refinement p
  intro i u v h
  have m := congrArg Prod.snd h
  exact Prod.ext (funext fun j => congrFun (congrArg Prod.fst h) j.succ) m

end TwoReader

end Rati.Condensation
