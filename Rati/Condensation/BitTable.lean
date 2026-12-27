/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitBlend
import Rati.Condensation.MatchCounts
import Rati.Condensation.BalancedDraw

/-!
# Decomposing the counts without changing any label law
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open Finset
variable {D : Type} [Fintype D] [DecidableEq D] {N n r : ℕ}
    {A : (Fin n → Bool) → D → ℤ} {P : D → ℤ[X]} {σ : Law Bool} {y : D → ℝ}

theorem weighted_degree (u : (Fin n → Bool) → ℤ) : (weighted u).natDegree ≤ n := by
  apply natDegree_sum_le_of_forall_le
  intro w _
  rw [word_weight]
  exact (natDegree_C_mul_le _ _).trans (atom_degree (Nat.le_of_lt_succ (falseCount w).isLt))

theorem layers_unique {F G : ℤ[X]} (a : F.natDegree ≤ n) (b : G.natDegree ≤ n)
    (h : ∀ k : Fin (n + 1), layer n k F = layer n k G) : F = G := by
  refine (layers a).symm.trans (Eq.trans ?_ (layers b))
  refine sum_congr rfl fun k e => ?_
  rw [h ⟨k,mem_range.mp e⟩]

/-- Decompose a table one layer at a time. Each labeling has its
prescribed law simultaneously at *all* input biases. -/
theorem table_partition (l : ∀ d, (P d).natDegree ≤ n)
    (a : ∀ w d, 0 ≤ A w d) (e : ∀ w, ∑ d, A w d = N)
    (c : ∀ k : Fin (n + 1), ∀ d, ∑ w : Words k, A w.val d = (N : ℤ) * layer n k (P d)) :
    ∃ f : Fin N → (Fin n → Bool) → D, (∀ i d, massPoly (f i) d = P d) ∧
      ∀ w d, ∑ i, (if f i w = d then 1 else 0) = A w d := by
  have pick (k : Fin (n + 1)) := decompose_counts
    (A := fun w : Words k => A w.val) (q := fun d => layer n k (P d))
    (fun w => a w.val) (fun w => e w.val) (c k)
  choose g b u using pick
  let f (i : Fin N) (w : Fin n → Bool) := g (falseCount w) i ⟨w,rfl⟩
  refine ⟨f,fun i d => ?_,fun w d => u _ ⟨w,rfl⟩ d⟩
  let v (w : Fin n → Bool) : ℤ := if f i w = d then 1 else 0
  have z : massPoly (f i) d = weighted v := by
    apply sum_congr rfl
    intro w _
    unfold v
    split <;> simp
  rw [z]
  apply layers_unique (weighted_degree v) (l d)
  intro k
  rw [layer_weighted,← b k i d]
  refine sum_congr rfl fun w _ => ?_
  rcases w with ⟨w,rfl⟩
  rfl

omit [Fintype D] [DecidableEq D] in
theorem mean_zero {f : (Fin n → Bool) → D} {d : D}
    (a : (σ.iid n).mass f d = y d) :
    OrthogonalBelow σ 1 (fun w => hit d (f w) - y d) := by
  classical
  apply (below_succ (k := 0)).mpr
  apply centered_empty
  rw [ProbDist.expect_sub,ProbDist.expect_const,sub_eq_zero]
  simpa [ProbDist.expect,hit,mass,mul_ite] using a

end Rati.Condensation.Law.BitPoly
