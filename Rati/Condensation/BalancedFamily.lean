/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrthogonalBlocks
import Rati.Condensation.IsolatedDraw

/-!
# Raising the order with a hidden choice among exact rows
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly
variable {m n r N : ℕ} {E D I : Type} [Fintype E] [Fintype I]
    {μ : Law E} {y : D → ℝ} {a : I → ℝ}

/-- Every row is exact. The *weighted sum* of their errors is invisible
to r positions. No normalization is needed for the weights here. -/
structure BalancedFamily (μ : Law E) (y : D → ℝ) (r : ℕ) (a : I → ℝ)
    (f : I → (Fin n → E) → D) : Prop where
  exact_row : ∀ i d, OrthogonalBelow μ 1 (fun w => hit d (f i w) - y d)
  total : ∀ d, OrthogonalBelow μ (r + 1)
    (fun w => ∑ i, a i * (hit d (f i w) - y d))

namespace BalancedFamily

variable {f : I → (Fin n → E) → D}

theorem scale (h : BalancedFamily μ y r a f) (b : ℝ) :
    BalancedFamily μ y r (fun i => b * a i) f := by
  refine ⟨h.exact_row, fun d => ?_⟩
  simpa only [mul_assoc, mul_sum] using (h.total d).scale b

theorem combine {J : Type} [Fintype J] {g : J → (Fin n → E) → D} {b : J → ℝ}
    (h : BalancedFamily μ y r a f) (u : BalancedFamily μ y r b g) :
    BalancedFamily μ y r (Sum.elim a b) (Sum.elim f g) := by
  refine ⟨fun i => Sum.rec (fun i => h.exact_row i) (fun i => u.exact_row i) i, fun d => ?_⟩
  simpa only [Fintype.sum_sum_type, Sum.elim_inl,Sum.elim_inr,neg_one_mul,sub_neg_eq_add] using
    (h.total d).sub ((u.total d).scale (-1))

/-- A selector hidden from r positions can choose among ordinary exact
rows to give a result hidden from r + 1 positions. -/
theorem select {g : (Fin m → E) → I} (h : BalancedFamily μ y (r + 1) a f)
    (v : IsolatedRow μ a r g) :
    IsolatedRow μ y (r + 1) (fun w : Fin (n + m) → E =>
      f (g (w ∘ lastBlock n m)) (w ∘ firstBlock n m)) := by
  classical
  intro d
  let H (i) := fun x => hit d (f i x) - y d
  let T (i : I) (w : Fin (n + m) → E) :=
    H i (w ∘ firstBlock n m) * (hit i (g (w ∘ lastBlock n m)) - a i)
  have c (i : I) : OrthogonalBelow μ (1 + (r + 1)) (T i) := by
    have p : OrthogonalBelow μ (r + 1) (fun w => hit i (g w) - a i) :=
      (below_succ (μ := μ) (k := r)).mpr (v i)
    exact @OrthogonalBelow.blocks n m 1 (r + 1) E _ μ (H i)
      (fun w => hit i (g w) - a i) (h.exact_row i d) p
  have b := OrthogonalBelow.sum (s := univ) (U := T) (fun i _ => c i)
  rw [add_comm 1] at b
  apply below_succ.mp
  convert b.sub (((h.total d).pad m).scale (-1)) using 1
  funext w
  have identity (z : I) (u : I → ℝ) :
      ∑ i, u i * (hit i z - a i) - -1 * ∑ i, a i * u i = u z := by
    simp only [mul_sub,sum_sub_distrib,neg_one_mul,sub_neg_eq_add,
      mul_comm _ (a _), sub_add_cancel]
    simp [hit,mul_ite]
  exact (identity (g (w ∘ lastBlock n m)) (fun i => H i (w ∘ firstBlock n m))).symm

end BalancedFamily

/-- Equal weights inside a group of N choices. -/
def Batch (μ : Law E) (y : D → ℝ) (r n N : ℕ) :=
  ∃ f : Fin N → (Fin n → E) → D, BalancedFamily μ y r (fun _ => 1) f

end Rati.Condensation.Law.Marginal
