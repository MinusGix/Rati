/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BalancedDraw
import Rati.Condensation.WordLayout

/-!
# Making a draw insensitive to each individual input
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

variable {E D F : Type} [Fintype E] [Fintype D] [Fintype F]
    {μ : Law E} {κ : Law D} {ν : Law F} {n m t : ℕ}
    {u : (Fin m → E) → ℝ} {f : (Fin m → E) → D}

/-- Use the first t letters to place m slots in the remaining n.
Observing a seed letter by itself cannot change the output law. -/
def Selection.run (s : Selection (μ.iid t) m n) (f : (Fin m → E) → D)
    (w : Fin (t + n) → E) : D :=
  let z := (Law.append E t n).symm w
  f (view (s.index z.1) z.2)

theorem Selection.centered (s : Selection (μ.iid t) m n) (b : CountCentered μ u) :
    Centered (fun _ => μ) 1 (s.run u) := by
  have p := μ.iid_append t n
  have r (z : (Fin t → E) × (Fin n → E)) :
      s.run u (Law.append E t n z) = u (view (s.index z.1) z.2) := by
    simp [run]
  have a (y : Fin t → E) :
      (μ.iid n).p.expect (fun w => u (view (s.index y) w)) = 0 :=
    ((tensor_view (fun _ => μ) (s.inj y)).expect u).trans b.mean
  apply centered_single
  · refine (p.expect (s.run u)).symm.trans ?_
    change ((μ.iid t).prod (μ.iid n)).p.expect (s.run u ∘ Law.append E t n) = 0
    rw [prod_expect]
    simp only [comp_apply,r,a,ProbDist.expect_const]
  intro i v
  refine (p.expect (fun w => s.run u w * v (w i))).symm.trans ?_
  change ((μ.iid t).prod (μ.iid n)).p.expect (fun z =>
    s.run u (Law.append E t n z) * v (Law.append E t n z i)) = 0
  rw [prod_expect]
  obtain ⟨j,rfl⟩ := finSumFinEquiv.surjective i
  cases j with
  | inl j =>
    simp only [r,Law.append_apply,Sum.elim_inl,ProbDist.expect_mul_const,a,zero_mul,
      ProbDist.expect_const]
  | inr j =>
    simp only [r,Law.append_apply,Sum.elim_inr]
    exact s.average b j v

theorem Selection.draw (s : Selection (μ.iid t) m n) (b : BalancedDraw μ κ f) :
    IsolatedDraw μ κ 1 (s.run f) := fun d => s.centered (b d)

end Rati.Condensation.Law.Marginal
