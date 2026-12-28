/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.OrthogonalBlocks

/-!
# Pulling a small-marginal identity back through a letter map

The inspector can see whole input letters, including details
forgotten by the map. Average away one unused letter at a time.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Finset Function Rati.Learning

variable {E F : Type} [Fintype E] [Fintype F] {σ : Law E} {τ : Law F}
    {n r : ℕ} {z : E → F} {u : (Fin n → F) → ℝ}

theorem Centered.pullback (h : Centered (fun _ => τ) r u) (a : σ.Push τ z) :
    Centered (fun _ => σ) r (fun w => u (z ∘ w)) := by
  intro A l v b
  have y : Uses univ u := fun _ _ e => congrArg u (funext fun i => e i (mem_univ i))
  generalize (univ : Finset (Fin n)) = S at y
  induction S using Finset.strongInductionOn generalizing u with
  | _ S ih =>
    by_cases d : S ⊆ A
    · simp only [h.trivial (card_le_card d |>.trans l) y,zero_mul,ProbDist.expect_const]
    obtain ⟨i,s,t⟩ := not_subset.mp d
    have g := ih (S.erase i) (erase_ssubset s) (h.avg i) (y.avg _ i)
    rw [← avg_expect _ i]
    refine Eq.trans ?_ g
    apply ProbDist.expect_congr
    intro w
    simp only [Marginal.avg,b.update_other t,comp_update,ProbDist.expect_mul_const]
    exact congrArg (· * v w) (a.expect fun c => u (update (z ∘ w) i c))

theorem OrthogonalBelow.pullback (h : OrthogonalBelow τ r u) (a : σ.Push τ z) :
    OrthogonalBelow σ r (fun w => u (z ∘ w)) := by
  cases r with
  | zero => exact fun _ h => (Nat.not_lt_zero _ h).elim
  | succ r => exact below_succ.mpr ((below_succ.mp h).pullback a)

end Rati.Condensation.Law.Marginal
