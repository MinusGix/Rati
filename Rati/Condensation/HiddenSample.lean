/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SeparateTuples
import Rati.Condensation.EvenEstimate

/-!
# Using an isolated draw as a private sampling table

An exact test on the first block can be implemented with an
isolated randomizer from a second block. The number of inputs
fixed in the joint test is bounded by the same order.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {n m k r b : ℕ} {f : (Fin n → E) → D}

/-- Orthogonality extends from indicators to every score. -/
theorem IsolatedDraw.score (h : IsolatedDraw μ κ r f) (g : D → ℝ) :
    OrthogonalBelow μ (r + 1) (fun w => g (f w) - κ.p.expect g) := by
  classical
  have t := OrthogonalBelow.sum (s := univ) (fun i _ =>
    ((below_succ (μ := μ) (k := r)).mpr (h i)).scale (g i))
  convert t using 1
  funext w
  simp [mul_sub,sum_sub_distrib,hit,mul_ite,ProbDist.expect,mul_comm]

theorem estimated_sample {g : (Fin m → E) → D → ℝ} {v : (Fin m → E) → ℝ} {z : ℝ}
    (a : OrthogonalBelow μ (r + 1) (fun w => v w - z)) (h : IsolatedDraw μ κ r f)
    (b : ∀ x, κ.p.expect (g x) = v x) :
    OrthogonalBelow μ (r + 1) (fun w : Fin (m+n) → E =>
      g (w ∘ firstBlock m n) (f (w ∘ lastBlock m n)) - z) := by
  apply a.substitute (g := fun x y => g x (f y) - z)
  intro x
  have u := h.score (g x)
  rw [b] at u
  simpa only [sub_sub_sub_cancel_right] using u

/-- View a long sequence of labels as a word of blocks. -/
theorem SeparateTuples.group {g : (Fin m → E) → Fin (n * k) → D}
    (h : SeparateTuples μ κ r (r * k) g) :
    SeparateTuples μ (κ.iid k) r r ((Law.flatten D n k).symm ∘ g) := by
  intro A l u a
  let S := A.biUnion (fun i => univ.image fun j : Fin k => finProdFinEquiv (i,j))
  have e : S.card ≤ r * k := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum (g := fun _ => k)
      (fun i _ => ?_)).trans ?_)
    · exact card_image_le.trans (by simp)
    rw [Finset.sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right k l
  have s : Uses S (u ∘ (Law.flatten D n k).symm) := by
    intro x y v
    refine a fun i b => funext fun j => ?_
    have p := v (finProdFinEquiv (i,j)) (mem_biUnion.mpr
      ⟨i,b,Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
    have z (w : Fin (n * k) → D) : (Law.flatten D n k).symm w i j = w (finProdFinEquiv (i,j)) := by
      rw [← Law.flatten_apply ((Law.flatten D n k).symm w) i j,Equiv.apply_symm_apply]
    rw [z,z,p]
  have p : (κ.iid (n * k)).p.expect (u ∘ (Law.flatten D n k).symm) =
      ((κ.iid k).iid n).p.expect u := by
    rw [← (κ.iid_groups n k).mean]
    simp
  have v := h e _ s
  rw [p] at v
  exact v

end Rati.Condensation.Law.Marginal
