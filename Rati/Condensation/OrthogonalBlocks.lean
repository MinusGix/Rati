/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TestBlocks
import Rati.Condensation.BitExpand

/-!
# Products and linear combinations of orthogonal contrasts
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly
variable {m n j k : ℕ} {E : Type} [Fintype E] {μ : Law E}
    {u v : (Fin m → E) → ℝ}

namespace OrthogonalBelow

theorem mono (b : OrthogonalBelow μ j u) (l : k ≤ j) : OrthogonalBelow μ k u :=
  fun _ h => b (h.trans_le l)

theorem zero : OrthogonalBelow μ k (fun _ : Fin m → E => 0) := by
  intro A l v h
  simp only [zero_mul,ProbDist.expect_const]

theorem sub (a : OrthogonalBelow μ k u) (b : OrthogonalBelow μ k v) :
    OrthogonalBelow μ k (fun w => u w - v w) := by
  intro A l t h
  simp only [sub_mul,ProbDist.expect_sub,a l t h,b l t h, sub_self]

theorem scale (a : OrthogonalBelow μ k u) (b : ℝ) :
    OrthogonalBelow μ k (fun w => b * u w) := by
  intro A l t h
  simp only [mul_assoc, ProbDist.expect_const_mul, a l t h, mul_zero]

theorem sum {ι : Type} {U : ι → (Fin m → E) → ℝ} {s : Finset ι}
    (a : ∀ i ∈ s, OrthogonalBelow μ k (U i)) :
    OrthogonalBelow μ k (fun w => ∑ i ∈ s, U i w) := by
  intro A l t h
  simp only [ProbDist.expect, Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun i e => a i e l t h

theorem pad (a : OrthogonalBelow μ k u) (n : ℕ) :
    OrthogonalBelow μ k (fun w : Fin (m + n) → E => u (w ∘ firstBlock m n)) := by
  have b : OrthogonalBelow μ 0 (fun _ : Fin n → E => 1) :=
    fun _ h => (Nat.not_lt_zero _ h).elim
  simpa only [Nat.add_zero,mul_one] using a.blocks b

end OrthogonalBelow

/-- Each position in a product of contrasts must be touched. -/
theorem contrast_below (σ : Law Bool) (s : Finset (Fin n)) :
    OrthogonalBelow σ s.card (contrast (σ.p true) s) := by
  intro A l v h
  obtain ⟨i,m,t⟩ := Finset.not_subset.mp (mt Finset.card_le_card l.not_ge)
  apply h.zero_of_avg (fun _ => σ) t
  intro x
  let f (_ : Fin n) (b : Bool) := σ.p true - if b then 1 else 0
  have u (b : Bool) : contrast (σ.p true) s (update x i b) =
      (∏ j ∈ s.erase i, f j (x j)) * f i b := by
    rw [contrast, ← Finset.prod_erase_mul _ _ m, update_self]
    refine congrArg (· * f i b) (Finset.prod_congr rfl fun j a => ?_)
    rw [update_of_ne (Finset.ne_of_mem_erase a)]
  simp only [avg,u,ProbDist.expect_const_mul]
  have y : σ.p.expect (f i) = 0 := by
    unfold f
    rw [ProbDist.expect_sub, ProbDist.expect_const, ProbDist.expect, Fintype.sum_bool]
    simp
  rw [y,mul_zero]

end Rati.Condensation.Law.Marginal
