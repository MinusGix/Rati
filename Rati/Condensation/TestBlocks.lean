/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.TestOverlap
import Rati.Condensation.WordLayout
import Rati.Condensation.BitPolar

/-!
# Orthogonal contrasts on two disjoint blocks
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset BitPoly
variable {m n j k : ℕ} {E : Type} [Fintype E] {μ : Law E}
    {u v : (Fin m → E) → ℝ} {A : Finset (Fin (m + n))} {t : (Fin (m + n) → E) → ℝ}

theorem touched_blocks (A : Finset (Fin (m + n))) :
    (touched (firstBlock m n) A).card + (touched (lastBlock m n) A).card = A.card := by
  have e := Equiv.sum_comp (finSumFinEquiv (m := m) (n := n))
    (fun i => if i ∈ A then 1 else 0 : Fin (m + n) → ℕ)
  rw [Fintype.sum_sum_type,sum_ite_mem,Finset.univ_inter,sum_const,smul_eq_mul,mul_one] at e
  simpa only [touched, firstBlock, lastBlock, sum_boole, Nat.cast_id] using! e

omit [Fintype E] in
theorem Uses.firstBlock (h : Uses A t) (y : Fin n → E) :
    Uses (touched (BitPoly.firstBlock m n) A)
      (fun x => t (append E m n (x, y))) := by
  intro x z a
  refine h fun i hi => ?_
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> rw [append_apply,append_apply]
  · exact a _ ((mem_touched _).mpr hi)
  rfl

omit [Fintype E] in
theorem Uses.lastBlock (h : Uses A t) (x : Fin m → E) :
    Uses (touched (BitPoly.lastBlock m n) A)
      (fun y => t (append E m n (x, y))) := by
  intro y z a
  refine h fun i hi => ?_
  obtain ⟨i,rfl⟩ := finSumFinEquiv.surjective i
  cases i <;> rw [append_apply,append_apply]
  · rfl
  exact a _ ((mem_touched _).mpr hi)

omit [Fintype E] in
@[simp] theorem append_first (x : Fin m → E) (y : Fin n → E) :
    append E m n (x,y) ∘ firstBlock m n = x :=
  funext fun _ => append_apply _ _ _

omit [Fintype E] in
@[simp] theorem append_last (x : Fin m → E) (y : Fin n → E) :
    append E m n (x,y) ∘ lastBlock m n = y :=
  funext fun _ => append_apply _ _ _

/-- Orthogonality to all tests of fewer than k letters, with no
restriction at k = 0. This convention makes orders add on products. -/
def OrthogonalBelow (μ : Law E) (k : ℕ) (u : (Fin m → E) → ℝ) : Prop :=
  ∀ ⦃s : Finset (Fin m)⦄, s.card < k → ∀ v, Uses s v →
    (μ.iid m).p.expect (fun x => u x * v x) = 0

theorem below_succ : OrthogonalBelow μ (k+1) u ↔ Centered (fun _ => μ) k u := by
  simp only [OrthogonalBelow, Nat.lt_succ_iff, Centered]
  rfl

theorem _root_.Rati.Condensation.Law.Push.mean {F : Type} [Fintype F]
    {ν : Law F} {f : E → F} (h : μ.Push ν f) (g : F → ℝ) :
    μ.p.expect (fun x => g (f x)) = ν.p.expect g :=
  h.expect g

theorem OrthogonalBelow.blocks {v : (Fin n → E) → ℝ}
    (a : OrthogonalBelow μ j u) (b : OrthogonalBelow μ k v) :
    OrthogonalBelow μ (j+k) (fun w : Fin (m + n) → E =>
      u (w ∘ firstBlock m n) * v (w ∘ lastBlock m n)) := by
  intro A l t h
  rw [← (μ.iid_append m n).mean, prod_expect]
  simp only [append_first,append_last]
  have c := touched_blocks A
  rcases (show (touched (firstBlock m n) A).card < j ∨
      (touched (lastBlock m n) A).card < k by omega) with p|p
  · rw [swap_means, ← (μ.iid n).p.expect_const 0]
    refine ProbDist.expect_congr _ fun y => ?_
    simp only [mul_right_comm _ (v y), ProbDist.expect_mul_const]
    exact (congrArg (· * v y) (a p _ (h.firstBlock y))).trans (zero_mul _)
  rw [← (μ.iid m).p.expect_const 0]
  refine ProbDist.expect_congr _ fun x => ?_
  simp only [mul_assoc, ProbDist.expect_const_mul]
  exact (congrArg (u x * ·) (b p _ (h.lastBlock x))).trans (mul_zero _)

end Rati.Condensation.Law.Marginal
