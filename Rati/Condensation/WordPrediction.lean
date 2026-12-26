/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BlockPinning
import Rati.Condensation.ReferenceEntropy
import Rati.Condensation.Translation
import Rati.Condensation.BinaryRecord

/-!
# Conditional entropy controls prediction from the entire word label
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

variable {E B : Type} [Fintype E] {k : ℕ} (μ : Law E)

/-- One unit per incorrect prediction. -/
def miss (x y : Bool) : ℝ := if x = y then 0 else 1

/-- Expected number of incorrect positions, before dividing by length. -/
def mistakes (x : E → Fin k → Bool) (s : E → B) (d : B → Fin k → Bool) :=
  μ.p.expect (fun w => ∑ j, miss (x w j) (d (s w) j))

theorem mistakes_sum (x : E → Fin k → Bool) (s : E → B) (d : B → Fin k → Bool) :
    μ.mistakes x s d = ∑ j, μ.error (fun w => x w j) s (fun b => d b j) := by
  unfold mistakes ProbDist.expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : x w j = d (s w) j <;> simp [miss,h]

/-- A tangent form of the binary word error bound. It applies to
decoders using the entire shared label at each position. -/
theorem word_prediction (x : E → Fin k → Bool) (s : E → B) (d : B → Fin k → Bool)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    μ.given x s ≤ k * binEntropy p +
      (log (1-p) - log p) * (μ.mistakes x s d - k*p) := by
  let bad (w : E) (i : Fin k) := xor (x w i) (d (s w) i)
  have same : μ.given x s = μ.given bad s := by
    rw [given,given]
    apply congrArg (· - _)
    apply μ.H_congr
    intro a b
    rw [Prod.mk.injEq,Prod.mk.injEq]
    by_cases h : s a = s b
    · simp [h,bad,funext_iff]
    simp [h]
  let coin := TwoReader.toss p hp
  have charge (a : E) (j : Fin k) :
      -log (coin.p (bad a j)) = -log (1-p) +
        (log (1-p)-log p)*miss (x a j) (d (s a) j) := by
    cases hx : x a j <;> cases hd : d (s a) j <;>
      simp [coin,TwoReader.toss,bad,hx,hd,miss] <;> ring
  have line (a : E) :
      -log ((coin.iid k).p (bad a)) = k * (-log (1-p)) +
        (log (1-p)-log p) * ∑ j, miss (x a j) (d (s a) j) := by
    rw [iid_apply,Real.log_prod (fun _ _ => (coin.pos _).ne'),← Finset.sum_neg_distrib]
    simp_rw [charge]
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.mul_sum]
    simp
  have bound := (μ.reference_entropy bad (coin.iid k).p (coin.iid k).p.nonneg
    (fun _ => (coin.iid k).pos _) (coin.iid k).p.sum_eq_one.le).1
  rw [same]
  refine ((μ.given_le_H _ _).trans bound).trans_eq ?_
  simp_rw [line]
  rw [ProbDist.expect_add,ProbDist.expect_const,ProbDist.expect_const_mul,mistakes,binEntropy,
    log_inv,log_inv]
  ring

end Rati.Condensation.Law
