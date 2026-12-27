/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedTags
import Rati.Condensation.RowDivisibility

/-!
# An arithmetic obstruction to free independent tags

Suppose all letter weights except one have a common divisor b
coprime to the remaining weight. Every centered integer score of
the tag at the constant word must be divisible by b^r.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E D : Type} [Fintype E] [Fintype D] {μ : Law E} {κ : Law D}
    {n r : ℕ} {d : (Fin n → E) → Fin n → D} {g : D → ℤ}
    {W : E → ℕ} {N b : ℕ} {a : E}

theorem tag_divides
    (h : Tuples (μ.iid n) (fun w i => (w i, d w i)) (μ.prod κ) id r)
    (i : Fin n) (m : ∀ x, (W x : ℝ) = N * μ.p x)
    (o : Nat.Coprime b (W a)) (v : ∀ x, x ≠ a → b ∣ W x)
    (c : κ.p.expect (fun j => (g j : ℝ)) = 0) :
    b^r ∣ (g (d (fun _ => a) i)).natAbs := by
  classical
  have e : (μ.prod κ).p.expect (fun z => if z.1 = a then (g z.2 : ℝ) else 0) = 0 := by
    rw [prod_expect,← μ.p.expect_const 0]
    apply ProbDist.expect_congr
    intro j
    by_cases x : j = a
    · simpa only [x,ite_true] using c
    simp [x,ProbDist.expect_const]
  have u := row_divides (j := Prod.fst) (t := Prod.snd) h i a (f := g) e m o v
  have w : update (fun _ : Fin n => a) i a = (fun _ => a) := update_eq_self i _
  rwa [w] at u

end Rati.Condensation.TwoReader.Experiment
