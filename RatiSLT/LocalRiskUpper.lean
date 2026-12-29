/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalTestTail

/-! # A finite upper bound including the cost at the endpoint

The first term is the unit variance contribution and the
cost of shifting the switch. The remaining terms measure
tolerance, likelihood error, tails and endpoint mistakes.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

def upperError (K G m M d U : ℝ) :=
  4 * M * d + 4 * M ^ 2 * (windowError K G m M / d) +
    32 * (K + 3 * K ^ 2) / M ^ 2 + exp (U - m ^ 2 / 2)

theorem ScoreWindow.test_upper (h : ScoreWindow P Z K G m M)
    (hg : 6 * K * m ^ 2 ≤ G) (he : m = G * w + b) (hb : |b| ≤ M)
    (hd : 0 < d) (U : ℝ) :
    loss P (localTest P G m) (G ^ 2) U w ≤ (1 + b ^ 2) / 2 + upperError K G m M d U := by
  have hk := h.budget
  have hh := slab_window_upper (h.score.normalized hk h.info) h.continuous
    h.scale h.radius hb hd.le h.center h.end_le (by positivity : 0 ≤ 32 * (K + 3 * K ^ 2))
    (fun _ ht => h.local_upper he hb hd (abs_le.mpr ht))
    (fun _ ht ha => h.outer hg he hb ht ha)
  have hn := (mul_le_mul_of_nonneg_right (sub_le_self (exp U) zero_le_one)
    (miss_nonneg (P 0) (localTest P G m))).trans
      (mul_le_mul_of_nonneg_left (localTest_endpoint h.score.positive G m) (exp_pos U).le)
  rw [← exp_add, ← sub_eq_add_neg] at hn
  change _ + G ^ 2 * slab P (localTest P G m) w ≤ _
  unfold upperError
  linarith only [hh, hn]

theorem ScoreWindow.optimal_upper (h : ScoreWindow P Z K G m M)
    (hf : Optimal P f (G ^ 2) U w) (hg : 6 * K * m ^ 2 ≤ G)
    (he : m = G * w + b) (hb : |b| ≤ M) (hd : 0 < d) :
    loss P f (G ^ 2) U w ≤ (1 + b ^ 2) / 2 + upperError K G m M d U :=
  (hf _).trans (h.test_upper hg he hb hd U)

end Rati.SLT.Switch
