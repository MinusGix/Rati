/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.HistogramDeviation

/-!
# Three additive charges and their worst deviation

The two private charges and the joint charge omit the same
public entropy. On independent letters their maxima need not
add. The positive parts of three deviations suffice.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram
open Real Set Rati.Learning Law ProbDist

variable {E X B : Type} [Fintype E] (μ : Law E) (x : Bool → E → X) (s : E → B)

def side (i : Bool) (a : E) := μ.charge (x i) s a - surprise μ (x i) a

def both (a : E) := μ.charge (x false) s a + μ.charge (x true) s a - surprise μ (reports x) a

theorem side_bound (i : Bool) (a : E) : |side μ x s i a| ≤ 1 * (-log (μ.p a)) := by
  have u := charge_bounds μ (x i) s a
  have v := surprise_bounds μ (x i) a
  rw [side,abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2]

theorem both_bound (a : E) : |both μ x s a| ≤ 2 * (-log (μ.p a)) := by
  have u := charge_bounds μ (x false) s a
  have v := charge_bounds μ (x true) s a
  have t := surprise_bounds μ (reports x) a
  rw [both,abs_le]
  constructor <;> linarith only [u.1,u.2,v.1,v.2,t.1,t.2]

theorem means :
    μ.p.expect (side μ x s false) ≤ tension μ x s - commonRate μ x s ∧
    μ.p.expect (side μ x s true) ≤ tension μ x s - commonRate μ x s ∧
    μ.p.expect (both μ x s) ≤ tension μ x s - commonRate μ x s := by
  obtain ⟨a,b,c⟩ := (tension_le_iff μ x s).mp le_rfl
  unfold side both
  simp only [expect_sub,expect_add,expect_charge,average_surprise]
  exact ⟨by linarith only [a],by linarith only [b],by linarith only [c]⟩

theorem max_charge (f g h : E → ℝ) {v : ℝ} (base : μ.p.expect f ≤ v ∧
    μ.p.expect g ≤ v ∧ μ.p.expect h ≤ v) (n : ℕ) (w : Fin n → E) :
    max (max (∑ i, f (w i)) (∑ i, g (w i))) (∑ i, h (w i)) ≤
      n*v + over μ f n w + over μ g n w + over μ h n w := by
  have step (a : E → ℝ) (k : μ.p.expect a ≤ v) :
      (∑ i, a (w i)) ≤ n*v + over μ a n w ∧ 0 ≤ over μ a n w := by
    rw [over]
    refine ⟨?_,le_max_right _ _⟩
    rw [add_comm,← sub_le_iff_le_add]
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg _)) _).trans
      (le_max_left _ _)
  obtain ⟨lf,pf⟩ := step _ base.1
  obtain ⟨lg,pg⟩ := step _ base.2.1
  obtain ⟨lh,ph⟩ := step _ base.2.2
  rw [max_le_iff,max_le_iff]
  exact ⟨⟨by linarith only [lf,pg,ph],by linarith only [lg,pf,ph]⟩,
    by linarith only [lh,pf,pg]⟩

theorem mean_max (n : ℕ) :
    (μ.iid n).p.expect (fun w => max (max (∑ i, side μ x s false (w i))
      (∑ i, side μ x s true (w i))) (∑ i, both μ x s (w i))) ≤
      n * (tension μ x s - commonRate μ x s) + 2 * √(n * (Fintype.card E:ℝ)) := by
  refine ((μ.iid n).p.expect_mono (max_charge μ _ _ _ (means μ x s) n)).trans ?_
  rw [expect_add,expect_add,expect_add,expect_const]
  have row (i) := deviation μ _ (by norm_num) (side_bound μ x s i) n
  linarith only [row false,row true,deviation μ _ (by norm_num) (both_bound μ x s) n]

end Rati.Condensation.TwoReader.Histogram
