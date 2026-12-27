/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.AcceptMoments
import Rati.Condensation.LowDegreeTests
import Rati.Condensation.MarginalTests

/-!
# Discarding a rare event without biasing any small marginal

A small part of the good event is set aside as well. It will
allow a later correction in either direction.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E}
    {C η : ℝ} {bad : (Fin n → E) → ℝ}

private theorem trim_score (e : η ∈ Ioc (0 : ℝ) (1 / 2))
    (b : ∀ x, bad x ∈ Icc (0 : ℝ) 1)
    (l : (tensor p).p.expect bad * degreeCost r n C ≤ η / 2)
    {f : (Fin n → E) → ℝ}
    (k : ∀ x, |f x| ≤ degreeCost r n C * (tensor p).p.expect (fun x => |f x|)) :
    (1 - η) * (tensor p).p.expect f ≤
      (tensor p).p.expect (fun x => (1 - η / 2) * (1 - bad x) * max (f x) 0) := by
  let q := (tensor p).p
  let M := q.expect (fun x => |f x|)
  have m : 0 ≤ M := Finset.sum_nonneg fun x _ => mul_nonneg (q.nonneg x) (abs_nonneg _)
  have s (x) : (1 - η) * f x + η / 2 * |f x| ≤
      (1 - η / 2) * (1 - bad x) * max (f x) 0 + bad x * (degreeCost r n C * M) := by
    have u : (1 - η) * f x + η / 2 * |f x| ≤ (1 - η / 2) * max (f x) 0 := by
      rcases le_total 0 (f x) with a|a
      · rw [max_eq_left a,abs_of_nonneg a]; linarith
      rw [max_eq_right a,abs_of_nonpos a]
      nlinarith only [e.2,a]
    have v : (1 - η / 2) * max (f x) 0 ≤ degreeCost r n C * M :=
      (mul_le_of_le_one_left (le_max_right _ _) (by linarith only [e.1])).trans
        ((max_le (le_abs_self _) (abs_nonneg _)).trans (k x))
    exact u.trans (by linarith only [mul_le_mul_of_nonneg_left v (b x).1])
  have a := q.expect_mono s
  rw [ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_const_mul,ProbDist.expect_mul_const,← mul_assoc (q.expect bad)] at a
  exact le_of_add_le_add_right (a.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right l m)))

theorem balanced (c : 0 ≤ C) (h : ∀ i x, 1 ≤ C * (p i).p x)
    (e : η ∈ Ioc (0 : ℝ) (1 / 2)) (b : ∀ x, bad x ∈ Icc (0 : ℝ) 1)
    (l : (tensor p).p.expect bad * degreeCost r n C ≤ η / 2) :
    ∃ a : (Fin n → E) → ℝ, (∀ x, a x ∈ Icc 0 ((1 - η / 2) * (1 - bad x))) ∧
      Agree r (fun x => (tensor p).p x * a x) (fun x => (1 - η) * (tensor p).p x) := by
  have g (x) : 0 ≤ (1 - η / 2) * (1 - bad x) :=
    mul_nonneg (by linarith only [e.2]) (sub_nonneg.mpr (b x).2)
  have a (w : Queries E n r → ℝ) : Degree r (fun x => ∑ i, test i x * w i) := by
    apply Degree.sum Finset.univ (u := fun i x => test i x * w i)
    exact fun i _ => .term ((view_card (positions i.1)).trans (min_le_right n r))
      ((test_uses i).comp (· * w i))
  obtain ⟨k,t,v⟩ := accept (tensor p).p test _ g (1 - η)
    (fun w => trim_score e b l ((a w).bound c h))
  refine ⟨k,t,Agree.of_tests fun i => ?_⟩
  simpa only [ProbDist.expect,Finset.mul_sum,mul_assoc] using v i

end Rati.Condensation.Law.Marginal
