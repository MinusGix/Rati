/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ProductMoments
import Rati.Condensation.AcceptMoments

/-!
# Removing an exceptional set from a previously adjusted law

A density a has all prescribed local moments. Remove the exceptional
set and increase the other weights by at most a small absolute allowance.
After reserving half the mass the new remainder can be treated in the
same way.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {n r : ℕ} {E : Type} [Fintype E] {p : Fin n → Law E}
    {C U : ℝ} {a bad : (Fin n → E) → ℝ}

def allowance (U : ℝ) := 1 / (8 * U)

def floorMass (U : ℝ) := 1/2 + 1 / (2 * U)

/-- Density over the ideal product, with the same tested marginals. -/
structure Remainder (p : Fin n → Law E) (r : ℕ) (U : ℝ) (a : (Fin n → E) → ℝ) : Prop where
  mem : ∀ x, a x ∈ Icc (floorMass U) U
  moments : Agree r (fun x => (tensor p).p x * a x) (tensor p).p.prob

theorem Remainder.one (p : Fin n → Law E) (r : ℕ) : Remainder p r 1 (fun _ => 1) :=
  ⟨fun _ => by norm_num [floorMass],fun _ _ _ _ => by simp⟩

theorem allowance_spec (h : 1 ≤ U) :
    0 < allowance U ∧ allowance U ≤ 1/2 ∧
    1/2 ≤ floorMass U ∧ floorMass (4 * U) + 2 * allowance U ≤ floorMass U := by
  have t : 0 < U := zero_lt_one.trans_le h
  unfold allowance floorMass
  refine ⟨by positivity,(div_le_iff₀ (by positivity)).mpr (by linarith only [h]),
    le_add_of_nonneg_right (by positivity),?_⟩
  field_simp
  linarith

def tolerance (U : ℝ) := allowance U / (2 * U)

theorem Remainder.integrate (w : Remainder p r U a) {f : (Fin n → E) → ℝ} (d : Degree r f) :
    (tensor p).p.expect (fun x => a x * f x) = (tensor p).p.expect f := by
  simpa only [ProbDist.expect,mul_assoc] using w.moments.degree d

private theorem adjust_score (w : Remainder p r U a) (h : 1 ≤ U)
    (b : ∀ x, bad x ∈ Icc (0 : ℝ) 1)
    {f : (Fin n → E) → ℝ} (d : Degree r f)
    (l : (tensor p).p.expect (fun x => bad x * |f x|) ≤
      tolerance U * (tensor p).p.expect (fun x => |f x|)) :
    (tensor p).p.expect f ≤ (tensor p).p.expect (fun x =>
      (a x + allowance U) * (1 - bad x) * max (f x) 0) := by
  obtain ⟨c,e,j,_⟩ := allowance_spec h
  have z : 0 < U := zero_lt_one.trans_le h
  have v (x) : a x * f x + allowance U * |f x| ≤
      (a x + allowance U) * (1 - bad x) * max (f x) 0 + 2 * U * (bad x * |f x|) := by
    obtain ⟨u,y⟩ := w.mem x
    rcases le_total 0 (f x) with m|m
    · rw [max_eq_left m,abs_of_nonneg m]
      linarith only [mul_le_mul_of_nonneg_right (show a x + allowance U ≤ 2*U by
        linarith only [h,y,e]) (mul_nonneg (b x).1 m)]
    rw [max_eq_right m,abs_of_nonpos m]
    linarith only [mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr (e.trans (j.trans u))) m,
      mul_nonneg z.le (mul_nonneg (b x).1 (neg_nonneg.mpr m))]
  have q := (tensor p).p.expect_mono v
  rw [ProbDist.expect_add,ProbDist.expect_add,ProbDist.expect_const_mul,
    ProbDist.expect_const_mul,w.integrate d] at q
  have m := mul_le_mul_of_nonneg_left l (show 0 ≤ 2 * U by positivity)
  rw [← mul_assoc,tolerance,mul_div_cancel₀ _ (by positivity)] at m
  exact le_of_add_le_add_right (q.trans (add_le_add le_rfl m))

theorem Remainder.adjust (w : Remainder p r U a) (h : 1 ≤ U)
    (c : 0 ≤ C) (y : ∀ i x, 1 ≤ C * (p i).p x) (b : ∀ x, bad x ∈ Icc (0 : ℝ) 1)
    (l : (tensor p).p.expect bad ≤ (tolerance U / spreadFactor C ^ r) ^ 2) :
    ∃ q : (Fin n → E) → ℝ, (∀ x, q x ∈ Icc 0 ((a x + allowance U) * (1 - bad x))) ∧
      Agree r (fun x => (tensor p).p x * q x) (tensor p).p.prob := by
  have t : 0 < U := zero_lt_one.trans_le h
  have g (x) : 0 ≤ (a x + allowance U) * (1 - bad x) :=
    mul_nonneg (add_nonneg (le_trans (by unfold floorMass; positivity) (w.mem x).1)
      (allowance_spec h).1.le) (sub_nonneg.mpr (b x).2)
  have v (z : Queries E n r → ℝ) : Degree r (fun x => ∑ i, test i x * z i) :=
    Degree.sum Finset.univ fun i _ => .term ((view_card (positions i.1)).trans
      (min_le_right n r)) ((test_uses i).comp (· * z i))
  have u : 0 ≤ tolerance U := div_nonneg (allowance_spec h).1.le (by positivity)
  obtain ⟨q,m,e⟩ := accept (tensor p).p (test (r := r)) _ g 1 fun z =>
    (one_mul _).trans_le (adjust_score w h b (v z) ((v z).exception c y b u l))
  refine ⟨q,m,Agree.of_tests fun i => ?_⟩
  simpa only [ProbDist.expect,one_mul,mul_assoc] using e i

end Rati.Condensation.Law.Marginal
