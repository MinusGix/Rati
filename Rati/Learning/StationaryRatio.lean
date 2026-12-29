/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel

/-!
# A channel preserving two laws preserves their likelihood ratio

If the channel can go from x to y, these states have the same
likelihood ratio. The expected squared change is zero. This also
applies to randomized encoders followed by randomized decoders.
-/

noncomputable section
namespace Rati.Learning.Channel
open ProbDist

variable {X Y R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Fintype X] [Fintype Y] {P Q : ProbDist X R}

/-- The squared change of a likelihood ratio vanishes under a kernel
fixing both laws. Only the reference law needs full support. -/
theorem stationary_ratio (T : Channel X X R) (hp : ∀ x, 0 < P x)
    (hP : P.bind T.kernel = P) (hQ : Q.bind T.kernel = Q)
    {x y : X} (hxy : 0 < T x y) : Q x / P x = Q y / P y := by
  let r (x : X) := Q x / P x
  have hr (i : X) : P i * r i = Q i := mul_div_cancel₀ _ (hp i).ne'
  have hm : P.expect (fun i => r i * (T i).expect r) =
      P.expect (fun i => (r i)^2) := by
    calc
      _ = Q.expect (fun i => (T i).expect r) := by
        unfold expect
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [← mul_assoc,hr]
      _ = Q.expect r := by rw [← expect_bind, hQ]
      _ = _ := by
        unfold expect
        refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only
        rw [sq, ← mul_assoc, hr]
  let cost (i j : X) := (r i - r j)^2
  have hz : P.expect (fun i => (T i).expect (fun j => cost i j)) = 0 := by
    have he (i j : X) : cost i j = (r i)^2 + (r j)^2 + (-2)*(r i * r j) := by
      unfold cost
      ring
    simp_rw [he,expect_add,expect_const,expect_const_mul]
    rw [hm,← expect_bind,hP]
    ring
  have nn (i : X) : 0 ≤ (T i).expect (cost i) :=
    Finset.sum_nonneg fun j _ => mul_nonneg ((T i).nonneg j) (sq_nonneg _)
  have ha := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => mul_nonneg (P.nonneg i) (nn i))).mp hz x (Finset.mem_univ _)
  have hb := (mul_eq_zero.mp ha).resolve_left (hp x).ne'
  have hc := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg ((T x).nonneg j) (sq_nonneg (r x - r j)))).mp hb y (Finset.mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hc).resolve_left hxy.ne'))

theorem shared_ratio (K : Channel X Y R) (D : Channel Y X R) (hp : ∀ x, 0 < P x)
    (hP : (P.bind K.kernel).bind D.kernel = P)
    (hQ : (Q.bind K.kernel).bind D.kernel = Q)
    {i j : X} {y : Y} (hi : 0 < K i y) (hj : 0 < K j y) :
    Q i / P i = Q j / P j := by
  rw [ProbDist.bind_assoc] at hP hQ
  obtain ⟨z,hz⟩ : ∃ z, 0 < D y z := by
    by_contra! h
    have h' := Finset.sum_nonpos (s:=Finset.univ) (fun z _ => h z)
    rw [(D y).sum_eq_one] at h'
    exact not_le.mpr zero_lt_one h'
  have he (x) (hx : 0 < K x y) : Q x / P x = Q z / P z := by
    apply stationary_ratio (D.comp K) hp hP hQ
    rw [comp_apply]
    exact (mul_pos hx hz).trans_le (Finset.single_le_sum (f:=fun t => K x t * D t z)
      (fun t _ => mul_nonneg ((K x).nonneg t) ((D t).nonneg z)) (Finset.mem_univ y))
  exact (he i hi).trans (he j hj).symm

end Rati.Learning.Channel
