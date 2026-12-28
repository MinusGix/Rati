/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryCrossing

/-!
# A two-mixture maximal inequality

The geometric mean of two coherent weights is a supermartingale
weight. Its total mass at the start of a block is the unnormalized
Hellinger affinity. A positive test of the initial record can bound
this affinity by Cauchy–Schwarz. Only the test at the start and a
pathwise implication on the block are needed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory Set

variable {p q : Weight} {k m : ℕ} {c : ℝ}

def geometric (p q : Weight) (n : ℕ) (a : Row n) := Real.sqrt (p n a) * Real.sqrt (q n a)

theorem Coherent.geometric (hp : Coherent p) (hq : Coherent q) :
    SuperWeight (geometric p q) := by
  refine ⟨fun _ _ => by unfold BinaryEvidence.geometric; positivity, fun n a => ?_⟩
  apply le_of_sq_le_sq _ (by unfold BinaryEvidence.geometric; positivity)
  rw [← Fintype.sum_bool (fun b => BinaryEvidence.geometric p q (n+1) (follow a b))]
  unfold BinaryEvidence.geometric
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_
  simp only [Fintype.sum_bool, mul_pow, Real.sq_sqrt (hp.nonneg _ _),
    Real.sq_sqrt (hq.nonneg _ _), hp.split, hq.split]

theorem SuperWeight.div (hp : SuperWeight p) (hc : 0 < c) :
    SuperWeight (fun n a => p n a / c) := by
  refine ⟨fun n a => div_nonneg (hp.nonneg _ _) hc.le, fun n a => ?_⟩
  rw [← add_div]
  exact div_le_div_of_nonneg_right (hp.split n a) hc.le

theorem affinity_bound (hp : Coherent p) (hq : Coherent q) {s : Row k → ℝ} (hs : ∀ a, 0 < s a) :
    (∑ a, geometric p q k a) ^ 2 ≤
      (∑ a, p k a * s a) * (∑ a, q k a / s a) := by
  let f := fun a => Real.sqrt (p k a * s a)
  let g := fun a => Real.sqrt (q k a / s a)
  have he (a : Row k) : geometric p q k a = f a * g a := by
    unfold geometric f g
    rw [← Real.sqrt_mul (hp.nonneg _ _), ← Real.sqrt_mul (mul_nonneg (hp.nonneg _ _) (hs a).le)]
    congr 1
    have ht := hs a
    field_simp
  simp_rw [he]
  refine (Finset.sum_mul_sq_le_sq_mul_sq _ f g).trans_eq ?_
  have hf (a : Row k) : f a ^ 2 = p k a * s a :=
    Real.sq_sqrt (mul_nonneg (hp.nonneg _ _) (hs a).le)
  have hg (a : Row k) : g a ^ 2 = q k a / s a :=
    Real.sq_sqrt (div_nonneg (hq.nonneg _ _) (hs a).le)
  simp only [hf, hg]

theorem crossing_affinity {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℕ → Ω → Bool} {D : (j : ℕ) → ProbDist (Row j) ℝ} {E : Events}
    (hX : MeasurePreserving (history X m) P (D m).toPMF.toMeasure)
    (hd : Coherent (fun j a => D j a)) (hp : Coherent p) (hq : Coherent q) (hkm : k ≤ m)
    (hc : 0 < c) (he : ∀ n, k ≤ n → n ≤ m → ∀ a, E n a → (D n a * c) ^ 2 ≤ p n a * q n a)
    {s : Row k → ℝ} (hs : ∀ a, 0 < s a) :
    (P.real {ω | ∃ n ∈ Icc k m, E n (history X n ω)} * c) ^ 2 ≤
      (∑ a, p k a * s a) * (∑ a, q k a / s a) := by
  have ht := crossing_measure (E := E) hX hd ((hp.geometric hq).div hc) hkm
    (fun n hn hm a ha => by
      rw [le_div_iff₀ hc, geometric, ← Real.sqrt_mul (hp.nonneg _ _)]
      exact Real.le_sqrt_of_sq_le (he n hn hm a ha))
  rw [← Finset.sum_div, le_div_iff₀ hc] at ht
  exact (pow_le_pow_left₀ (mul_nonneg measureReal_nonneg hc.le) ht 2).trans
    (affinity_bound hp hq hs)

end Rati.SLT.BinaryEvidence
