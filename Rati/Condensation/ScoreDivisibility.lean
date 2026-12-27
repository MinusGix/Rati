/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformSampler

/-!
# Integer scores of a finite word

If all letter weights but one have a common factor b coprime
to the remaining weight, every integer score orthogonal to
tests on fewer than r letters has a multiple of b^r as its
value at the exceptional constant word.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Rati.Learning

variable {E : Type} [Fintype E] {μ : Law E} {n r : ℕ}
    {W : E → ℕ} {N b : ℕ} {a : E}

theorem word_denominator {D : Type} (x : (Fin n → E) → D)
    (m : ∀ y, (W y : ℝ) = N * μ.p y) : HasDenominator (N ^ n) ((μ.iid n).mass x) := by
  classical
  intro d
  refine ⟨∑ w : Fin n → E, if x w = d then ∏ j, W (w j) else 0,?_⟩
  push_cast
  simp only [m,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mass,iid_apply,Finset.mul_sum,mul_ite,mul_zero]

variable {s : (Fin n → E) → ℤ}

private theorem weighted_zero
    (h : ∀ A : Finset (Fin n), A.card < r → ∀ u : E → ℤ,
      (μ.iid n).p.expect (fun w => (s w : ℝ) * ∏ j ∈ A, (u (w j) : ℝ)) = 0)
    {A : Finset (Fin n)} (l : A.card < r) (u : E → ℤ)
    (m : ∀ x, (W x : ℝ) = N * μ.p x) :
    ∑ w : Fin n → E, (∏ j, (W (w j) : ℤ)) * (s w * ∏ j ∈ A, u (w j)) = 0 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  simp only [m,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    mul_assoc,← Finset.mul_sum]
  have e := h A l u
  rw [ProbDist.expect] at e
  simp only [iid_apply] at e
  rw [e,mul_zero]

/-- Expand the test of the all-a word. Low degrees vanish by
orthogonality. High degrees pick up a factor of b at every
position where a different letter is required. -/
theorem score_divides
    (h : ∀ A : Finset (Fin n), A.card < r → ∀ u : E → ℤ,
      (μ.iid n).p.expect (fun w => (s w : ℝ) * ∏ j ∈ A, (u (w j) : ℝ)) = 0)
    (m : ∀ x, (W x : ℝ) = N * μ.p x)
    (o : Nat.Coprime b (W a)) (v : ∀ x, x ≠ a → b ∣ W x) :
    b^r ∣ (s (fun _ => a)).natAbs := by
  classical
  rw [← Int.natCast_dvd]
  apply (o.pow r n).isCoprime.dvd_of_dvd_mul_left
  let u := fun x => if x = a then (0:ℤ) else -1
  let f := fun w : Fin n → E => (∏ j, (W (w j) : ℤ)) * s w
  have e : (↑(W a ^ n) : ℤ) * s (fun _ => a) =
      ∑ w : Fin n → E, f w * ∏ j, (1 + u (w j)) := by
    rw [Finset.sum_eq_single (fun _ => a)]
    · simp [f,u]
    · intro w _ ne
      obtain ⟨j,b⟩ := Function.ne_iff.mp ne
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [u,b]),mul_zero]
    simp
  rw [e]
  simp_rw [Finset.prod_one_add,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.dvd_sum fun A _ => ?_
  rcases lt_or_ge A.card r with l|l
  · simp only [f,mul_assoc]
    rw [weighted_zero h l u m]
    exact dvd_zero _
  refine Finset.dvd_sum fun w _ => ?_
  by_cases a' : ∃ j ∈ A, w j = a
  · obtain ⟨j,b,e⟩ := a'
    rw [Finset.prod_eq_zero b (by simp [u,e]),mul_zero]
    exact dvd_zero _
  push Not at a'
  have y : b ^ A.card ∣ ∏ j ∈ A, W (w j) := by
    simpa only [Finset.prod_const] using
      Finset.prod_dvd_prod_of_dvd (fun _ => b) (fun j => W (w j)) (fun j e => v _ (a' j e))
  have x := ((pow_dvd_pow b l).trans y).trans
    (Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ A))
  apply dvd_mul_of_dvd_left
  unfold f
  apply dvd_mul_of_dvd_left
  exact_mod_cast x

end Rati.Condensation.Law.Marginal
