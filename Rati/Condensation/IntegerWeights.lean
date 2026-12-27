/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformSampler

/-!
# Integer combinations of powers of a finite family

If no prime divides all the weights, every common power of
them spans the integers. One step of division only needs small
nonnegative coefficients, independently of the exponent.
-/

noncomputable section
namespace Rati.Condensation.Law.Allocation
open Function

variable {I : Type} [Fintype I] {v : I → ℕ} {M k : ℕ}

/-- No prime divides every entry. -/
def Primitive {I : Type} (v : I → ℕ) :=
  ∀ p : ℕ, p.Prime → ∃ i, ¬ p ∣ v i

theorem Primitive.combine (h : Primitive v) (k : ℕ) :
    ∃ b : I → ℤ, ∑ i, (v i : ℤ) ^ k * b i = 1 := by
  let f := fun i => (v i : ℤ) ^ k
  let g := Finset.univ.gcd f
  have z : g.natAbs = 1 := by
    by_contra l
    obtain ⟨p,o,t⟩ := Nat.exists_prime_and_dvd l
    obtain ⟨i,a⟩ := h p o
    have d : (p : ℤ) ∣ f i := (Int.natCast_dvd.mpr t).trans (Finset.gcd_dvd (Finset.mem_univ i))
    unfold f at d
    exact a (o.dvd_of_dvd_pow (n := k) (by exact_mod_cast d))
  obtain ⟨b,e⟩ := Finset.gcd_eq_sum_mul Finset.univ f
  change g = ∑ i, f i * b i at e
  rcases Int.natAbs_eq_iff.mp z with q|q
  · exact ⟨b,e.symm.trans q⟩
  refine ⟨fun i => -b i,?_⟩
  simp only [mul_neg,Finset.sum_neg_distrib]
  change -(∑ i, f i * b i) = 1
  rw [← e,q]
  norm_num

theorem Primitive.digit (h : Primitive v) (k : ℕ) {m : ℤ} (p : 0 < m) (x : ℤ) :
    ∃ (d : I → ℤ) (y : ℤ), (∀ i, |d i| ≤ m) ∧
      x = m * y + ∑ i, (v i : ℤ) ^ k * d i := by
  obtain ⟨b,e⟩ := h.combine k
  refine ⟨fun i => (b i*x) % m,∑ i, (v i : ℤ)^k * (b i*x / m),fun i => ?_,?_⟩
  · rw [abs_of_nonneg (Int.emod_nonneg _ p.ne')]
    exact (Int.emod_lt_of_pos _ p).le
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  calc
    _ = (∑ i, (v i : ℤ) ^ k * b i) * x := by rw [e,one_mul]
    _ = _ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      have a := Int.emod_add_mul_ediv (b i*x) m
      rw [mul_assoc]
      conv_lhs => rw [← a]
      ring

/-- Each integer in the specified interval has a signed
representation using at most B copies of each weight. -/
def Represents (w : I → ℤ) (B : ℕ) (R : ℤ) :=
  ∀ x : ℤ, |x| ≤ R → ∃ c : I → ℤ, (∀ i, |c i| ≤ B) ∧ ∑ i, w i * c i = x

end Rati.Condensation.Law.Allocation
