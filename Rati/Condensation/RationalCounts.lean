/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.WeightTest
import Rati.Condensation.RationalLaw

/-!
# Least common denominators and reduced integer weights
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Allocation
variable {E : Type} [Fintype E] {μ : Law E} {N : ℕ}

/-- Clear all denominators after normalizing the table. -/
def commonDen (p : E → ℚ) := Finset.univ.lcm (fun i => (p i).den)

def integerMass (p : E → ℚ) (i : E) := commonDen p / (p i).den * (p i).num.natAbs

theorem commonDen_pos (p : E → ℚ) : 0 < commonDen p := by
  by_contra! r
  obtain ⟨i,_,e⟩ := Finset.lcm_eq_zero_iff.mp (Nat.eq_zero_of_le_zero r)
  exact (p i).den_pos.ne' e

private theorem clear_rat {q : ℚ} (h : 0 ≤ q) {k : ℕ} :
    (k : ℝ) = N * (q : ℝ) ↔ k * q.den = N * q.num.natAbs := by
  have t : (q.num.natAbs : ℝ) = q.num := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg (Rat.num_nonneg.mpr h)]
  rw [Rat.cast_def,← mul_div_assoc,eq_div_iff (by exact_mod_cast q.den_pos.ne' : (q.den:ℝ) ≠ 0),
    ← t]
  norm_cast

theorem integerMass_eq {p : E → ℚ} {f : E → ℝ} (h : ∀ i, 0 ≤ f i)
    (e : ∀ i, (p i : ℝ) = f i) (i : E) :
    (integerMass p i : ℝ) = commonDen p * f i := by
  have u : 0 ≤ p i := Rat.cast_nonneg (K := ℝ) |>.mp ((e i).symm ▸ h i)
  have v : (p i).den ∣ commonDen p := Finset.dvd_lcm (Finset.mem_univ i)
  rw [← e,clear_rat u,integerMass,mul_comm _ (p i).den,← mul_assoc,Nat.mul_div_cancel' v]

theorem commonDen_iff {p : E → ℚ} {f : E → ℝ} (h : ∀ i, 0 ≤ f i)
    (e : ∀ i, (p i : ℝ) = f i) :
    HasDenominator N f ↔ commonDen p ∣ N := by
  constructor
  · intro r
    apply Finset.lcm_dvd
    intro i _
    obtain ⟨k,a⟩ := r i
    have u : 0 ≤ p i := Rat.cast_nonneg (K := ℝ) |>.mp ((e i).symm ▸ h i)
    rw [← e,clear_rat u] at a
    exact (p i).reduced.symm.dvd_of_dvd_mul_right (a ▸ dvd_mul_left _ _)
  rintro ⟨m,rfl⟩ i
  refine ⟨integerMass p i * m,?_⟩
  rw [Nat.cast_mul,Nat.cast_mul,integerMass_eq h e,mul_right_comm]

theorem integerMass_primitive {p : E → ℚ} (e : ∀ i, (p i : ℝ) = μ.p i) :
    Primitive (integerMass p) :=
  primitive_of_minimal (integerMass_eq μ.p.nonneg e) (commonDen_pos p)
    (fun _ b a => Nat.le_of_dvd b ((commonDen_iff μ.p.nonneg e).mp a))

theorem Rational.weights {μ : Law E} (h : μ.Rational) :
    ∃ (N : ℕ) (W : E → ℕ), 0 < N ∧ (∀ i, (W i : ℝ) = N * μ.p i) ∧ Primitive W := by
  choose p e using h
  exact ⟨_,_,commonDen_pos p,integerMass_eq μ.p.nonneg e,integerMass_primitive e⟩

end Rati.Condensation.Law
