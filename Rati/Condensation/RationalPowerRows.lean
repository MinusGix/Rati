/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalRows

/-!
# All repeatable experiments when a power of the bias is rational
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r a b d : ℕ} {q : ℝ}

/-- The existence of any repeatable channel beyond a free full
letter forces the field-degree power to be exactly half. -/
theorem FreeOrders.half (s : FreeOrders (ExactCode μ x K))
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (no : ¬ ExactCode μ x K 1 1 0) (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q) :
    σ.p true ^ (minpoly ℚ (σ.p true)).natDegree = 1 / 2 := by
  obtain ⟨Q,i,z,r,t⟩ := s.endpoints u read common no
  exact power_half i z r t (σ.pos _).le l h

/-- Complete repeatability test for all finite labels when any positive
power of the shared bias is rational. No reduction hypothesis on d. -/
theorem rational_power_rows_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q) :
    FreeOrders (ExactCode μ x K) ↔ ExactCode μ x K 1 1 0 ∨
      (directPrice μ x K = 0 ∧ ∃ a b s : ℕ, Odd b ∧ d = b * 2 ^ a * s ∧
        q = (1 / 2) ^ s ∧ ∀ e y, Value (σ.p true ^ b) (K e y)) := by
  constructor
  · intro v
    by_cases w : ExactCode μ x K 1 1 0
    · exact Or.inl w
    have y := v.half u read common w l h
    have t : IsAlgebraic ℚ (σ.p true) :=
      ⟨Polynomial.X ^ d - C q,(monic_X_pow_sub_C q l.ne').ne_zero, by
        rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]; exact h⟩
    obtain ⟨a,b,o,f⟩ := Nat.exists_eq_two_pow_mul_odd (minpoly.natDegree_pos t.isIntegral).ne'
    rw [Nat.mul_comm] at f
    obtain ⟨s,c⟩ := degree_dvd (a := 1 / 2) (σ.pos true) (by simpa using y) h
    rw [f] at y c
    refine Or.inr ⟨v.direct,a,b,s,o,c,?_,((half_rows_iff u read common o y).mp v).2⟩
    rw [c,pow_mul,y] at h
    apply (algebraMap ℚ ℝ).injective
    rw [map_pow,map_div₀,map_one,map_ofNat]
    exact h.symm
  rintro (v | ⟨v,a,b,s,o,rfl,rfl,p⟩)
  · exact fun r => ⟨1,r+1,zero_lt_one,Nat.lt_succ_self _,v.one_full _ _⟩
  have c : 0 < s := Nat.pos_of_ne_zero (by intro r; simp [r] at l)
  have y : (σ.p true ^ (b * 2 ^ a)) ^ s = (1/2 : ℝ)^s := by
    rw [← pow_mul,h]
    change algebraMap ℚ ℝ ((1 / 2) ^ s) = _
    rw [map_pow,map_div₀,map_one,map_ofNat]
  exact (half_rows_iff u read common o ((pow_left_inj₀
    (pow_nonneg (σ.pos true).le _) (by norm_num) c.ne').mp y)).mpr ⟨v,p⟩

end Rati.Condensation.TwoReader.Experiment
