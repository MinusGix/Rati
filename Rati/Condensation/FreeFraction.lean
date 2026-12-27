/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SharedZero
import Rati.Condensation.PositiveOrder

/-!
# Separating the literal and limiting tests at zero
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Filter
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E}
    {x : Bool → E → X} {K : Channel E D ℝ}

theorem FreeFraction.fixed (p : FreeFraction (ExactCode μ x K)) :
    FixedFraction (ExactCode μ x K) (singleRate μ x) := by
  obtain ⟨L,l,g⟩ := p
  refine ⟨(L : ℝ)⁻¹,by positivity,fun ε b => ?_⟩
  filter_upwards [eventually_ge_atTop L] with n h
  intro r k
  have a := add_nonneg (singleRate_nonneg μ x) b.le
  by_cases j : r = 0
  · exact (g n 1 le_rfl (by simpa using h)).mono a (by omega)
  have w := (le_inv_mul_iff₀ (Nat.cast_pos.mpr l : (0 : ℝ) < L)).mp k
  exact (g n r (by omega) (by exact_mod_cast w)).mono a le_rfl

/-- If nothing is shared, even one affordable fraction
requires a constant label. A constant label is free. -/
theorem fixed_free_or_shared :
    FixedFraction (ExactCode μ x K) (singleRate μ x) ↔
      FreeFraction (ExactCode μ x K) ∨ (directPrice μ x K = 0 ∧ info μ x ≠ 0) := by
  constructor
  · intro a
    obtain ⟨d,h⟩ := fraction_iff.mp a
    by_cases b : info μ x = 0
    · left
      obtain ⟨G,_,ρ,p,t,u,rfl⟩ := μ.realize_channel K
      have k := h b
      rw [label_entropy] at k
      rw [direct_observe,price,sub_eq_zero] at d
      exact ⟨1,zero_lt_one,fun n r _ _ => (exact_product x u t n r).mono
        (d.trans_le ((ρ.given_le_H _ _).trans_eq k)) le_rfl⟩
    exact Or.inr ⟨d,b⟩
  rintro (a|⟨d,n⟩)
  · exact a.fixed
  exact fraction_iff.mpr ⟨d,fun e => (n e).elim⟩

end Rati.Condensation.TwoReader.Experiment
