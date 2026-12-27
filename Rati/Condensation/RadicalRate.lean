/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalSampling
import Rati.Condensation.RationalPowerRows

/-!
# All free orders imply a positive fraction at any bias with a rational power

No rationality or algebraicity is imposed on the channel entries.
For p^d = 1/2, the surviving value ring is determined by the odd
part of d. This now decides the linear rate as well.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {a b d : ℕ}

theorem half_fraction_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (o : Odd b) (h : σ.p true ^ (b * 2 ^ a) = 1 / 2) :
    FreeFraction (ExactCode μ x K) ↔
      directPrice μ x K = 0 ∧ ∀ e y, Value (σ.p true ^ b) (K e y) := by
  refine ⟨fun v => (half_rows_iff u read common o h).mp v.orders,?_⟩
  rintro ⟨v,w⟩
  obtain ⟨τ,f,g,e⟩ := power_draw σ o.pos
  rw [pow_mul,← e] at h
  rw [← e] at w
  exact radical_sampling u read common v h g o.pos w

theorem half_exponent {p : ℝ} (v : p ^ (minpoly ℚ p).natDegree = 1 / 2) :
    ∃ a b : ℕ, Odd b ∧ p ^ (b * 2 ^ a) = 1 / 2 := by
  have z : (minpoly ℚ p).natDegree ≠ 0 := by
    intro e
    rw [e,pow_zero] at v
    norm_num at v
  obtain ⟨a,b,o,k⟩ := Nat.exists_eq_two_pow_mul_odd z
  rw [Nat.mul_comm] at k
  rw [k] at v
  exact ⟨a,b,o,v⟩

theorem rational_power_fraction_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q) :
    FreeFraction (ExactCode μ x K) ↔ FreeOrders (ExactCode μ x K) := by
  refine ⟨FreeFraction.orders, fun s => ?_⟩
  by_cases w : ExactCode μ x K 1 1 0
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => w.one_full _ _⟩
  have v := s.half u read common w l h
  obtain ⟨a,b,o,v⟩ := half_exponent v
  exact (half_fraction_iff u read common o v).mpr ((half_rows_iff u read common o v).mp s)

/-- The same arithmetic test classifies self-copying at a positive
fraction, even if the power representation is redundant. -/
theorem copy_power_fraction_iff (l : 0 < d) {q : ℚ} (h : σ.p true ^ d = q) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ k s : ℕ, d = 2 ^ k * s ∧ q = (1 / 2) ^ s :=
  (rational_power_fraction_iff σ.push_id (fun _ _ _ e => e) (both_info σ) l h).trans
    (rational_power_iff l h)

theorem copy_half_fraction_iff (l : 0 < d) (h : σ.p true ^ d = 1 / 2) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔ ∃ k : ℕ, d = 2 ^ k :=
  (rational_power_fraction_iff σ.push_id (fun _ _ _ e => e) (both_info σ) l
    (q := 1 / 2) (by simpa using h)).trans (half_orders_iff l h)

/-- A positive fraction for the first irrational example. -/
theorem square_fraction (h : σ.p true ^ 2 = 1 / 2) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) :=
  (copy_half_fraction_iff (by decide) h).mpr ⟨1,rfl⟩

end Rati.Condensation.TwoReader.Experiment
