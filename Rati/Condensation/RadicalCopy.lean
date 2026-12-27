/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitCompatibility
import Rati.Condensation.BitRationalPower
import Rati.Condensation.RadicalCompare

/-!
# Complete copying criterion when a positive power of the bias is rational
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {σ τ : Law Bool} {d M k : ℕ}

theorem radical_root (p : M.Prime) (e : σ.p true ^ d = 1 / M) :
    aeval (σ.p true) (radical M d) = 0 := by
  have z : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr p.ne_zero
  simp [radical,e,z]

theorem radical_orders_iff (p : M.Prime) (l : 0 < d) (e : σ.p true ^ d = 1 / M) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      M = 2 ∧ ∃ k : ℕ, d = 2 ^ k :=
  (bit_irreducible_iff (radical_irreducible p l) (radical_root p e)).trans
    (radical_passes p l)

theorem half_orders_iff (l : 0 < d) (e : σ.p true ^ d = 1 / 2) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ k : ℕ, d = 2 ^ k :=
  (radical_orders_iff Nat.prime_two l (by simpa using e : σ.p true ^ d = 1 / (↑(2 : ℕ) : ℝ))).trans
    (and_iff_right rfl)

/-- No irreducibility hypothesis or reduced-radical convention
is needed. The exponent and rational value must match. -/
theorem rational_power_iff (l : 0 < d) {q : ℚ} (e : σ.p true ^ d = q) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) ↔
      ∃ k s : ℕ, d = 2 ^ k * s ∧ q = (1 / 2) ^ s := by
  constructor
  · intro h
    have a : IsAlgebraic ℚ (σ.p true) :=
      ⟨X ^ d - C q,(monic_X_pow_sub_C q l.ne').ne_zero,by
        rw [map_sub,map_pow,aeval_X,aeval_C,sub_eq_zero]; exact e⟩
    obtain ⟨Q,i,z,u⟩ := (bit_pair_iff σ).mp (copy_orders_iff.mp h)
    have p := power_half i z u.left u.right (σ.pos true).le l e
    obtain ⟨k,b⟩ := (half_orders_iff (minpoly.natDegree_pos a.isIntegral) p).mp h
    have r := degree_dvd (a := 1 / 2) (σ.pos true) (by simpa using p) e
    obtain ⟨s,t⟩ := r
    refine ⟨k,s,by rw [← b,t],?_⟩
    rw [t,pow_mul,p] at e
    apply (algebraMap ℚ ℝ).injective
    rw [map_pow,map_div₀,map_one,map_ofNat]
    exact e.symm
  rintro ⟨j,s,rfl,rfl⟩
  have v : 0 < s := Nat.pos_of_ne_zero (by intro h; simp [h] at l)
  have y : (σ.p true ^ (2 ^ j)) ^ s = (1/2 : ℝ)^s := by
    rw [← pow_mul,e]
    change algebraMap ℚ ℝ ((1 / 2) ^ s) = _
    rw [map_pow,map_div₀,map_one,map_ofNat]
  have g := (pow_left_inj₀ (pow_nonneg (σ.pos true).le _) (by norm_num) v.ne').mp y
  exact (half_orders_iff (by positivity) g).mpr ⟨j,rfl⟩

end Rati.Condensation.TwoReader.Experiment
