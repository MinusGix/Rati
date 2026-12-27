/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalCopy

/-!
# When one rule works for two radicals of one half
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {σ τ : Law Bool} {d M k : ℕ}

private theorem here (e : σ.p true ^ d = 1 / 2) :
    aeval (σ.p true) (radical 2 d) = 0 :=
  radical_root Nat.prime_two (by simpa using e)

private theorem separate (e : σ.p true ^ d = 1 / 2) :
    ¬ radical 2 d ∣ radical 2 (d * (k + 2)) := by
  intro h
  obtain ⟨R,b⟩ := h
  have z : aeval (σ.p true) (radical 2 (d * (k + 2))) = 0 := by
    rw [b,map_mul,here e,zero_mul]
  simp only [radical,map_sub,map_one,map_mul,aeval_C,map_pow,aeval_X,pow_mul,e] at z
  norm_num at z
  have s : (1/2 : ℝ) ^ (k + 2) < 1/2 := by
    simpa only [pow_one] using
      pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1/2) (by norm_num)
        (by omega : 1 < k + 2)
  linarith only [z,s]

/-- Among two reciprocal radicals with degrees in an integer
ratio above one, exactly the consecutive powers of two work together. -/
theorem shared_radicals (l : 0 < d) (e : σ.p true ^ d = 1 / 2)
    (v : τ.p true ^ (d * (k + 2)) = 1 / 2) :
    CommonPair {σ, τ} ↔ (∃ a : ℕ, d = 2 ^ a) ∧ k = 0 := by
  have m : 0 < d * (k + 2) := by positivity
  rw [two_bits_iff (radical_irreducible Nat.prime_two l)
    (radical_irreducible Nat.prime_two m) (here e) (here v) (separate e),
    radical_passes Nat.prime_two l,radical_passes Nat.prime_two m,radical_compatible l]
  refine ⟨fun h => ⟨h.1.2,h.2.2⟩,?_⟩
  rintro ⟨⟨a,rfl⟩,rfl⟩
  exact ⟨⟨rfl,a,rfl⟩,⟨rfl,a+1,(pow_succ _ _).symm⟩,rfl⟩

/-- Consecutive laws can share a rule but the endpoints cannot.
Thus compatibility of individual biases is not transitive. -/
theorem three_radicals {ρ : Law Bool}
    (a : σ.p true = 1 / 2) (b : τ.p true ^ 2 = 1 / 2) (c : ρ.p true ^ 4 = 1 / 2) :
    CommonPair {σ, τ} ∧ CommonPair {τ, ρ} ∧ ¬ CommonPair {σ, ρ} := by
  have h : σ.p true ^ 1 = 1 / 2 := by rwa [pow_one]
  exact ⟨(shared_radicals (k := 0) zero_lt_one h b).mpr ⟨⟨0,rfl⟩,rfl⟩,
    (shared_radicals (k := 0) (by decide) b c).mpr ⟨⟨1,rfl⟩,rfl⟩,
    fun w => (by decide : 2 ≠ 0) ((shared_radicals (k := 2) zero_lt_one h c).mp w).2⟩

end Rati.Condensation.TwoReader.Experiment
