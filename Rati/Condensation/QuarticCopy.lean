/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.QuarticBit
import Rati.Condensation.BitFraction
import Rati.Condensation.BitSeedLength

/-!
# A positive fraction of copies without a single nontrivial uniform draw

For this bias every event of rational probability in a finite
word has probability zero or one. Even a positive rational power
of the bias would violate this restriction.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Marginal
variable {σ : Law Bool} {q : ℚ} {n : ℕ}

theorem quartic_no_rat (z : aeval (σ.p true) quartic = 0)
    (h : (q : ℝ) ∈ Ioo (0 : ℝ) 1) : ¬ Value (σ.p true) q := by
  intro v
  obtain ⟨m,d⟩ := (value_rat_iff quartic_irreducible z quartic_passes.left q).mp v
  rw [quartic_base,one_pow] at d
  have t := (Rat.den_eq_one_iff q).mp (Nat.eq_one_of_dvd_one d)
  obtain ⟨a,b⟩ := h
  have l : 0 < q.num := by exact_mod_cast (t.symm ▸ (show 0 < q by exact_mod_cast a) :
    (0 : ℚ) < (q.num : ℚ))
  have r : q.num < 1 := by exact_mod_cast (t.symm ▸ (show q < 1 by exact_mod_cast b) :
    (q.num : ℚ) < 1)
  omega

/-- This applies to every event, even without an isolation requirement. -/
theorem quartic_no_event (z : aeval (σ.p true) quartic = 0)
    {D : Type} (f : (Fin n → Bool) → D) (d : D)
    (h : (q : ℝ) ∈ Ioo (0 : ℝ) 1) : (σ.iid n).mass f d ≠ q := by
  intro e
  exact quartic_no_rat z h (by rw [← e]; exact (mass_positive σ quartic f d).value)

theorem quartic_no_power (z : aeval (σ.p true) quartic = 0)
    (a : 0 < n) (q : ℚ) : σ.p true ^ n ≠ q := by
  intro e
  obtain ⟨u,v⟩ := bit_inside σ true
  apply quartic_no_rat (q := q) z
  · rw [← e]
    exact ⟨pow_pos u _,pow_lt_one₀ u.le v a.ne'⟩
  exact ⟨X ^ n,by rw [map_pow,aeval_X,e]⟩

theorem quartic_no_uniform (z : aeval (σ.p true) quartic = 0)
    (a : 1 < n) : ¬ σ.DrawsUniform n := by
  intro h
  have b : 0 < n := by omega
  obtain ⟨m,d⟩ := (base_power_iff quartic_passes.left (by rw [quartic_base]; decide) b).mp
    (h.den b quartic_irreducible z)
  rw [quartic_base,one_pow] at d
  exact a.ne (Nat.eq_one_of_dvd_one d).symm

theorem quartic_fraction (z : aeval (σ.p true) quartic = 0) :
    FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) :=
  (bit_fraction_iff σ.push_id (fun _ _ _ e => e) (both_info σ)).mpr
    ((bit_irreducible_iff quartic_irreducible z).mpr quartic_passes)

/-- The reverse of the cube-root separation. The witness has
irrational tags and works even with separate input and output tests. -/
theorem quartic_gap :
    ∃ σ : Law Bool, σ.p true ∈ Ioo (328 / 1000 : ℝ) (329 / 1000) ∧
      aeval (σ.p true) quartic = 0 ∧
      FreeFraction (ExactCode σ (fun _ => id) (withTag σ id σ)) ∧
      ShortSeeds σ σ ∧ ∀ n : ℕ, 1 < n → ¬ σ.DrawsUniform n := by
  have eval_at (p : ℝ) : aeval p quartic =
      1 + 13 * p - 90 * p ^ 2 + 150 * p ^ 3 - 75 * p ^ 4 := by
    simp only [quartic,map_sub,map_add,map_mul,map_pow,map_one,aeval_X,aeval_C]
    norm_num
  have c : Continuous (fun p : ℝ => aeval p quartic) := by
    simp_rw [eval_at]
    fun_prop
  obtain ⟨p,h,z⟩ := intermediate_value_Ioo' (by norm_num :
    (328 / 1000 : ℝ) ≤ 329 / 1000) c.continuousOn
    (show (0 : ℝ) ∈ Ioo (aeval (329 / 1000 : ℝ) quartic)
      (aeval (328 / 1000 : ℝ) quartic) by rw [eval_at,eval_at]; norm_num)
  have v : p ∈ Ioo (0 : ℝ) 1 :=
    ⟨lt_trans (by norm_num) h.1,lt_trans h.2 (by norm_num)⟩
  have w := quartic_fraction (σ := toss p v) z
  exact ⟨toss p v,h,z,w,bit_short_iff.mpr w.orders,fun _ => quartic_no_uniform z⟩

end Rati.Condensation.TwoReader.Experiment
