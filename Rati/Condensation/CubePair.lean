/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RadicalRows
import Rati.Condensation.BitPairRows

/-!
# A sharp cutoff of two inspections at the cube root
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Polynomial BitPoly Filter
variable {σ τ : Law Bool} {n r : ℕ}

private theorem cubic_row (h : σ.p true ^ 3 = 1 / 2) (u : τ.p true = 3 * σ.p true - 2)
    (b : Bool) : FlatValue (radical 2 3) (σ.p true) (τ.p b) := by
  let F : ℤ[X] := 4 * X - 2 - 2 * X ^ 4
  have v : aeval (σ.p true) F = τ.p true := by
    simp only [F,map_sub,map_mul,map_ofNat,aeval_X,map_pow,u]
    rw [show (4 : ℕ) = 3 + 1 from rfl,pow_succ,h]
    ring
  have y : aeval (σ.p true) (derivative F) = 0 := by
    simp only [F,map_sub,derivative_mul,derivative_X,derivative_ofNat,derivative_X_pow,
      map_add,map_mul,map_zero,map_one,map_ofNat,map_natCast,map_pow,aeval_X]
    norm_num [h]
  apply FlatValue.of_unique (H := if b then F else 1 - F) _ _
    (τ.pos b).le (half_unique (by decide) h)
  · have t := τ.p.sum_eq_one
    rw [Fintype.sum_bool] at t
    cases b <;> simp [v]
    linarith only [t]
  cases b <;> simp [y]

private theorem no_triple (h : σ.p true ^ 3 = 1 / 2) (u : τ.p true = 3 * σ.p true - 2)
    (l : 0 < n) (s : Supplies σ τ n 3) : False := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨F,a,_⟩ := event_contact (s.isolated (r := 2) true)
  let P : ℤ[X] := monomial 1 3 + monomial 0 (-2)
  have v : aeval (σ.p true) P = τ.p true := by
    simp only [P,map_add,aeval_monomial,map_ofNat,map_neg,pow_zero,pow_one,u]
    ring
  have c : (2 : ℝ)^0 * aeval (1/2 : ℝ) (sectionPoly 3 1 P) = (↑(3 : ℤ) : ℝ) := by
    simp only [P,map_add,section_monomial]
    norm_num [aeval_monomial,map_ofNat]
  have b := a.residue (by decide) h (dvd_refl _) (by decide) v c
  exact (by decide : ¬ (3 : ℕ)^2 ∣ 1^2 * (3 : ℤ).natAbs) b

/-- A free pair need not give triples when copying a different law.
This is an exact cutoff for all sufficiently large lengths. -/
theorem cube_two (h : σ.p true ^ 3 = 1 / 2) (u : τ.p true = 3 * σ.p true - 2) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
      ExactCode σ (fun _ => id) (withTag σ id τ) n r 0 ↔ r ≤ 2 := by
  have z : aeval (σ.p true) (radical 2 3) = 0 :=
    radical_root Nat.prime_two (by simpa using h)
  have s := (bit_pair_tag_iff (radical_irreducible Nat.prime_two (by decide)) z
    (by norm_num [radical]) (by norm_num [radical])).mpr (cubic_row h u)
  refine ((eventually_gt_atTop 0).and (supply_eventually_iff (r := 1) |>.mpr s)).mono
    fun n w r => ⟨fun a => le_of_not_gt fun b => ?_,fun b => tag_iff.mpr (w.2.mono b)⟩
  exact no_triple h u w.1 ((tag_iff.mp a).mono b)

/-- Both probabilities in the example are genuine interior biases. -/
theorem cube_two_exists :
    ∃ σ τ : Law Bool, σ.p true ^ 3 = 1 / 2 ∧ τ.p true = 3 * σ.p true - 2 ∧
      ∀ᶠ n : ℕ in atTop, ∀ r : ℕ,
        ExactCode σ (fun _ => id) (withTag σ id τ) n r 0 ↔ r ≤ 2 := by
  obtain ⟨σ,h⟩ := half_exists (d := 3) (by decide)
  have a : 2 / 3 < σ.p true := by
    by_contra! c
    have y := pow_le_pow_left₀ (σ.pos true).le c 3
    rw [h] at y
    norm_num at y
  have v : 3 * σ.p true - 2 ∈ Ioo (0 : ℝ) 1 :=
    ⟨by linarith only [a],by linarith only [(bit_inside σ true).2]⟩
  exact ⟨σ,toss _ v,h,rfl,cube_two h rfl⟩

end Rati.Condensation.TwoReader.Experiment
