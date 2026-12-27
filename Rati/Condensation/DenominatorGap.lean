/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ScoreDivisibility

/-!
# Spacing of rational finite probabilities

Common denominators pass to functions of a word and to products.
Two probabilities with denominator N at distance less than 1/N
agree exactly.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Marginal
variable {E D : Type} [Fintype E] {μ : Law E} {t : E → D}
    {M N : ℕ} {p : D → ℝ}

theorem HasDenominator.enlarge (a : HasDenominator M p) (b : M ∣ N) :
    HasDenominator N p := by
  obtain ⟨k,rfl⟩ := b
  intro d
  obtain ⟨x,h⟩ := a d
  exact ⟨k*x,by rw [Nat.cast_mul,Nat.cast_mul,h,mul_left_comm,mul_assoc]⟩

theorem HasDenominator.map_word (a : HasDenominator M μ.p) {n : ℕ}
    (f : (Fin n → E) → D) : HasDenominator (M ^ n) ((μ.iid n).mass f) := by
  choose w h using a
  exact word_denominator f h

theorem HasDenominator.iid_mass (a : HasDenominator M (μ.mass t)) (n : ℕ) :
    HasDenominator (M ^ n) ((μ.iid n).mass (word n t)) := by
  choose w h using a
  intro v
  refine ⟨∏ i, w (v i),?_⟩
  rw [Nat.cast_prod,Law.iid_mass,Nat.cast_pow]
  simp only [h,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

theorem HasDenominator.eq_of_close {B : Type} {q : B → ℝ} {d : D} {b : B}
    (a : HasDenominator M p) (c : HasDenominator M q) (k : 0 < M)
    (v : M * |p d - q b| < 1) : p d = q b := by
  obtain ⟨x,l⟩ := a d
  obtain ⟨y,r⟩ := c b
  rw [← abs_of_nonneg (Nat.cast_nonneg M : 0 ≤ (M : ℝ)),← abs_mul,mul_sub,← l,← r,
    abs_lt] at v
  have i : x < y+1 := by
    exact_mod_cast (show (x : ℝ) < y+1 by linarith only [v.2])
  have j : y < x+1 := by
    exact_mod_cast (show (y : ℝ) < x+1 by linarith only [v.1])
  apply mul_left_cancel₀ (by positivity : (M : ℝ) ≠ 0)
  rw [← l,← r,show x = y by omega]

theorem HasDenominator.iid (a : HasDenominator M μ.p) (n : ℕ) :
    HasDenominator (M ^ n) (μ.iid n).p := by
  intro d
  rw [← (μ.iid n).push_id d]
  exact a.map_word id d

end Rati.Condensation.Law
