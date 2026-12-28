/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ComparisonPatterns
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic.Linarith

/-!
# Total variation of the comparison patterns

Even a signed or complex comparison has only exponential cost in
the number of slots. No bound on individual polynomial coefficients
is involved.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function

open Consensus
variable {I : Type} {t : ℕ} {e : Edges t} {W : I → I → ℂ} {C : ℝ}

theorem pattern_mass (h : ∀ i j, ‖W i j‖ + ‖1 - W i j‖ ≤ C)
    (d : ∀ v, degree e v ≤ 2048) (l : 1 ≤ C) (x : Slot t → I) :
    ∑ s ∈ e.powerset, ‖pattern W e s x‖ ≤ C ^ (8192 * t) := by
  have w := sum_le_sum (s := univ) (fun v _ => d v)
  rw [degree_sum,sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at w
  have c : e.card ≤ 8192 * t := by omega
  simp only [pattern,norm_mul,norm_prod]
  rw [← Finset.prod_add (fun u => ‖edge W u x‖) (fun u => ‖1 - edge W u x‖)]
  refine (prod_le_prod₀ (fun u _ => add_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun u _ => h _ _)).trans ?_
  rw [prod_const]
  exact pow_le_pow_right₀ l c

theorem pattern_subset {b : Finset (Edges t)} (k : b ⊆ e.powerset)
    (h : ∀ i j, ‖W i j‖ + ‖1 - W i j‖ ≤ C)
    (d : ∀ v, degree e v ≤ 2048) (l : 1 ≤ C) (x : Slot t → I) :
    ‖∑ s ∈ b, pattern W e s x‖ ≤ (C^8192)^t := by
  rw [← pow_mul]
  exact (norm_sum_le _ _).trans ((sum_le_sum_of_subset_of_nonneg k
    fun _ _ _ => norm_nonneg _).trans (pattern_mass h d l x))

end Rati.Condensation.Law.Marginal.Arithmetic
