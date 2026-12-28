/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RootProfiles
import Rati.Condensation.VotePatch
import Rati.Condensation.RadixGrid

/-!
# Simultaneous product estimates close to one mixture of laws

The same weights work for all the requested products. The exact
means always use the principal law, even after fixing r inputs.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial Rati.Learning
variable {D J : Type} [Fintype D] [Fintype J] {Q : ℤ[X]} {σ : Law Bool}
    {κ : Law D} {h : Bias Q (σ.p true)} {n r m t N K : ℕ} {A : ℝ}

structure Weights (w : J → ℝ) : Prop where
  total : ∑ j, w j = 1
  nonneg : ∀ j, 0 ≤ w j

def target (κ : Law D) (d : Fin m → D) := ∏ j, κ.p (d j)

def ProductGrid {E : Type} [Fintype E] (σ : Law E) (κ : Law D) (ρ : J → Law D) (N : ℕ) :=
  ∃ C : ℕ, ∀ r : ℕ, 0 < r → ∃ n ≤ C*r, ∃ w : (Fin n → E) → J → ℝ,
    (∀ x, Weights (w x)) ∧ ∀ m ≤ r, ∀ d : Fin m → D, ∃ v : (Fin n → E) → ℝ,
      (∀ x, Radix N (C*r) (v x)) ∧
      (∀ x, |v x - ∑ j, w x j * target (ρ j) d| ≤ 1 / 2^r) ∧
      OrthogonalBelow σ (r+1) (fun x => v x - target κ d)

def blocks {E : Type} (t n : ℕ) (w : Fin (8 * t * n) → E) (i : Slot t) : Fin n → E :=
  view (fun j => finProdFinEquiv (i,j)) w

theorem Block.estimate (B : Block Q K N (accuracy A)) (h : Bias Q (σ.p true))
    {F : Config Q t → ℂ} {c : ℝ} (a : ∀ y, Tolerates r y h.main → F y = ↑c) :
    OrthogonalBelow σ (r+1) (fun w =>
      (response (B.u ∘ blocks t B.size w) F).re - c) := by
  have f := (B.response_mean h a).from_draw (μ := σ) (m := B.size)
    (push_id (σ.iid B.size))
  simp only [id_eq,Complex.ofReal_re] at f
  exact f

theorem Simplex.weights {u : J → ℂ} (z : Simplex u) : Weights (fun j => (u j).re) :=
  ⟨z.re_total,z.re⟩

namespace Profiles

variable (P : Profiles h κ)

def value (d : Fin m → D) (i : Node Q) := ∏ j, P.q i (d j)

theorem principal (d : Fin m → D) : P.value d h.main = ↑(target κ d) := by
  simp only [value,P.main,target,Complex.ofReal_prod]

theorem mixed (d : Fin m → D) (w : Interior Q → ℂ) :
    (∑ j, w j * P.value d j.val).re = ∑ j, (w j).re * target (P.law j) d := by
  have e (i : Interior Q) : P.value d i.val = ↑(target (P.law i) d) := by
    simp only [value,P.inside,target,Complex.ofReal_prod]
  simp only [e,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,
    sub_zero]

end Profiles

theorem half_error (l : 0 < r) :
    (1/4 : ℝ)^(2*r) + (1/4 : ℝ)^(2*r) ≤ 1 / 2^r := by
  rw [← two_mul,div_pow,one_pow,← mul_div_assoc,mul_one,div_le_div_iff₀ (by positivity)
    (by positivity),one_mul,← pow_succ',show (4:ℝ) = 2^2 by norm_num,← pow_mul]
  exact pow_le_pow_right₀ one_le_two (by omega)

end Rati.Condensation.Law.Marginal.Consensus
