/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.UniformImage
import Rati.Condensation.TupleMoments

/-!
# Exact finite sampling from equally likely atoms

A denominator condition on the output mass is both necessary
and sufficient. Zero weights are allowed.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Function Marginal

variable {E J D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {p : D → ℝ} {n r : ℕ}

/-- All the weights are integer multiples of the reciprocal of N. -/
def HasDenominator (N : ℕ) (p : D → ℝ) :=
  ∀ d, ∃ k : ℕ, (k : ℝ) = N * p d

omit [Fintype D] in
theorem IsUniform.denominator (h : μ.IsUniform) (t : E → D) :
    HasDenominator (Fintype.card E) (μ.mass t) := by
  classical
  intro d
  have := μ.nonempty
  refine ⟨∑ w, if t w = d then 1 else 0,?_⟩
  rw [mass,Finset.mul_sum,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases b : t i = d <;> simp [b,h.value]

theorem IsUniform.sample (h : μ.IsUniform) (u : ∑ d, p d = 1)
    (v : HasDenominator (Fintype.card E) p) :
    ∃ t : E → D, μ.mass t = p := by
  classical
  have := μ.nonempty
  choose k l using v
  have c : Fintype.card E = Fintype.card (Σ i, Fin (k i)) := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    apply Nat.cast_injective (R := ℝ)
    rw [Nat.cast_sum]
    simp only [l,← Finset.mul_sum,u,mul_one]
  let e := Fintype.equivOfCardEq c
  refine ⟨Sigma.fst ∘ e,funext fun d => ?_⟩
  calc
    _ = ∑ w : (Σ i, Fin (k i)), if w.1 = d then (Fintype.card E : ℝ)⁻¹ else 0 := by
      refine Fintype.sum_equiv e _ _ fun i => ?_
      by_cases a : (e i).1 = d <;> simp [a,h.value]
    _ = (k d : ℝ) * (Fintype.card E : ℝ)⁻¹ := by
      rw [Fintype.sum_sigma,Finset.sum_eq_single d]
      · simp
      · intro b _ ne
        simp [ne]
      simp
    _ = _ := by rw [l,mul_right_comm,mul_inv_cancel₀ (by positivity),one_mul]

omit [Fintype D] in
theorem Marginal.Tuples.letter {y : E → Fin n → D} {t : J → D}
    (a : Tuples μ y σ t r) (l : 1 ≤ r) (i : Fin n) :
    μ.SameLaw (fun w => y w i) σ t := by
  have g : Injective (fun _ : Fin 1 => i) := fun _ _ _ => Subsingleton.elim _ _
  exact fun d => ((a g l).map (fun w => w 0) d).trans ((σ.iid_at 1 0).mass t d)

end Rati.Condensation.Law
