/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Translation

/-! # Decision guarantees from either graph energy or condensation scores -/

noncomputable section
namespace Rati.Condensation.Law

variable {E S X : Type} [Fintype E] (μ : Law E) (s : E → S) (z : E → X)

/-- A separated numerical encoding lets us turn energy back into a bound
on label disagreement. The lower separation is needed for this direction. -/
theorem separation_le (v : S → ℝ) {m : ℝ} (sep : ∀ a b, a ≠ b → m ≤ (v a - v b) ^ 2) :
    m * μ.disagreement s z ≤ energy (μ.flow z) (v ∘ s) := by
  rw [μ.disagreement_eq, Finset.mul_sum, energy, Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [Function.comp_apply]
  split
  · next e => simp [e]
  · next e =>
    rw [mul_comm m]
    exact mul_le_mul_of_nonneg_left (sep _ _ (Ne.symm e)) (μ.flow_nonneg _ _ _)

/-- Every deterministic decoder pays at least half of resampling disagreement. -/
theorem disagreement_le_error (d : X → S) :
    μ.disagreement s z ≤ 2 * μ.error s z d := by
  classical
  let loss := fun x => if s x = d (z x) then (0 : ℝ) else 1
  let a := fun x y => μ.flow z x y * loss x
  have total : ∑ x, ∑ y, a x y = μ.error s z d := by
    apply Finset.sum_congr rfl
    intro x _
    dsimp only [a]
    rw [← Finset.sum_mul, μ.flow_sum]
  rw [μ.disagreement_eq, ← total, two_mul,
    show (∑ x, ∑ y, a x y) + (∑ x, ∑ y, a x y) =
      (∑ x, ∑ y, a x y) + (∑ y, ∑ x, a x y) from congrArg _ Finset.sum_comm,
    ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro y _
  dsimp only [a, loss]
  rw [μ.flow_symm z y x]
  by_cases h : z y = z x
  · rw [h]
    have pos := μ.flow_nonneg z x y
    by_cases e : s y = s x
    · simp [e]; split <;> linarith
    · by_cases b : s x = d (z x)
      · simp [b, show s y ≠ d (z x) by exact b ▸ e]
      · rw [ite_eq_right e, ite_eq_right b, mul_one]
        split <;> linarith
  · simp [flow, h]

theorem transfer_of_energy (v : S → ℝ) {m : ℝ} (hm : 0 < m)
    (sep : ∀ a b, a ≠ b → m ≤ (v a - v b) ^ 2) :
    μ.Transfers s z (energy (μ.flow z) (v ∘ s) / m) :=
  μ.transfer_of_disagreement _ _ ((le_div_iff₀ hm).mpr
    ((mul_comm _ _).trans_le (μ.separation_le s z v sep)))

variable {I D F G : Type} [Fintype I] [DecidableEq I] [Fintype D] [Fintype F] [Fintype G]
    {O : I → Type} {Y Z : Finset I → Type}
    {μ : Law E} {ν : Law D} {ρ : Law F} {ξ : Law G}
    {π : D → E} {σ : F → E} {l : G → D} {r : G → F}

/-- A score certificate on separate spaces bounds both decision regret
and the energy of every bounded scalar value on the source bundle. -/
theorem Coupling.transfer (c : Coupling ν ρ π σ ξ l r) (h : ν.Push μ π)
    (obs : (i : I) → E → O i)
    {a : (B : Finset I) → D → Y B} {b : (B : Finset I) → F → Z B}
    (da : Decodes (fun i => obs i ∘ π) a) (db : Decodes (fun i => obs i ∘ σ) b)
    {A : Finset I} (ha : A.Nonempty) :
    let S := block a (cone A) ∘ l
    let T := block b (cone A) ∘ r
    let ε := (∑ i ∈ A, (ν.score a {i} - μ.H (obs i))) +
      ((A.card : ℝ) - 1) * (ρ.score b Finset.univ - μ.joint obs Finset.univ)
    ξ.Transfers S T (1 - Real.exp (-ε)) ∧
      ∀ (v : ((B : ↥(cone A)) → Y B.val) → ℝ) (R : ℝ), (∀ x y, |v x - v y| ≤ R) →
        energy (ξ.flow T) (v ∘ S) ≤ R ^ 2 * (1 - Real.exp (-ε)) := by
  have bound := c.compare h obs da db ha
  have le := (ξ.disagreement_le _ _).trans
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg bound)) 1)
  exact ⟨ξ.transfer_of_disagreement _ _ le, fun v R width =>
    (ξ.energy_le _ _ v width).trans (mul_le_mul_of_nonneg_left le (sq_nonneg R))⟩

end Rati.Condensation.Law
