/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Resampling
import Rati.Condensation.Coupling

/-! # From conditional entropy to resampling disagreement and decision regret -/

noncomputable section
namespace Rati.Condensation.Law
open Rati.Learning

variable {E S X D : Type} [Fintype E] (μ : Law E) (s : E → S) (z : E → X)

/-- Posterior mass on the realized alphabet. -/
def posterior (a : X) (b : S) : ℝ :=
  μ.mass (fun x => (s x, z x)) (b, a) / μ.mass z a

theorem posterior_pos (x : E) : 0 < μ.posterior s z (z x) (s x) :=
  div_pos (μ.mass_pos (fun y => (s y, z y)) x) (μ.mass_pos z x)

theorem given_log :
    μ.given s z = μ.p.expect (fun x => -Real.log (μ.posterior s z (z x) (s x))) := by
  unfold given H ProbDist.expect
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [posterior, Real.log_div (μ.mass_pos (fun y => (s y, z y)) x).ne' (μ.mass_pos z x).ne']
  ring

/-- Two conditionally independent draws disagree on the target. -/
def disagreement : ℝ := 1 - μ.p.expect (fun x => μ.posterior s z (z x) (s x))

/-- Jensen's inequality at the mean log posterior, via the tangent to exp. -/
theorem disagreement_le :
    μ.disagreement s z ≤ 1 - Real.exp (-μ.given s z) := by
  apply sub_le_sub_left
  let a := -μ.given s z
  let q := fun x => μ.posterior s z (z x) (s x)
  have eq : μ.p.expect (fun x => Real.log (q x)) = a := by
    dsimp only [q, a]
    rw [given_log]
    simp [ProbDist.expect, ← Finset.sum_neg_distrib]
  calc
    Real.exp a = μ.p.expect (fun x => Real.exp a * (Real.log (q x) - a + 1)) := by
      rw [ProbDist.expect_const_mul, ProbDist.expect_add, ProbDist.expect_sub, eq,
        ProbDist.expect_const, ProbDist.expect_const]
      ring
    _ ≤ μ.p.expect q := by
      apply μ.p.expect_mono
      intro x
      apply (mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (Real.exp_pos a).le).trans
      rw [← Real.exp_add, add_sub_cancel, Real.exp_log (μ.posterior_pos s z x)]

open Classical in
theorem flow_match (x : E) (b : S) :
    ∑ y, (if s y = b then μ.flow z x y else 0) = μ.p x * μ.posterior s z (z x) b := by
  rw [posterior, ← mul_div_assoc]
  unfold mass
  rw [Finset.mul_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases e : s y = b <;> by_cases h : z y = z x <;> simp [flow, mass, e, h]

open Classical in
theorem disagreement_eq :
    μ.disagreement s z = ∑ x, ∑ y, (if s y = s x then 0 else μ.flow z x y) := by
  rw [disagreement, ProbDist.expect, ← μ.p.sum_eq_one, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← μ.flow_match s z, ← μ.flow_sum z x, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro y _
  split <;> simp

/-- A bounded value of the target inherits a Dirichlet bound. -/
theorem energy_le (v : S → ℝ) {R : ℝ} (width : ∀ a b, |v a - v b| ≤ R) :
    energy (μ.flow z) (v ∘ s) ≤ R ^ 2 * μ.disagreement s z := by
  rw [energy, Fintype.sum_prod_type, μ.disagreement_eq, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  simp only [Function.comp_apply]
  split
  · next e => simp [e]
  · rw [mul_comm (R ^ 2)]
    exact mul_le_mul_of_nonneg_left (sq_le_sq.mpr ((width _ _).trans (le_abs_self _)))
      (μ.flow_nonneg _ _ _)

open Classical in
def error (d : X → S) := μ.p.expect (fun x => if s x = d (z x) then (0 : ℝ) else 1)

theorem error_eq (d : X → S) :
    μ.error s z d = 1 - μ.p.expect (fun x => μ.posterior s z (z x) (d (z x))) := by
  classical
  have eq : μ.p.expect (fun x => μ.posterior s z (z x) (d (z x))) =
      ∑ y, if s y = d (z y) then μ.p y else 0 := by
    simp only [ProbDist.expect, ← μ.flow_match]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro y _
    rw [← μ.flow_sum z y]
    rw [show (if s y = d (z y) then ∑ x, μ.flow z y x else 0) =
        ∑ x, (if s y = d (z y) then μ.flow z y x else 0) by
          by_cases h : s y = d (z y) <;> simp [h]]
    apply Finset.sum_congr rfl
    intro x _
    rw [μ.flow_symm z x y]
    by_cases h : z x = z y
    · rw [h]
    · simp [flow, h]
  rw [eq, ← μ.p.sum_eq_one, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases h : s x = d (z x) <;> simp [h]

/-- One deterministic decoder works simultaneously for every bounded decision problem. -/
theorem exists_decoder : ∃ d, μ.error s z d ≤ μ.disagreement s z := by
  have ne : (Finset.univ : Finset E).Nonempty := by
    by_contra h
    have zero := Finset.not_nonempty_iff_eq_empty.mp h
    have one := μ.p.sum_eq_one
    rw [zero, Finset.sum_empty] at one
    exact zero_ne_one one
  choose best _ h using fun a => Finset.exists_max_image Finset.univ
    (fun x => μ.posterior s z a (s x)) ne
  refine ⟨s ∘ best, ?_⟩
  rw [μ.error_eq, disagreement]
  exact sub_le_sub_left (μ.p.expect_mono fun x => h (z x) x (Finset.mem_univ _)) _

/-- The loss of using an action optimized at a translated label. -/
def regret (d : X → S) (u : S → D → ℝ) (best : S → D) :=
  μ.p.expect (fun x => u (s x) (best (s x)) - u (s x) (best (d (z x))))

/-- A pointwise density ratio transfers the reference error guarantee to deployment.
Only the action range at each fixed target matters. -/
theorem regret_le (ν : Law E) (d : X → S) (u : S → D → ℝ) (best : S → D)
    {R c : ℝ} (hr : 0 ≤ R) (cover : ∀ x, ν.p x ≤ c * μ.p x)
    (width : ∀ a i j, u a i - u a j ≤ R) :
    ν.regret s z d u best ≤ c * R * μ.error s z d := by
  classical
  unfold regret error ProbDist.expect
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  by_cases h : s x = d (z x)
  · simp [h]
  · simp only [ite_eq_right h, mul_one]
    exact (mul_le_mul_of_nonneg_left (width _ _ _) (ν.p.nonneg _)).trans
      ((mul_le_mul_of_nonneg_right (cover x) hr).trans_eq (by ring))

/-- A single dictionary serves every decision problem on the target.
For comparison with an oracle, choose an optimizing policy as best. -/
def Transfers (δ : ℝ) : Prop :=
  ∃ d : X → S, μ.error s z d ≤ δ ∧
    ∀ (D : Type) (u : S → D → ℝ) (best : S → D) (R : ℝ), 0 ≤ R →
      (∀ a i j, u a i - u a j ≤ R) → μ.regret s z d u best ≤ R * δ

theorem transfer_of_disagreement {δ : ℝ} (h : μ.disagreement s z ≤ δ) :
    μ.Transfers s z δ := by
  obtain ⟨d, hd⟩ := μ.exists_decoder s z
  refine ⟨d, hd.trans h, fun _ u best R hr width => ?_⟩
  have le := μ.regret_le s z μ d u best hr (c := 1) (by simp) width
  rw [one_mul] at le
  exact le.trans (mul_le_mul_of_nonneg_left (hd.trans h) hr)

theorem translate_given {ε : ℝ} (bound : μ.given s z ≤ ε) :
    μ.Transfers s z (1 - Real.exp (-ε)) :=
  μ.transfer_of_disagreement _ _ ((μ.disagreement_le s z).trans
    (sub_le_sub_left (Real.exp_le_exp.mpr (neg_le_neg bound)) 1))

end Rati.Condensation.Law
