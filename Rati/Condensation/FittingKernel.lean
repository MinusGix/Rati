/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingClosed
import Rati.Condensation.FittingEnvelope

/-!
# Fitting a source followed by a fixed randomized experiment

The joint law keeps the state itself. Its chi-squared
discrepancy is exactly the discrepancy of the input laws,
even when some transitions have probability zero.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E D : Type} [Fintype E] [Fintype D] {f : ProbDist E ℝ → ℝ}
    {P Q : ProbDist E ℝ} {ε C : ℝ} {n : ℕ} [NeZero n]

theorem joint_chi (K : Channel E D ℝ) (P Q : ProbDist E ℝ) :
    chi (K.joint Q).prob (K.joint P).prob = chi Q.prob P.prob := by
  have k (x y z : ℝ) : (x*z - y*z)^2 / (y*z) = (x-y)^2 / y * z := by
    by_cases p : y = 0
    · simp [p]
    by_cases q : z = 0
    · simp [q]
    field_simp
  rw [chi,Fintype.sum_prod_type,chi]
  simp only [Channel.joint_apply,k,← Finset.mul_sum,sum_eq_one,mul_one]

theorem joint_ac (K : Channel E D ℝ) (a : AbsCont Q P) :
    AbsCont (K.joint Q) (K.joint P) := by
  rintro ⟨i,d⟩ l
  simp only [Channel.joint_apply,ne_eq,mul_eq_zero,not_or] at l ⊢
  exact ⟨a i l.1,l.2⟩

theorem joint_score (K : Channel E D ℝ) (P : ProbDist E ℝ) (g : E × D → ℝ) :
    P.expect (fun i => (K i).expect fun d => g (i,d)) = (K.joint P).expect g := by
  simp only [expect,Fintype.sum_prod_type,Channel.joint_apply,Finset.mul_sum,mul_assoc]

theorem Estimate.joint {g : ProbDist (E × D) ℝ → ℝ} (K : Channel E D ℝ)
    (h : Estimate g (K.joint P) ε C) : Estimate (fun Q => g (K.joint Q)) P ε C := by
  obtain ⟨l,k,u⟩ := h
  refine ⟨fun i => (K i).expect fun d => l (i,d),(joint_score _ _ _).trans k,fun Q a => ?_⟩
  rw [joint_score]
  exact (joint_chi K P Q) ▸ u _ (joint_ac K a)

theorem uniform_joint {g : ProbDist (E × D) ℝ → ℝ}
    (h : Envelope g) (a : ∀ P, Agrees g P) (e : 0 < ε) :
    ∃ C : ℝ, ∀ (K : Channel E D ℝ) (P : ProbDist E ℝ) (n : ℕ) [NeZero n],
      bias (fun Q => g (K.joint Q)) P n ≤ ε * √(n:ℝ) + C := by
  let N := (Fintype.card E:ℝ)
  let r := ε / (√N + 1)
  have p : 0 < r := by unfold r; positivity
  have l : r * √N ≤ ε := by
    rw [show r = ε / (√N + 1) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [e]
  obtain ⟨B,b,k⟩ := uniform_closed h a p
  refine ⟨B * (N - 1),fun K P n _ => ?_⟩
  refine ((Estimate.joint K (k (K.joint P))).bias_le p.le b n).trans (add_le_add ?_ le_rfl)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right l (sqrt_nonneg _)

theorem fixed_joint {X : Type} (x : Bool → E × D → X) (K : Channel E D ℝ)
    (P : ProbDist E ℝ) :
    ∃ C : ℝ, ∀ (n : ℕ) [NeZero n], bias (fun Q => rate x (K.joint Q)) P n ≤ C := by
  obtain ⟨B,b,k⟩ := pointwise_closed x (K.joint P)
  exact ⟨B * (Fintype.card E - 1),fun n _ => by
    simpa only [zero_mul,zero_add] using (Estimate.joint K k).bias_le le_rfl b n⟩

end Rati.Condensation.TwoReader.Histogram.Fitting
