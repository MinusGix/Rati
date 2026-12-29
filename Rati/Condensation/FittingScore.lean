/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.PriceBias

/-!
# Reference scores for fitting a function of a categorical law

Each comparison can pick its own score. Every such score is a
local lower bound up to a quadratic error. A score used at the
reference distribution itself must touch there. Near contact,
even a sequence of moving reference laws will suffice.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

structure Score (f : ProbDist E ℝ → ℝ) (μ : Law E) (l : E → ℝ) : Prop where
  bound : ∀ i, |l i| ≤ 3 * (-log (μ.p i))
  below : μ.p.expect l ≤ f μ.p
  minor : ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 2 * μ.p i) →
    Q.expect l ≤ f Q + 3 * chi Q.prob μ.p.prob

def Envelope (f : ProbDist E ℝ → ℝ) :=
  ∀ (μ : Law E) (Q : ProbDist E ℝ), ∃ l, Score f μ l ∧
    f Q ≤ Q.expect l + chi Q.prob μ.p.prob

def Tangent (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) (g : E → ℝ) : Prop :=
  P.expect g = f P ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ Q : ProbDist E ℝ, (∀ i, Q i ≤ 2 * P i) →
    f Q ≤ Q.expect g + C * chi Q.prob P.prob

theorem Score.square (h : Score f μ l) (i : E) : μ.p i * l i ^ 2 ≤ 9 := by
  have b := pow_le_pow_left₀ (abs_nonneg _) (h.bound i) 2
  rw [sq_abs,mul_pow] at b
  have d := mul_le_mul_of_nonneg_left b (μ.p.nonneg i)
  linarith only [d,atom_square ⟨μ.pos i,μ.p.le_one i⟩]

theorem Score.moment (h : Score f μ l) : μ.p.expect (fun i => l i ^ 2) ≤ 9 * Fintype.card E := by
  have r := Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.square i)
  simpa only [expect,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] using r

theorem Score.scaled (h : Score f μ l) (i : E) : |√(μ.p i) * l i| ≤ 3 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [sq_abs,mul_pow,sq_sqrt (μ.p.nonneg _)]
  exact (h.square i).trans_eq (by norm_num)

theorem chi_same (P : ProbDist E ℝ) : chi P.prob P.prob = 0 := by simp [chi]

theorem Envelope.touch (h : Envelope f) (μ : Law E) :
    ∃ l, Score f μ l ∧ μ.p.expect l = f μ.p := by
  obtain ⟨l,k,r⟩ := h μ μ.p
  rw [chi_same,add_zero] at r
  exact ⟨l,k,le_antisymm k.below r⟩

end Rati.Condensation.TwoReader.Histogram.Fitting
