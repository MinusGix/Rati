/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingMean
import Rati.Condensation.FittingSupport

/-!
# One upper estimate on every support

A sequence of scores at positive laws has a subsequential
limit against every comparison supported on the limiting
law. The constants therefore work on the closed simplex.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E D : Type} [Fintype E] [Fintype D] {f : ProbDist E ℝ → ℝ}
    {P Q : ProbDist E ℝ} {ε C : ℝ} {n : ℕ} [NeZero n]

def Estimate (f : ProbDist E ℝ → ℝ) (P : ProbDist E ℝ) (ε C : ℝ) : Prop :=
  ∃ g, P.expect g = f P ∧ ∀ Q : ProbDist E ℝ, AbsCont Q P →
    f Q ≤ Q.expect g + ε * √(chi Q.prob P.prob) + C * chi Q.prob P.prob

theorem uniform_closed (h : Envelope f) (a : ∀ P, Agrees f P) (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P, Estimate f P ε C := by
  obtain ⟨B,b,u⟩ := uniform_remainder_of_agreement h a e
  refine ⟨B,b,fun P => ?_⟩
  obtain ⟨A,_,ρ,p,k⟩ := realize P
  obtain ⟨ν,t⟩ := approximate ρ p
  rw [k] at t
  choose s c m l using fun j => u (ν j)
  obtain ⟨_,v,_,φ,y,_,z,_⟩ := extract_scores c c
  have j (i) : Tendsto (fun n => (ν (φ n)).p i) atTop (𝓝 (P i)) :=
    (t i).comp y.tendsto_atTop
  obtain ⟨g,d,_,r⟩ := score_limit_ac j z
  refine ⟨g,tendsto_nhds_unique d ?_,fun Q q => ?_⟩
  · simp only [m]
    exact h.limit j
  have w := chi_limit_ac j q
  exact ge_of_tendsto (((r Q q).add (w.sqrt.const_mul ε)).add (w.const_mul B))
    (Eventually.of_forall fun n => l (φ n) Q)

theorem pointwise_closed {X : Type} (x : Bool → E → X) (P : ProbDist E ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ Estimate (rate x) P 0 C := by
  obtain ⟨l,b,C,c,h⟩ := support_upper x P
  exact ⟨C,c,l,b,fun Q q => by simpa only [zero_mul,add_zero] using h Q q⟩

theorem Estimate.bias_le (h : Estimate f P ε C) (e : 0 ≤ ε) (c : 0 ≤ C)
    (n : ℕ) [NeZero n] :
    bias f P n ≤ ε * (√(Fintype.card E : ℝ) * √(n:ℝ)) + C * (Fintype.card E - 1 : ℝ) := by
  obtain ⟨g,a,b⟩ := h
  have k : (P.iid n).expect (fun z => f (Law.empirical z)) ≤
      (P.iid n).expect (fun z => (Law.empirical z).expect g +
        ε * √(chi (Law.empirical z).prob P.prob) + C * chi (Law.empirical z).prob P.prob) := by
    exact Finset.sum_le_sum fun z _ => by
      rcases ((P.iid n).nonneg z).eq_or_lt with l|l
      · rw [← l,zero_mul,zero_mul]
      exact mul_le_mul_of_nonneg_left (b _ fun i v u => v (supported z l i u)) l.le
  rw [bias,expect_const_mul]
  rw [expect_add,expect_add,empirical_mean,a,expect_const_mul,expect_const_mul] at k
  linarith only [mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n),
    mul_le_mul_of_nonneg_left (closed_chi P n) c,mul_le_mul_of_nonneg_left (closed_root P n) e]

end Rati.Condensation.TwoReader.Histogram.Fitting
