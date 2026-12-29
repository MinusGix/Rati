/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingCompact

/-!
# An arbitrarily small first-order remainder uniformly in the source

Separate the score selected for the comparison law from one
touching at the reference law. Near contact their difference has
small second moment. Further away the price gap itself pays for
the difference, leaving only a quadratic remainder.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

theorem Score.difference (a : Score f μ l) (b : Score f μ g) :
    μ.p.expect (fun i => (l i - g i)^2) ≤ 36 * Fintype.card E := by
  have u : μ.p.expect (fun i => (l i - g i)^2) ≤
      μ.p.expect (fun i => 2 * l i ^ 2 + 2 * g i ^ 2) := by
    apply μ.p.expect_mono
    intro i
    linarith only [sq_nonneg (l i + g i)]
  rw [expect_add,expect_const_mul,expect_const_mul] at u
  linarith only [u,a.moment,b.moment]

theorem shifted {z u ε δ M v : ℝ} (p : 0 < ε) (d : 0 < δ) (n : 0 ≤ M)
    (q : 0 ≤ z) (b : 0 ≤ v) (k : u ^ 2 ≤ z * M)
    (r : v ≤ δ → u ^ 2 ≤ z * ε ^ 2) :
    u ≤ v + ε * √z + M / (4 * δ) * z := by
  rcases le_total v δ with l|l
  · have s : u ≤ ε * √z := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [mul_pow,sq_sqrt q,mul_comm]
      exact r l
    exact (s.trans (le_add_of_nonneg_left b)).trans (le_add_of_nonneg_right (by positivity))
  have s : u ≤ δ + M / (4 * δ) * z := by
    rw [← sub_le_iff_le_add',div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith only [k,sq_nonneg (u - 2 * δ)]
  exact s.trans (add_le_add (l.trans (le_add_of_nonneg_right (by positivity))) le_rfl)

theorem uniform_remainder_of_agreement (h : Envelope f) (a : ∀ P, Agrees f P)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Law E, ∃ g, Score f μ g ∧ μ.p.expect g = f μ.p ∧
      ∀ Q : ProbDist E ℝ, f Q ≤ Q.expect g + ε * √(chi Q.prob μ.p.prob) +
        C * chi Q.prob μ.p.prob := by
  obtain ⟨δ,d,k⟩ := uniform_alignment_of_agreement h a (sq_pos_of_pos e)
  let M := (36:ℝ) * Fintype.card E
  have m : 0 ≤ M := by unfold M; positivity
  refine ⟨M / (4 * δ) + 1,by positivity,fun μ => ?_⟩
  obtain ⟨g,b,y⟩ := h.touch μ
  refine ⟨g,b,y,fun Q => ?_⟩
  obtain ⟨l,c,t⟩ := h μ Q
  have r := shift_square μ Q (fun i => l i - g i)
  have w := chi_nonneg μ Q.prob
  have j := shifted e d m w (sub_nonneg.mpr c.below)
    (r.trans (mul_le_mul_of_nonneg_left (c.difference b) w))
    (fun i => r.trans (mul_le_mul_of_nonneg_left (k μ l g c b y i) w))
  rw [expect_sub,expect_sub,y] at j
  linarith only [t,j]

theorem uniform_remainder (h : Envelope f) (a : ∀ P, ∃ g, Tangent f P g)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ μ : Law E, ∃ g, Score f μ g ∧ μ.p.expect g = f μ.p ∧
      ∀ Q : ProbDist E ℝ, f Q ≤ Q.expect g + ε * √(chi Q.prob μ.p.prob) +
        C * chi Q.prob μ.p.prob :=
  uniform_remainder_of_agreement h (fun P => (a P).choose_spec.agrees) e

end Rati.Condensation.TwoReader.Histogram.Fitting
