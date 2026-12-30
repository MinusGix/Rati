/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.FittingRemainder
import Rati.Condensation.FittingSamples

/-!
# Estimating a price with compatible tangents on all faces

The linear score averages exactly. The first-order and
second-order error terms are controlled by the same identity
for the mean chi-squared discrepancy of empirical frequencies.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Histogram.Fitting
open Real Set Rati.Learning Law Relative ProbDist Function Filter Topology

variable {E : Type} [Fintype E] {f : ProbDist E ℝ → ℝ} {μ : Law E}
    {P Q : ProbDist E ℝ} {l g : E → ℝ}

theorem Envelope.upper (h : Envelope f) (μ : Law E) (P : ProbDist E ℝ)
    (b : ∀ i, P i ≤ 2 * μ.p i) :
    f μ.p ≤ f P + √(chi P.prob μ.p.prob * (9 * Fintype.card E)) +
      3 * chi P.prob μ.p.prob := by
  obtain ⟨l,g,e⟩ := h.touch μ
  have k := (shift_square μ P l).trans (mul_le_mul_of_nonneg_left g.moment (chi_nonneg μ _))
  rw [← neg_sq] at k
  linarith only [g.minor P b,le_sqrt_of_sq_le k,e]

theorem Envelope.limit (h : Envelope f) {ν : ℕ → Law E}
    (t : ∀ i, Tendsto (fun j => (ν j).p i) atTop (𝓝 (P i))) :
    Tendsto (fun j => f (ν j).p) atTop (𝓝 (f P)) := by
  have v := chi_vanish t
  have c := (v.mul_const (9 * Fintype.card E : ℝ)).sqrt
  have lo := ((tendsto_const_nhds (x := f P)).sub c).sub v
  have hi := ((tendsto_const_nhds (x := f P)).add c).add (v.const_mul 3)
  simp only [zero_mul,sqrt_zero,mul_zero,sub_zero,add_zero] at lo hi
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lo hi
    (Eventually.of_forall fun j => ?_) ?_
  · linarith only [h.lower (ν j) P]
  filter_upwards [eventually_allowed (Q := P) t
    (fun i => by linarith only [P.nonneg i])] with j r
  exact h.upper (ν j) P r

theorem root_mean (μ : Law E) (n : ℕ) [NeZero n] :
    n * (μ.iid n).p.expect (fun z => √(chi (Law.empirical z).prob μ.p.prob)) ≤
      √(Fintype.card E : ℝ) * √(n:ℝ) := closed_root μ.p n

theorem uniform_empirical_of_agreement (h : Envelope f) (a : ∀ P, Agrees f P)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Law E) (n : ℕ) [NeZero n],
      (μ.iid n).p.expect (fun u => n * f (Law.empirical u)) ≤
        n * f μ.p + ε * √(n:ℝ) + C := by
  let N := (Fintype.card E:ℝ)
  let r := ε / (√N + 1)
  have p : 0 < r := by unfold r; positivity
  have l : r * √N ≤ ε := by
    rw [show r = ε / (√N + 1) from rfl,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith only [e]
  obtain ⟨B,c,u⟩ := uniform_remainder_of_agreement h a p
  have g : 0 ≤ N := Nat.cast_nonneg _
  refine ⟨B * N,mul_nonneg c g,fun μ n _ => ?_⟩
  obtain ⟨s,_,y,b⟩ := u μ
  have k := (μ.iid n).p.expect_mono fun z => b (Law.empirical z)
  rw [expect_const_mul]
  refine (mul_le_mul_of_nonneg_left k (Nat.cast_nonneg n)).trans ?_
  rw [expect_add,expect_add,expect_const_mul,expect_const_mul,empirical_unbiased,y]
  have v := mul_le_mul_of_nonneg_left (root_mean μ n) p.le
  have d := mul_le_mul_of_nonneg_right l (sqrt_nonneg (n:ℝ))
  have m := congrArg (B * ·) (empirical_chi μ n)
  unfold N at d ⊢
  linarith only [v,d,m,c]

theorem uniform_empirical (h : Envelope f) (a : ∀ P, ∃ g, Tangent f P g)
    {ε : ℝ} (e : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Law E) (n : ℕ) [NeZero n],
      (μ.iid n).p.expect (fun u => n * f (Law.empirical u)) ≤
        n * f μ.p + ε * √(n:ℝ) + C :=
  uniform_empirical_of_agreement h (fun P => (a P).choose_spec.agrees) e

end Rati.Condensation.TwoReader.Histogram.Fitting
