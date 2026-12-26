/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDeviation

/-!
# Finite-sample error of covariance maximization

Uniform over the possible maximizing assignments, including ties.
There is no dependence on the minimum probability of a report pair.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
variable [Fintype X]

/-- Empirical joint distribution of the observed pair. -/
def table {N : ℕ} [NeZero N] (x : Bool → E → X) (w : Fin N → E) :=
  empirical (reports x ∘ w)

def failure (X : Type) [Fintype X] (n : Noise) (N : ℕ) (t : ℝ) :=
  5 * 4 ^ Fintype.card X * decay N (1 - 2 * n.p) t

theorem signal_range (n : Noise) : 1 - 2 * n.p ∈ Icc (0 : ℝ) 1 := by
  constructor <;> linarith only [n.small,n.pos]

theorem rule_card (X : Type) [Fintype X] [DecidableEq X] :
    Fintype.card (Rule X) = 4 ^ Fintype.card X := by
  simp only [Rule,Fintype.card_fun,Fintype.card_bool,← pow_mul]
  rw [Nat.mul_comm]
  exact pow_mul 2 2 _

variable (N : ℕ) [NeZero N]

/-- A uniform bound on population error plus empirical advantage. -/
theorem uniform_tail (e : Experiment n μ x b) {t : ℝ} (ht : t ≤ 1) :
    (μ.iid N).chance (fun w => ∃ c : Rule X, ∀ k, (1 - 2 * n.p) * t ≤
      (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule c x) +
      4 * (score (table x w) c - cov (empirical w) b)) ≤ failure X n N t := by
  classical
  refine ((μ.iid N).chance_union (fun c w => ∀ k, (1 - 2 * n.p) * t ≤
    (1 - 2 * n.p) * errors μ b (orientBy k ∘ applyRule c x) +
      4 * (score (table x w) c - cov (empirical w) b))).trans ?_
  have total : (∑ _ : Rule X, 5 * decay N (1 - 2 * n.p) t) = failure X n N t := by
    rw [Finset.sum_const,Finset.card_univ,rule_card,nsmul_eq_mul,failure]
    push_cast
    ring
  refine le_trans ?_ total.le
  apply Finset.sum_le_sum
  intro c _
  obtain ⟨k,_,h⟩ := align μ b (applyRule c x)
  refine le_trans ?_ (compete e (signal_range n) (aligned e c k h) N ht)
  apply chance_mono
  intro w high
  rw [flip_cov,measured]
  exact high k

theorem best_dominates (e : Experiment n μ x b) {w : Fin N → E} {c : Rule X}
    (h : Best (table x w) c) :
    cov (empirical w) b ≤ score (table x w) c := by
  have f := h (labels x b)
  unfold table at f
  rwa [← measured,labels_spec e] at f

/-- With probability at least one minus the displayed bound, every
maximizer has combined population bit error below t after one flip. -/
theorem fast (e : Experiment n μ x b) {t : ℝ} (ht : t ≤ 1) :
    (μ.iid N).chance (fun w => ∃ c, Best (table x w) c ∧
      ∀ k, t ≤ errors μ b (orientBy k ∘ applyRule c x)) ≤ failure X n N t := by
  refine le_trans ?_ (uniform_tail N e ht)
  apply chance_mono
  rintro w ⟨c,best,h⟩
  refine ⟨c,fun k => ?_⟩
  linarith only [best_dominates N e best,mul_le_mul_of_nonneg_left (h k) (signal_range n).1]

omit [NeZero N] in
/-- Sufficient sample size in terms of a desired error and confidence. -/
theorem sufficient {t δ : ℝ} (d : 0 < δ)
    (many : 256 * (log 5 + Fintype.card X * log 4 - log δ) ≤
      N * (1 - 2 * n.p) ^ 2 * t) :
    failure X n N t ≤ δ := by
  rw [failure,decay,← exp_log (by norm_num : (0 : ℝ) < 5),
    ← exp_log (by norm_num : (0 : ℝ) < 4),← exp_nat_mul,← exp_add,← exp_add,← le_log_iff_exp_le d]
  linarith only [many]

end Rati.Condensation.NoisyParity.Refined.Fit
