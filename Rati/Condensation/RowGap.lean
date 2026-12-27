/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ChannelRows
import Rati.Condensation.LabelRounding

/-!
# Rational spacing from component and channel denominators

A free singleton need not exist. This version uses the entries
of the requested channel directly.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {N : ℕ} {Q : ℕ} {v : ℝ}

theorem ExactCodeOn.row_gap {h : ν.Push (μ.iid n) z} (a : ExactCodeOn h y K r v)
    (k : r ≤ n) (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (direct : directPrice μ x K = 0)
    (f : ∀ i, FactorsThrough (words n x i ∘ z) (y i))
    (same : info ν y ≤ info (μ.iid n) (words n x))
    (s : HasDenominator N σ.p) (q : ∀ e, HasDenominator Q (K e)) (l : 0 < N) (t : 0 < Q) :
    ExactCode μ x K n r 0 ∨ 1 / (2 * ((N : ℝ) ^ n * (Q : ℝ) ^ r)) ≤ n * v := by
  have g := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp direct).2
  obtain ⟨U,_,τ,o,rfl⟩ := shared_rule μ j g
  have m : HasDenominator (N * Q)
      ((μ.prod τ).mass (fun w => (j w.1,o (j w.1,w.2)))) := by
    rintro ⟨i,d⟩
    obtain ⟨e,rfl⟩ := u.surjective i
    obtain ⟨b,z⟩ := s (j e)
    obtain ⟨c,w⟩ := q e d
    refine ⟨b*c,?_⟩
    rw [Nat.cast_mul,Nat.cast_mul,z,w,shared_rule_row,shared_rule_joint u]
    ring
  have p : (N * Q) ^ r ∣ N ^ n * Q ^ r := by
    rw [mul_pow]
    exact mul_dvd_mul (pow_dvd_pow _ k) dvd_rfl
  rw [← Nat.cast_pow,← Nat.cast_pow,← Nat.cast_mul]
  exact zero_or_gap (μ.prod_fst τ) a u g read common f same s m
    (dvd_mul_right _ _) p (by positivity)

end Rati.Condensation.TwoReader.Experiment
