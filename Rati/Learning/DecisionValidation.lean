/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.EmpiricalDecision
import Rati.Learning.TwoDecisionTests

/-!
# Two validation scores for a frozen representation

Use an empirical optimum on the upper test and a decoder fixed
before validation on the lower test. The simultaneous conclusion
allows data-dependent tolerances without an alphabet factor.
-/

noncomputable section
namespace Rati.Learning.Channel.Validation
open Set Rati.Math ProbDist

variable {Θ Y Z A D : Type} [Fintype Θ] [Fintype Z] [Fintype A] [Nonempty A]
  [Fintype D] [Nonempty D] {π : ProbDist Θ ℝ} {u : Θ → A → ℝ} {v : Θ → D → ℝ}
  (K : Channel Θ Z ℝ) (f : Z → D) (N : ℕ) [NeZero N] {r s : ℝ}

theorem scores (hu : UnitPayoff u) (hv : UnitPayoff v) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ((K.joint π).iid N).chance (fun w =>
      ¬ (K.bayesValue π u ≤ best u w + r ∧ average v f w - s ≤ K.bayesValue π v)) ≤
      Real.exp (-2 * N * r ^ 2) + Real.exp (-2 * N * s ^ 2) := by
  refine le_trans ?_ (add_le_add (upper π K hu N hr) (lower π K hv N f hs))
  refine le_trans ?_ (ProbDist.chance_or _ _ _)
  apply chance_mono
  intro w h
  contrapose! h
  exact ⟨h.1.le, (sub_le_iff_le_add.mpr h.2.le)⟩

variable [Fintype Y] [Nonempty Y] [Nonempty Z] {B : Channel Θ Y ℝ} {C d : ℝ}

/-- A bad sample is one on which *some* pair of tolerances passes
the empirical checks and gives a false simulation guarantee. -/
theorem safe (p : DecisionTest.Pair B π u v C d) (hr : 0 ≤ r) (hs : 0 ≤ s) :
    ((K.joint π).iid N).chance (fun w =>
      ¬ ∀ x y : ℝ, best u w + r ≤ B.bayesValue π u + x →
        B.bayesValue π v - y ≤ average v f w - s →
        B.deficiency K ≤ C * x ∧ K.deficiency B ≤ (y + (1 + d) * (C * x)) / d) ≤
      Real.exp (-2 * N * r ^ 2) + Real.exp (-2 * N * s ^ 2) := by
  refine le_trans ?_ (scores (π := π) K f N p.bounded p.bounded' hr hs)
  apply chance_mono
  intro w e a
  apply e
  intro x y b c
  exact p.bound K (sub_le_iff_le_add'.mpr (a.1.trans b)) (sub_le_comm.mp (c.trans a.2))

/-- The r for which two one-sided bounds together cost exactly δ. -/
def width (N : ℕ) (δ : ℝ) := Real.sqrt (Real.log (2 / δ) / (2 * N))

theorem budget {δ : ℝ} (hδ : δ ∈ Ioc (0 : ℝ) 1) :
    Real.exp (-2 * N * width N δ ^ 2) + Real.exp (-2 * N * width N δ ^ 2) = δ := by
  have p := hδ.1
  have h : 1 ≤ 2 / δ := (le_div_iff₀ p).mpr (by linarith only [hδ.2])
  have l : (0 : ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  rw [width, Real.sq_sqrt (div_nonneg (Real.log_nonneg h) (by positivity)),
    show -2 * (N : ℝ) * (Real.log (2 / δ) / (2 * N)) = -Real.log (2 / δ) by field_simp,
    Real.exp_neg, Real.exp_log (by positivity : 0 < 2 / δ)]
  field_simp
  ring

omit [Nonempty Z] in
/-- On a sample without repeated observations, an empirical optimizer
can act as though it had seen every hidden state. -/
theorem interpolates (h : UnitPayoff u) (a : ∀ θ, ∃ i, u θ i = 1) (w : Fin N → Θ × Z)
    (e : Function.Injective fun j => (w j).2) : best u w = 1 := by
  classical
  choose g d using a
  let f := Function.extend (fun j => (w j).2) (fun j => g (w j).1)
    (fun _ => Classical.arbitrary A)
  apply le_antisymm
  · refine finMax_le_iff.mpr fun v => ?_
    rw [average, ← (empirical w).expect_const 1]
    exact ProbDist.expect_mono _ fun x => (h _ _).2
  apply le_trans _ (le_finMax (fun v => average u v w) f)
  have l (j : Fin N) : u (w j).1 (f (w j).2) = 1 := by
    rw [show f (w j).2 = g (w j).1 from e.extend_apply _ _ _, d]
  rw [average, empirical_expect]
  simp only [l, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact (inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (NeZero.ne N) : (N : ℝ) ≠ 0)).ge

end Rati.Learning.Channel.Validation
