/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RadiusRule

/-! # The frequency of the high action and the cost of moving the cutoff

Under a uniform prior the change in integrated risk is
determined by a single number, the frequency with which
the policy chooses the action favored at the pure population.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

def accept (p : ProbDist A ℝ) (f : A → Bool) :=
  p.expect (fun y => if f y then 1 else 0)

theorem accept_nonneg (p : ProbDist A ℝ) (f : A → Bool) : 0 ≤ accept p f :=
  Finset.sum_nonneg fun y _ => mul_nonneg (p.nonneg _) (by dsimp only; split <;> norm_num)

theorem accept_add_miss (p : ProbDist A ℝ) (f : A → Bool) : accept p f + miss p f = 1 := by
  rw [accept, miss, ← ProbDist.expect_add, ← p.expect_const 1]
  exact congrArg p.expect (funext fun y => by split <;> simp)

theorem miss_le_one (p : ProbDist A ℝ) (f : A → Bool) : miss p f ≤ 1 :=
  (le_add_of_nonneg_left (accept_nonneg _ _)).trans_eq (accept_add_miss _ _)

theorem accept_le_one (p : ProbDist A ℝ) (f : A → Bool) : accept p f ≤ 1 :=
  (le_add_of_nonneg_right (miss_nonneg _ _)).trans_eq (accept_add_miss _ _)

theorem accept_continuous (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool) :
    Continuous (fun u => accept (P u) f) :=
  continuous_finsetSum _ fun y _ => (hc y).mul continuous_const

def frequency (P : unitInterval → ProbDist A ℝ) (f : A → Bool) :=
  ∫ u, accept (P u) f

def slab (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (w : ℝ) :=
  ∫ u, cutRisk P f w u

theorem slab_nonneg (P : unitInterval → ProbDist A ℝ) (f : A → Bool) (w : ℝ) :
    0 ≤ slab P f w := integral_nonneg (cutRisk_nonneg P f w)

theorem slab_formula (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hw : w ∈ Icc (0 : ℝ) 1) :
    slab P f w = w ^ 2 / 2 + (∫ u : unitInterval, u.val * accept (P u) f) - w * frequency P f := by
  have h₁ : Continuous fun u : unitInterval => max (w - u.val) 0 := by fun_prop
  have h₂ : Continuous fun u : unitInterval => u.val * accept (P u) f :=
    continuous_subtype_val.mul (accept_continuous hc f)
  have h₃ : Continuous fun u => w * accept (P u) f :=
    continuous_const.mul (accept_continuous hc f)
  have hi := h₂.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hj := h₃.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hk := h₁.integrable_of_hasCompactSupport (μ := volume) (.of_compactSpace _)
  have hsum : Integrable (fun u : unitInterval =>
      max (w - u.val) 0 + u.val * accept (P u) f) volume := hk.add hi
  simp only [slab, cutRisk_affine, sub_mul, ← add_sub_assoc]
  change (∫ u : unitInterval, max (w - u.val) 0 + u.val * accept (P u) f -
    w * accept (P u) f) = _
  rw [integral_sub hsum hj, integral_add hk hi, integral_ramp hw, integral_const_mul, frequency]

theorem slab_shift (hc : ∀ y, Continuous fun u => P u y) (f : A → Bool)
    (hw : w ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    slab P f w = slab P f t + (t - w) ^ 2 / 2 + (t - w) * (frequency P f - t) := by
  rw [slab_formula hc f hw, slab_formula hc f ht]
  ring

end Rati.SLT.Switch
