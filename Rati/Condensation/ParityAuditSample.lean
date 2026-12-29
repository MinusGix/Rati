/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityAudit
import Rati.Learning.DecisionValidation

/-!
# Validating a frozen noisy-parity experiment on fresh labelled data

The five-action menu must be optimized over the entire sample. A
predictor for the other direction must be fixed before validation.
For a coded message use one independently sampled position per
independently encoded block.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

open Validation
variable (n : Noise) (i : Bool) {Y : Type} [Fintype Y] [Nonempty Y]
  (K : Channel State Y ℝ) (f : Y → Bool) (N : ℕ) [NeZero N]

/-- The excesses and the shortfalls may be chosen using the sample. -/
def Valid (r : ℝ) (w : Fin N → State × Y) : Prop :=
  ∀ x g : ℝ, best (test n) w + r ≤ base n + x →
    1 - n.p - g ≤ average (predict i) f w - r →
    (bitChannel n).deficiency K ≤ scale n * x ∧
    K.deficiency (bitChannel n) ≤ (2 * g + (3 - n.p) * scale n * x) / (1 - n.p)

theorem validation {r : ℝ} (p : 0 ≤ r) :
    ((K.joint (prior n)).iid N).chance (fun w => ¬ Valid n i K f N r w) ≤
      2 * Real.exp (-2 * N * r ^ 2) := by
  rw [two_mul]
  refine le_trans ?_ (scores (π := prior n) K f N (bounded n) (predict_unit i) p p)
  apply ProbDist.chance_mono
  intro w e a
  exact e fun _ _ b c => quantitative n i K (a.1.trans b) (c.trans a.2)

theorem confidence {δ : ℝ} (p : δ ∈ Ioc (0 : ℝ) 1) :
    ((K.joint (prior n)).iid N).chance (fun w => ¬ Valid n i K f N (width N δ) w) ≤ δ :=
  (validation n i K f N (Real.sqrt_nonneg _)).trans_eq
    ((two_mul _).trans (budget N p))

omit [Nonempty Y] in
/-- With no repeated labels the empirical menu attains perfect reward.
Such a sample cannot certify that no bet improves on passing. -/
theorem no_repeats (w : Fin N → State × Y)
    (h : Function.Injective fun j => (w j).2) : best (test n) w = 1 := by
  refine interpolates N (bounded n) ?_ w h
  rintro ⟨x, y⟩
  refine ⟨some (if x = y then (!x, !y) else (x, y)), ?_⟩
  cases x <;> cases y <;> norm_num [test]

theorem example_budget :
    Real.exp (-2 * 20000 * (1 / 100 : ℝ) ^ 2) +
      Real.exp (-2 * 20000 * (1 / 100 : ℝ) ^ 2) ≤ 1 / 25 := by
  have p : 50 ≤ Real.exp 4 := by
    apply le_trans _ (Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 4) 8)
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [show -2 * 20000 * (1 / 100 : ℝ) ^ 2 = -4 by norm_num, Real.exp_neg,
    ← two_mul, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
  linarith

/-- Twenty thousand independent validation draws allow one point of
error on each score with at least 96 percent simultaneous coverage. -/
theorem twenty_thousand :
    ((K.joint (prior n)).iid 20000).chance
      (fun w => ¬ Valid n i K f 20000 (1 / 100) w) ≤ 1 / 25 := by
  refine (validation n i K f 20000 (by norm_num : (0 : ℝ) ≤ 1 / 100)).trans ?_
  rw [two_mul]
  simpa only [Nat.cast_ofNat] using example_budget

end Rati.Condensation.NoisyParity.Words.Public.Audit
