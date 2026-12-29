/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeHuber
import RatiSLT.AdaptiveContrast

/-! # Short increments on a growing information clock

Restrict a predictable transform using the information of the original
probe. For every fixed length in information, all sufficiently late
increments have size at most the log of the starting clock. The same
bound works simultaneously on refining grids of transforms.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}
open Tube NormalBand
variable {J : ProbePlan} {C k m : ℕ} {T S : ℕ → ℝ}
open HasLineBound

def restrictTo (H : ProbePlan) (l r : ℝ) (J : ProbePlan) : ProbePlan :=
  ⟨fun n a => if l ≤ H.clock n a ∧ H.clock n a < r then J.pick n a else 0⟩

theorem restrict_clock (hb : H.Bounded) (hl : l < r)
    (hj : ∀ n a, |J.pick n a| ≤ |H.pick n a|) (X : ℕ → Ω → Bool) (n : ℕ) (ω : Ω) :
    (H.restrictTo l r J).timePath X n ω ≤ (r - l + 3) := by
  suffices (H.restrictTo l r J).timePath X n ω ≤ (H.block l r).timePath X n ω by
    apply this.trans
    rw [timePath, clock]
    linarith only [hb.block_upper hl (history X n ω)]
  induction n with
  | zero => simp [timePath, clock, info, strength]
  | succ n ih =>
    rw [time_succ, time_succ]
    apply add_le_add ih
    simp only [restrictTo, block_pick]
    split
    · exact sq_le_sq.mpr (hj _ _)
    exact le_rfl

theorem restrict_contrast (hl : l ≤ H.timePath X i ω) (hr : H.timePath X n ω < r)
    (hi : i ≤ n) (u : ℝ) (J : ProbePlan) :
    H.contrastPath u (H.restrictTo l r J) X n ω - H.contrastPath u (H.restrictTo l r J) X i ω =
      H.contrastPath u J X n ω - H.contrastPath u J X i ω := by
  induction n, hi using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have ht := (H.time_mono X ω (Nat.le_succ n)).trans_lt hr
    have he : (H.restrictTo l r J).pick n (history X n ω) = J.pick n (history X n ω) :=
      ite_eq_left ⟨hl.trans (H.time_mono X ω hn), ht⟩
    simp only [contrast_eq, Finset.sum_range_succ, he] at ih ⊢
    linarith only [ih ht]

theorem contrast_null (H J : ProbePlan) (X : ℕ → Ω → Bool) :
    H.contrastPath 0 J X = J.scorePath 0 X := by
  funext n ω
  simp only [contrastPath, contrast, scorePath, residual, score, scoreTerm, mul_zero]

theorem restrict_score (hl : l ≤ H.timePath X i ω) (hr : H.timePath X n ω < r)
    (hi : i ≤ n) (J : ProbePlan) :
    (H.restrictTo l r J).scorePath 0 X n ω - (H.restrictTo l r J).scorePath 0 X i ω =
      J.scorePath 0 X n ω - J.scorePath 0 X i ω := by
  simpa only [contrast_null] using restrict_contrast hl hr hi 0 J

private theorem grid_small (C : ℕ) :
    ∀ᶠ t : ℝ in atTop,
      ((C : ℝ) + 5) * gridPenalty ⌊t⌋₊ (C + 5) ≤ (log t / 2) ^ 2 := by
  let B := (C : ℝ) + 5
  have hb : 0 < B := by unfold B; positivity
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    tendsto_log_atTop.eventually (eventually_ge_atTop (overhead 2 + log (log B))),
    tendsto_log_atTop.eventually (eventually_ge_atTop (160 * B))] with t ht he hu
  have hp := log_pos (one_lt_two.trans_le ht)
  have hl : log (⌊t⌋₊ + 1 : ℝ) ≤ 2 * log t := by
    rw [two_mul, ← log_mul (by linarith : t ≠ 0) (by linarith : t ≠ 0)]
    exact log_le_log (by positivity) (by nlinarith only [ht, Nat.floor_le (by linarith : 0 ≤ t)])
  change B * gridPenalty ⌊t⌋₊ B ≤ _
  refine (mul_le_mul_of_nonneg_left (show gridPenalty ⌊t⌋₊ B ≤ 40 * log t from ?_) hb.le).trans ?_
  · unfold gridPenalty
    linarith only [hl, he]
  linarith only [mul_le_mul_of_nonneg_right hu hp.le]

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_short_contrast_grid (hx : Follows P H u X) (hb : H.Bounded)
    (J : ℕ → ℕ → ProbePlan) (hj : ∀ k m n a, |(J k m).pick n a| ≤ |H.pick n a|) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ C : ℕ, ∀ᶠ i in atTop,
      let t := H.timePath X i ω
      let k := ⌊t⌋₊
      ∀ m < (k + 1) ^ 2, ∀ n ≥ i, H.timePath X n ω ≤ t + C →
        |H.contrastPath u (J k m) X n ω - H.contrastPath u (J k m) X i ω| ≤ log t := by
  let U (C k m : ℕ) := H.restrictTo k ((k : ℝ) + C + 2) (J k m)
  have he (C : ℕ) := HasLineBound.ae_grid (M := fun k m => H.contrastPath u (U C k m) X)
    (T := fun _ _ => (C : ℝ) + 5)
    (fun k m => (hx.contrast_bound (U C k m)).larger_clock (fun n ω =>
      (restrict_clock hb (l := k) (r := (k : ℝ) + C + 2)
        (by linarith only [Nat.cast_nonneg (α := ℝ) C]) (hj k m) X n ω).trans_eq (by ring)))
    (fun _ _ => by linarith only [Nat.cast_nonneg (α := ℝ) C])
  filter_upwards [ae_all_iff.mpr he] with ω ho ht C
  filter_upwards [ht.eventually (grid_small C),
    (tendsto_nat_floor_atTop.comp ht).eventually (ho C)] with i hi hh
  dsimp only
  intro m hm n hn hu
  let t := H.timePath X i ω
  let k := ⌊t⌋₊
  have hp := zero_lt_two.trans_le (H.time_ge X i ω)
  have hl := log_pos (one_lt_two.trans_le (H.time_ge X i ω))
  have hv (p : ℕ) : |H.contrastPath u (U C k m) X p ω| ≤ log t / 2 :=
    (sq_le_sq₀ (abs_nonneg _) (half_pos hl).le).mp (by rw [sq_abs]; exact (hh m hm p).trans hi)
  rw [← restrict_contrast (Nat.floor_le hp.le) (show H.timePath X n ω < (k : ℝ) + C + 2
    by
      change H.timePath X n ω ≤ t + C at hu
      unfold k
      linarith only [hu, Nat.lt_floor_add_one t]) hn]
  exact (abs_sub _ _).trans ((add_le_add (hv n) (hv i)).trans_eq (add_halves _))

theorem Follows.ae_short_grid (hx : Follows P H 0 X) (hb : H.Bounded)
    (J : ℕ → ℕ → ProbePlan) (hj : ∀ k m n a, |(J k m).pick n a| ≤ |H.pick n a|) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ C : ℕ, ∀ᶠ i in atTop,
      let t := H.timePath X i ω
      let k := ⌊t⌋₊
      ∀ m < (k + 1) ^ 2, ∀ n ≥ i, H.timePath X n ω ≤ t + C →
        |(J k m).scorePath 0 X n ω - (J k m).scorePath 0 X i ω| ≤ log t := by
  simpa only [contrast_null] using hx.ae_short_contrast_grid hb J hj

theorem Follows.ae_short (hx : Follows P H u X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ C : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i,
      H.timePath X n ω ≤ H.timePath X i ω + C →
        |H.scorePath u X n ω - H.scorePath u X i ω| ≤ log (H.timePath X i ω) := by
  filter_upwards [hx.ae_short_contrast_grid hb (fun _ _ => H) (fun _ _ _ _ => le_rfl)]
    with ω ho ht C
  filter_upwards [ho ht C] with i hi using hi 0 (by positivity)

end Rati.SLT.DiscountProbe.ProbePlan
