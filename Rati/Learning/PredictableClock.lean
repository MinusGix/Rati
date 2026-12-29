/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SelfNormalizedLimit
import Rati.Learning.ChangeWeights
import Rati.Learning.ScoreGrowth

/-! # Replacing realized quadratic variation by a predictable clock

Let x be the observed increments and y² their conditional second
moments. Control the noise x² − y² and its predictable transforms.
Even when the increments of the two clocks are very different,
the logarithmic occupation law is unchanged.
-/

noncomputable section
namespace Rati.Learning.SelfNormalized
open Occupation Real Filter Finset
open scoped Topology

variable {x : ℕ → ℝ} {c : ℝ}
variable {y : ℕ → ℝ}

def noise (x y : ℕ → ℝ) (i : ℕ) := x i ^ 2 - y i ^ 2

def noiseTransform (c : ℝ) (x y : ℕ → ℝ) (k i : ℕ) :=
  (c * value x i) ^ k * (noise x y i / clock x i)

def relativeStep (x y : ℕ → ℝ) (i : ℕ) := y i ^ 2 / clock x i

/-- Standardize by the second moments, with no initial offset. -/
def normalized (x y : ℕ → ℝ) (i : ℕ) :=
  (∑ j ∈ range i, x j) / √(clock y i - 2)

theorem noise_sum (x y : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ range n, noise x y i = clock x n - clock y n := by
  simp only [noise, clock, sum_sub_distrib, add_sub_add_left_eq_sub]

theorem noise_eq (x y : ℕ → ℝ) (i : ℕ) :
    noise x y i / clock x i = jump x i ^ 2 - relativeStep x y i := by
  rw [jump, div_pow, sq_sqrt (clock_pos x i).le, noise, sub_div, relativeStep]

theorem relative_cancel (h : NormalPath x c) (hp : c ≠ 0) (k : ℕ)
    {a : ℝ} (ha : 0 ≤ a)
    (hm : ∀ n, (c * ∑ i ∈ range n, noiseTransform c x y k i) ^ 2 ≤
      clock (transform c x k) n * (a + 3 * log (log (clock (transform c x k) n)))) :
    Tendsto (fun n => (∑ i ∈ range n, value x i ^ k * (jump x i ^ 2 - relativeStep x y i)) /
      mass (tick (jump x)) n) atTop (𝓝 0) := by
  have he := (h.timing.negligible h.control (k := k) (clock_succ (transform c x k))
    (clock_ge _) ha hm).div_const (c * c ^ k)
  rw [zero_div] at he
  refine he.congr fun n => ?_
  simp only [noiseTransform, noise_eq, mul_pow, mul_assoc, ← mul_sum]
  rw [← mul_assoc c, mul_div_assoc (c * c ^ k),
    mul_div_cancel_left₀ _ (mul_ne_zero hp (pow_ne_zero _ hp))]

theorem ratio_of_lil (h : LogClock (clock x) (jump x)) (hp : c ≠ 0)
    (hm : LILUpper (fun n => c * ∑ i ∈ range n, noise x y i) (clock x)) :
    Tendsto (fun n => clock y n / clock x n) atTop (𝓝 1) := by
  have ht := ((hm.sublinear h.grow).div_const c).const_sub 1
  rw [zero_div, sub_zero] at ht
  refine ht.congr fun n => ?_
  rw [noise_sum, mul_div_assoc, mul_div_cancel_left₀ _ hp, sub_div, div_self (h.pos n).ne',
    sub_sub_cancel]

theorem tick_scale (h : LogClock (clock y) (jump y)) (i : ℕ) :
    tick (jump y) i = relativeStep x y i *
      (clock x i / clock y i / (1 + excess (jump y) i)) := by
  have hp : 0 < 1 + excess (jump y) i := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg
      (sub_nonneg.mpr (tick_bounds _ _).2) (tick_nonneg _ _))
  rw [← mul_div_assoc, eq_div_iff hp.ne', tick_mul, relativeStep, div_mul_div_cancel₀
    (clock_pos x i).ne', jump, div_pow, sq_sqrt (h.pos i).le]

theorem normalized_scale (x y : ℕ → ℝ) (i : ℕ) :
    normalized x y i = value x i * √(clock x i / (clock y i - 2)) := by
  have hp := clock_pos x i
  rw [normalized, value, Real.sqrt_div hp.le, div_mul_div_cancel₀ (sqrt_pos.mpr hp).ne']

theorem predictable (h : NormalPath x c) (hb : ∀ i, |y i| ≤ 1)
    (hr : Tendsto (fun i => clock y i / clock x i) atTop (𝓝 1))
    (hm : Weights (relativeStep x y) ∧ HasNormalMoments (relativeStep x y) (value x)) :
    Weights (logStep y) ∧ HasNormalMoments (logStep y) (normalized x y) := by
  have hg : Tendsto (clock y) atTop atTop := by
    refine (hr.pos_mul_atTop zero_lt_one h.timing.grow).congr fun i => ?_
    exact div_mul_cancel₀ _ (clock_pos _ _).ne'
  have hc := log_clock hb hg
  have hu := hr.inv₀ one_ne_zero
  rw [inv_one] at hu
  have hv := hu.div hc.correction one_ne_zero
  rw [div_one] at hv
  have hs := hr.sub (h.timing.grow.const_div_atTop 2)
  rw [sub_zero] at hs
  have he := (hs.inv₀ one_ne_zero).sqrt
  rw [inv_one, sqrt_one] at he
  rw [logStep_eq hc]
  refine hm.2.rescale hm.1 (tick_nonneg _) hv he
    (Eventually.of_forall fun i => ?_) (Eventually.of_forall fun i => ?_)
  · simp only [Pi.div_apply, inv_div]
    exact tick_scale hc i
  · simp only [← sub_div, inv_div]
    exact normalized_scale _ _ _


open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X Y : Ω → ℕ → ℝ}

/-- A line bound using the clock of a dominating increment sequence. -/
def Dominated (P : Measure Ω) (c : ℝ) (X Y : Ω → ℕ → ℝ) :=
  HasLineBound P (fun n ω => c * ∑ i ∈ range n, X ω i) (fun n ω => clock (Y ω) n)

theorem LineBound.dominate (h : LineBound P c X) (hb : ∀ ω i, |X ω i| ≤ |Y ω i|) :
    Dominated P c X Y := by
  intro θ b
  refine le_trans (measureReal_mono ?_) (h θ b)
  rintro ω ⟨n, hn⟩
  have ht : clock (X ω) n ≤ clock (Y ω) n :=
    add_le_add le_rfl (sum_le_sum fun i _ => sq_le_sq.mpr (hb _ _))
  exact ⟨n, le_trans hn (sub_le_sub_left (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right ht (sq_nonneg θ)) zero_le_two) _)⟩

structure PredictablePath (x y : ℕ → ℝ) (c : ℝ) : Prop extends NormalPath x c where
  ratio : Tendsto (fun n => clock y n / clock x n) atTop (𝓝 1)
  weights : Weights (logStep y)
  moments : HasNormalMoments (logStep y) (normalized x y)

/-- The almost sure law on growing paths. No independence of
successive clock increments is needed. -/
theorem ae_predictable (hp : c ≠ 0) (hb : ∀ ω i, |Y ω i| ≤ 1)
    (hd : Dominated P c (fun ω => noise (X ω) (Y ω)) X)
    (ht : ∀ k : ℕ, Dominated P c (fun ω => noiseTransform c (X ω) (Y ω) k)
      (fun ω => transform c (X ω) k)) :
    ∀ᵐ ω ∂P, NormalPath (X ω) c → PredictablePath (X ω) (Y ω) c := by
  have he := ae_all_iff.mpr fun k => HasLineBound.ae_bound (ht k)
    (fun n ω => clock_ge _ _) (by norm_num : (2 : ℝ) < 3)
  filter_upwards [HasLineBound.ae_lil_upper hd (fun n ω => clock_ge _ _), he]
    with ω hl hh h
  have hr := ratio_of_lil h.timing hp (hl h.timing.grow)
  have hn := h.timing.replace_tick h.balance.normal
    (v := relativeStep (X ω) (Y ω)) (fun i => div_nonneg (sq_nonneg _) (clock_pos _ _).le)
    (fun k => by
      obtain ⟨a, ha, hm⟩ := hh k
      exact relative_cancel h hp k ha hm)
  obtain ⟨hw, hm⟩ := predictable h (hb ω) hr hn
  exact ⟨h, hr, hw, hm⟩


theorem noiseTransform_le (h : ∀ i, |noise x y i| ≤ |x i|) (c : ℝ) (k i : ℕ) :
    |noiseTransform c x y k i| ≤ |transform c x k i| := by
  have hp := clock_pos x i
  rw [noiseTransform, transform, jump, abs_mul, abs_mul, abs_div, abs_div,
    abs_of_pos hp, abs_of_pos (sqrt_pos.mpr hp)]
  exact mul_le_mul_of_nonneg_left (div_le_div₀ (abs_nonneg _) (h i)
    (sqrt_pos.mpr hp)
    (sqrt_le_self_iff.mpr (.inr (one_le_two.trans (clock_ge _ _))))) (abs_nonneg _)

end Rati.Learning.SelfNormalized
