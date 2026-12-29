/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.ForecastStorage
import Rati.Math.CompactExtrema

/-!
# A uniform estimate for changing the available forecasts

The observation alphabet can grow. Replacing every forecast by a
nearby distribution changes the optimal quadratic loss by at most
the largest change of a forecast in total absolute distance.
-/

noncomputable section
namespace Rati.Learning.Channel.Forecast
open Set Rati.Math DecisionTest Filter
open scoped Topology

variable {Θ M Y : Type} [Fintype Θ] [Fintype M] [Nonempty M] [Fintype Y]
  (C D : M → ProbDist Θ ℝ)

theorem continuous_nearest : Continuous (nearest C) := by
  unfold nearest finMin
  apply Continuous.finset_inf'_apply
  intro m _
  unfold error
  fun_prop

theorem nearest_zero (p : ProbDist Θ ℝ) :
    nearest C p.prob = 0 ↔ ∃ m, p = C m := by
  constructor
  · obtain ⟨m, e⟩ := finMin_exists fun m => error (C m) p.prob
    exact fun h => ⟨m, (error_zero _ _).mp (e.symm.trans h)⟩
  rintro ⟨m, h⟩
  exact ((finMin_le _ m).trans_eq ((error_zero _ _).mpr h)).antisymm (nearest_nonneg _ _)

theorem nearest_bound (p : ProbDist Θ ℝ) : ‖nearest C p.prob‖ ≤ 1 := by
  rw [Real.norm_of_nonneg (nearest_nonneg _ _)]
  let m := Classical.arbitrary M
  refine (finMin_le _ m).trans ?_
  rw [← gap]
  have t : score p ≤ 1 :=
    (p.expect_mono (fun i => (quadratic_unit i p).2)).trans_eq (p.expect_const _)
  have a : 0 ≤ reward p (offer C) m :=
    (p.expect_const 0).symm.le.trans (p.expect_mono fun i => (quadratic_unit i (C m)).1)
  exact (sub_le_self _ a).trans t

theorem error_shift (p q r : ProbDist Θ ℝ) :
    error q p.prob - error r p.prob ≤ ∑ i, |q i - r i| := by
  rw [error, error, ← sub_div, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have b : |(q i + r i) / 2 - p i| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith only [q.nonneg i, q.le_one i, r.nonneg i, r.le_one i,
      p.nonneg i, p.le_one i]
  rw [show ((p i - q i)^2 - (p i - r i)^2) / 2 =
    (q i - r i) * ((q i + r i) / 2 - p i) by ring]
  exact (le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_right (abs_nonneg _) b))

theorem shift (π : ProbDist Θ ℝ) (K : Channel Θ Y ℝ) {ε : ℝ}
    (b : ∀ m, (∑ i, |C m i - D m i|) ≤ ε) :
    distortion π K C - distortion π K D ≤ ε := by
  rw [distortion, distortion, ← ProbDist.expect_sub]
  refine le_trans ?_ ((K.marginal π).expect_const ε).le
  apply ProbDist.expect_mono
  intro y
  let p := K.reversal π y
  obtain ⟨m, e⟩ := finMin_exists fun m => error (D m) p.prob
  rw [nearest, nearest, e]
  exact (sub_le_sub (finMin_le _ m) le_rfl).trans
    ((error_shift p _ _).trans (b m))

omit [Fintype M] [Nonempty M] in
/-- Passing to a subsequence of countable forecast menus keeps their
labels, even when the same forecast occurs several times. -/
theorem subsequence [Countable M] (U : ℕ → M → ProbDist Θ ℝ) :
    ∃ (C : M → ProbDist Θ ℝ) (φ : ℕ → ℕ), StrictMono φ ∧
      ∀ m i, Tendsto (fun n => U (φ n) m i) atTop (𝓝 (C m i)) := by
  let f (n : ℕ) (m : M) : Simplex Θ :=
    ⟨(U n m).prob, (U n m).nonneg, (U n m).sum_eq_one⟩
  obtain ⟨a, φ, s, t⟩ := CompactSpace.tendsto_subseq f
  refine ⟨fun m => ⟨(a m).1, (a m).2.1, (a m).2.2⟩, φ, s, fun m i => ?_⟩
  exact ((continuous_simplex_apply i).tendsto _).comp (tendsto_pi_nhds.mp t m)

theorem moving {Z : ℕ → Type} [∀ n, Fintype (Z n)] (π : ProbDist Θ ℝ)
    (F : ∀ n, Channel Θ (Z n) ℝ) (U : ℕ → M → ProbDist Θ ℝ)
    (h : ∀ m i, Tendsto (fun n => U n m i) atTop (𝓝 (C m i))) :
    Tendsto (fun n => distortion π (F n) (U n) - distortion π (F n) C) atTop (𝓝 0) := by
  have l (m : M) : Tendsto (fun n => ∑ i, |U n m i - C m i|) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun i _ => ((h m i).sub_const (C m i)).abs
  rw [Metric.tendsto_nhds]
  intro ε e
  have g : ∀ᶠ n in atTop, ∀ m, (∑ i, |U n m i - C m i|) < ε / 2 :=
    eventually_all.mpr fun m => (l m).eventually (gt_mem_nhds (half_pos e))
  filter_upwards [g] with n k
  rw [Real.dist_eq, sub_zero]
  apply lt_of_le_of_lt _ (half_lt_self e)
  apply abs_le.mpr
  constructor
  · rw [neg_le, neg_sub]
    exact shift C (U n) π (F n) fun m => by simpa only [abs_sub_comm] using (k m).le
  exact shift (U n) C π (F n) fun m => (k m).le

end Rati.Learning.Channel.Forecast
