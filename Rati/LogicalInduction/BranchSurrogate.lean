/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchTarget
import Rati.LogicalInduction.BranchSurrogateErrors

/-!
# Small surrogate losses can hide unrestricted exploitation

Move each hindsight target toward today's midpoint by a prescribed
fraction of the current width. Fractions below one eighth preserve the
correct prediction and the depth guarantee. This realizes any such
nonnegative sequence as the exact relative error on any fixed path.

A scaled harmonic sequence gives arbitrarily small cumulative squared
relative error and cumulative absolute price error, yet the relative
errors themselves have unbounded total. The example works over ℚ even
on the constant false path.
-/

namespace Rati.LogicalInduction.Branching.Surrogate

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {a ε : R} {u : ℕ → R}

/-- Move the target inward by `u i` times the full width of the interval. -/
def inward (x : Path) (u : ℕ → R) : Market Unit R :=
  fun i => payoff (target R x i () +
    if x i then -(2 * radius R i * u i) else 2 * radius R i * u i)

theorem absolute_error (x : Path) (nn : ∀ i, 0 ≤ u i) (i : ℕ) :
    |target R x i () - inward x u i ()| = 2 * radius R i * u i := by
  have pos := mul_nonneg (by have := radius_pos R i; positivity : 0 ≤ 2 * radius R i) (nn i)
  simp only [inward, payoff, sub_add_cancel_left, abs_neg]
  split <;> simp [abs_of_nonneg pos]

theorem relative_eq (x : Path) (nn : ∀ i, 0 ≤ u i) :
    relative (target R x) (inward x u) = u := by
  funext i
  have pos := radius_pos R i
  rw [relative, absolute_error x nn, mul_div_cancel_left₀ _ (by positivity)]

theorem safe_iff [Archimedean R] (x : Path) (nn : ∀ i, 0 ≤ u i) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (inward x u) ↔ FiniteCost u := by
  rw [target_iff, relative_eq x nn]

/-- The quote stays strictly on the correct side, with at least one
sixth of the interval width between it and either endpoint. -/
theorem position (x : Path) (nn : ∀ i, 0 ≤ u i) (small : ∀ i, u i < 1 / 8) (i : ℕ) :
    (if x i then center R x i < inward x u i () else inward x u i () < center R x i) ∧
      |inward x u i () - center R x i| ≤ 2 / 3 * radius R i := by
  have far : if x i then center R x i + radius R i / 4 ≤ target R x i ()
      else target R x i () ≤ center R x i - radius R i / 4 :=
    side (by omega : i < i + (i + 1)) (possible R x _)
  have width : 0 < 2 * radius R i := by have := radius_pos R i; positivity
  have nonneg := mul_nonneg width.le (nn i)
  have tiny := mul_lt_mul_of_pos_left (small i) width
  have near := abs_le.mp (target_error R x i)
  cases b : x i <;>
    simp only [b, inward, payoff, Bool.false_eq_true, ↓reduceIte, abs_le] at far ⊢ <;>
    refine ⟨?_, ?_, ?_⟩ <;> linarith [near.1, near.2]

theorem correct (x : Path) (nn : ∀ i, 0 ≤ u i) (small : ∀ i, u i < 1 / 8) :
    guess (inward x u) x = x := by
  funext i
  have correctSide := (position x nn small i).1
  cases b : x i <;> simp [b, guess] at correctSide ⊢ <;> linarith

theorem depth (x : Path) (nn : ∀ i, 0 ≤ u i) (small : ∀ i, u i < 1 / 8) (i : ℕ) :
    Centered ((stream R x).atDay i) payoff (inward x u i) 7 := by
  apply interior_depth (p := inward x u i ())
  linarith [(position x nn small i).2, radius_pos R i]

/-- The intervals shrink fast enough for any uniformly small relative
error to have uniformly small total absolute price error. -/
theorem total_absolute (x : Path) (nn : ∀ i, 0 ≤ u i) (cap : ∀ i, u i ≤ a) (n : ℕ) :
    ∑ i ∈ Finset.range n, |target R x i () - inward x u i ()| ≤ 4 * a / 3 := by
  have step (i : ℕ) : |target R x i () - inward x u i ()| ≤
      (8 * a / 3) * (radius R i - radius R (i + 1)) := by
    rw [absolute_error x nn, radius_succ]
    linarith [mul_le_mul_of_nonneg_left (cap i) (radius_pos R i).le]
  refine le_trans (Finset.sum_le_sum (s := Finset.range n) fun i _ => step i) ?_
  rw [← Finset.mul_sum, Finset.sum_range_sub', show radius R 0 = 1 / 2 by simp [radius]]
  linarith [mul_nonneg ((nn 0).trans (cap 0)) (radius_pos R n).le]

/-- Each loss bound holds for the entire history at every horizon. -/
structure SmallLoss (x : Path) (P : Market Unit R) (ε : R) : Prop where
  correct : guess P x = x
  depth : ∀ i, Centered ((stream R x).atDay i) payoff (P i) 7
  tiny : ∀ i, 0 < relative (target R x) P i ∧ relative (target R x) P i < ε
  vanishing : ∀ η : R, 0 < η → ∃ m, ∀ i ≥ m, relative (target R x) P i < η
  quadratic : ∀ n, ∑ i ∈ Finset.range n, relative (target R x) P i ^ 2 < ε
  absolute : ∀ n, ∑ i ∈ Finset.range n, |target R x i () - P i ()| < ε

/-- The relative error on date `i` is exactly `min (ε/2) (1/16) / (i+1)`. -/
def market (x : Path) (ε : R) : Market Unit R :=
  inward x (charge (min (ε / 2) (1 / 16)))

/-- One market meets both arbitrarily small loss budgets and predicts
every bit correctly, yet unrestricted traders can exploit it. -/
theorem small_loss [Archimedean R] (x : Path) (pos : 0 < ε) :
    SmallLoss x (market x ε) ε ∧
    ¬ IsLogicalInductorStream (stream R x) payoff Set.univ (market x ε) := by
  let a := min (ε / 2) (1 / 16)
  have ha : 0 < a := lt_min (half_pos pos) (by norm_num)
  have low : a ≤ ε / 2 := min_le_left ..
  have high : a ≤ 1 / 16 := min_le_right ..
  have nn (i) := (charge_pos ha i).le
  have cap (i) := charge_le ha.le i
  have small (i) : charge a i < 1 / 8 := by linarith [cap i]
  have eq : relative (target R x) (market x ε) = charge a := relative_eq x nn
  refine ⟨⟨Surrogate.correct x nn small, Surrogate.depth x nn small, ?_, ?_, ?_, ?_⟩,
    fun h => infinite_cost ha ((safe_iff x nn).mp h)⟩
  · rw [eq]
    exact fun i => ⟨charge_pos ha i, (cap i).trans_lt (low.trans_lt (half_lt_self pos))⟩
  · rw [eq]
    exact fun _ h => vanishes a h
  · rw [eq]
    intro n
    exact (squares ha n).trans_lt (by linarith [mul_le_mul_of_nonneg_left high ha.le])
  · intro n
    exact (total_absolute x nn cap n).trans_lt (by linarith)

/-- In particular, no uncertainty about the bit sequence and no
irrational prices are needed for this separation. -/
theorem rational_false {ε : ℚ} (pos : 0 < ε) :
    ∃ P, SmallLoss (fun _ => false) P ε ∧
      ¬ IsLogicalInductorStream (stream ℚ (fun _ => false)) payoff Set.univ P :=
  ⟨_, small_loss _ pos⟩

end Rati.LogicalInduction.Branching.Surrogate
