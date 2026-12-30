/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DeficitRate

/-! # Sharp effective bounds for all masses within a KL budget

The outer interval is a sufficient range of candidate masses.
Two feasible masses match both ends on the effective scale.
We keep an explicit upper bound for the robust decision.
-/

noncomputable section
namespace Rati.SLT.BinaryEntropy
open Real Set Filter MeasureTheory
open scoped ENNReal Topology
variable {p q x y a t r : ℝ}
open Switch
variable {T X R : ℕ → ℝ} {u v z b : ℝ}

def forward (p r : ℝ) := {q ∈ Icc (0 : ℝ) 1 | divergence q p ≤ r}

def reverse (p r : ℝ) := {q ∈ Ioo (0 : ℝ) 1 | divergence p q ≤ r}

structure SharpRange (T : ℕ → ℝ) (A : ℕ → Set ℝ) (U : ℕ → ℝ) (u v z : ℝ) : Prop where
  upper : LogRate T U z
  negative : z < 0
  cover : ∃ L : ℕ → ℝ, ProtectedRate T L u v ∧
    ∀ᶠ n in atTop, 0 ≤ L n ∧ A n ⊆ Icc (L n) (U n)
  hit : ∃ L' U' : ℕ → ℝ, ProtectedRate T L' u v ∧ LogRate T U' z ∧
    ∀ᶠ n in atTop, 0 ≤ L' n ∧ L' n ≤ U' n ∧ L' n ∈ A n ∧ U' n ∈ A n

theorem small_mass (ht : Tendsto T atTop atTop) (h : LogRate T X x) (hx : x < 0) :
    ∀ᶠ n in atTop, X n ∈ Ioo (0 : ℝ) 1 ∧ X n ≤ 1 / 2 := by
  filter_upwards [h.positive, (h.vanishes ht hx).eventually_lt_const (half_pos one_pos)]
    with n hn hh using ⟨⟨hn, by linarith⟩, hh.le⟩

def forwardCap (X R : ℕ → ℝ) (n : ℕ) := max (exp 2 * X n) (R n)

theorem forward_range (ht : Tendsto T atTop atTop)
    (hp : LogRate T X x) (hx : x < 0) (hr : LogRate T R b) (hb : b < 0)
    (hd : ProtectedRate T (fun n => deficit (X n) (R n)) u v) :
    SharpRange T (fun n => forward (X n) (R n)) (forwardCap X R) u v (max x b) := by
  have hs := small_mass ht hp hx
  have hh := hr.div (hp.neg_log ht hx)
  rw [sub_zero] at hh
  refine ⟨(hp.mul_fixed ht (exp_pos 2)).maximum hr ht, max_lt hx hb,
    ⟨_, lower_rate ht hd, ?_⟩,
    ⟨_, _, reduce_rate ht hs (hr.positive.mono fun _ hn => hn.le) hd, hp.maximum hh ht, ?_⟩⟩
  · filter_upwards [hs, ht.eventually (eventually_gt_atTop 0)] with n hn he
    have ha : 0 < cutoffSlope u (T n) := mul_pos (lt_max_of_lt_right one_pos) he
    exact ⟨le_max_right _ _, fun _ h =>
      ⟨forward_lower hn.1 hn.2 h.1 h.2 ha, forward_upper hn.1 h.1 h.2⟩⟩
  filter_upwards [hs, hr.positive, (hh.vanishes ht hb).eventually_lt_const one_pos]
    with n hn he hl
  have ha := hn.1.1.le
  have hm := le_min ha (deficit_nonneg (X n) (R n))
  exact ⟨hm, (min_le_left _ _).trans (le_max_left _ _),
    ⟨⟨hm, (min_le_left _ _).trans hn.1.2.le⟩, forward_reduce hn.1 he.le⟩,
    ⟨⟨le_max_of_le_left ha, max_le hn.1.2.le hl.le⟩, forward_raise hn.1 he.le hl.le⟩⟩

end Rati.SLT.BinaryEntropy
