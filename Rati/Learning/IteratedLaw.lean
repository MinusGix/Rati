/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IteratedBoundary

/-! # A hierarchy of sharp pathwise fluctuations

To prove all real upper bounds on a single probability-one event
it suffices to handle countably many rational penalties. At the
critical coefficient the entire surplus is unbounded above.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}
open Real
variable {f g : ℝ → ℝ} {x y b : ℝ}
variable {p : ℝ} {k : ℕ}

structure IteratedLaw (T A : ℕ → ℝ) : Prop where
  grow : Tendsto T atTop atTop
  upper : ∀ k : ℕ, ∀ p > (1 : ℝ), ∀ c : ℝ, ∀ᶠ n in atTop, A n < iterated k p (T n) + c
  critical : ∀ k : ℕ, ∀ c : ℝ, ∃ᶠ n in atTop, iterated k 1 (T n) + c < A n

namespace IteratedLaw

theorem of_rat (ht : Tendsto T atTop atTop)
    (h : ∀ k : ℕ, ∀ p : {q : ℚ // 1 ≤ (q : ℝ)}, CrossingLaw (iterated k p.val) T A) :
    IteratedLaw T A := by
  refine ⟨ht, fun k p hp c => ?_, fun k c => ?_⟩
  · obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hp
    have hh := (h k ⟨q, hq.le⟩).upper ((iterated_iff k (zero_lt_one.trans hq).le).mpr hq) c
    filter_upwards [hh, ((layer_top k).comp ht).eventually
      (eventually_ge_atTop 0)] with n hn ht'
    exact hn.trans_le (add_le_add (iterated_le k hq'.le ht') le_rfl)
  have he := h k ⟨1, by simp⟩
  rw [Rat.cast_one] at he
  exact he.lower ((iterated_iff k zero_le_one).not.mpr (lt_irrefl _)) c

theorem lower (h : IteratedLaw T A) (k : ℕ) (hp : p ≤ 1) (c : ℝ) :
    ∃ᶠ n in atTop, iterated k p (T n) + c < A n := by
  have ht := ((layer_top k).comp h.grow).eventually (eventually_ge_atTop 0)
  exact ((h.critical k c).and_eventually ht).mono fun n hn =>
    lt_of_le_of_lt (add_le_add (iterated_le k hp hn.2) le_rfl) hn.1

theorem law (h : IteratedLaw T A) (k : ℕ) (hp : 0 ≤ p) :
    CrossingLaw (iterated k p) T A :=
  ⟨fun hu => h.upper k p ((iterated_iff k hp).mp hu),
    fun hu => h.lower k (le_of_not_gt ((iterated_iff k hp).not.mp hu))⟩

theorem transfer (h : IteratedLaw T A) (he : ∀ᶠ n in atTop, |F n - A n| ≤ c) :
    IteratedLaw T F :=
  of_rat h.grow fun k p => (h.law k (zero_le_one.trans p.property)).transfer he

/-- The next logarithm has coefficient two at every depth. -/
theorem correction (h : IteratedLaw T A) (k : ℕ) :
    UpperLimit (fun n => (A n - iterated k 0 (T n)) / layer k (T n)) 2 := by
  have ht : ∀ᶠ n in atTop, 0 < layer k (T n) :=
    ((layer_top k).comp h.grow).eventually (eventually_gt_atTop 0)
  constructor
  · intro b hb
    filter_upwards [h.upper k (b / 2) (by linarith only [hb]) 0, ht] with n hn h₁
    rw [div_lt_iff₀ h₁]
    rw [iterated_eq k (b / 2), mul_div_cancel₀ _ two_ne_zero, add_zero] at hn
    linarith only [hn]
  intro b hb
  refine ((h.critical k 0).and_eventually ht).mono fun n hn => ?_
  obtain ⟨hh, hp⟩ := hn
  rw [iterated_eq k 1, mul_one, add_zero] at hh
  rw [lt_div_iff₀ hp]
  exact (mul_lt_mul_of_pos_right hb hp).trans (lt_sub_iff_add_lt'.mpr hh)

/-- The first correction to the leading boundary has coefficient three. -/
theorem second_order (h : IteratedLaw T A) :
    UpperLimit (fun n => (A n - 2 * scale (T n)) / log (scale (T n))) 3 := by
  have ht := ((layer_top 0).comp h.grow).eventually (eventually_gt_atTop 0)
  constructor
  · intro b hb
    filter_upwards [h.upper 0 ((b - 1) / 2) (by linarith only [hb]) 0, ht] with n hn h₁
    rw [div_lt_iff₀ (show 0 < log (scale (T n)) from h₁)]
    rw [iterated_zero, show 1 + 2 * ((b - 1) / 2) = b by ring] at hn
    linarith only [hn]
  intro b hb
  refine ((h.critical 0 0).and_eventually ht).mono fun n hn => ?_
  obtain ⟨hh, hp⟩ := hn
  change 0 < log (scale (T n)) at hp
  rw [iterated_zero, show (1 : ℝ) + 2 * 1 = 3 by norm_num, add_zero] at hh
  rw [lt_div_iff₀ hp]
  exact (mul_lt_mul_of_pos_right hb hp).trans (lt_sub_iff_add_lt'.mpr hh)

end IteratedLaw

end Rati.Learning.LogEpoch
