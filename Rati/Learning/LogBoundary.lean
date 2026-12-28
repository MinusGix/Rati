/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LogEpoch

/-! # A series test for upper boundaries of squared scores

On a growing clock, a bounded change in a squared threshold
only changes the crossing cost by bounded factors. Encode
the resulting path statement with arbitrary constant margins.
-/

noncomputable section
namespace Rati.Learning.LogEpoch
open Set Filter
open scoped Topology

variable {j i : ℕ} {a z t : ℝ} {S T : ℕ → ℝ}
variable {B D : ℝ → ℝ} {A F : ℕ → ℝ} {c : ℝ}

/-- A growing boundary in squared standardized units. -/
structure Boundary (B : ℝ → ℝ) : Prop where
  grow : Tendsto B atTop atTop
  mono : ∃ b, MonotoneOn B (Ici b)

theorem Boundary.add (h : Boundary B) (c : ℝ) : Boundary (fun t => B t + c) := by
  obtain ⟨b, hb⟩ := h.mono
  exact ⟨tendsto_atTop_add_const_right _ c h.grow,
    b, fun _ hx _ hy hxy => add_le_add (hb hx hy hxy) le_rfl⟩

theorem Boundary.sqrt (h : Boundary B) : Boundary (fun t => Real.sqrt (B t)) := by
  obtain ⟨b, hb⟩ := h.mono
  exact ⟨Real.tendsto_sqrt_atTop.comp h.grow, b, fun _ hx _ hy hxy =>
    Real.sqrt_le_sqrt (hb hx hy hxy)⟩

def term (B : ℝ → ℝ) := cost (fun t => Real.sqrt (B t))

def UpperClass (B : ℝ → ℝ) := Summable (term B)

theorem term_eq (h : 0 ≤ B (start j)) :
    term B j = LogEpoch.width j * Real.sqrt (B (start j)) *
      Real.exp (-(B (start j) / 2)) := by
  rw [term, cost, rate, Real.sq_sqrt h]

theorem term_nonneg (B : ℝ → ℝ) (j : ℕ) : 0 ≤ term B j :=
  mul_nonneg (mul_nonneg (width_pos _).le (Real.sqrt_nonneg _)) (Real.exp_pos _).le

theorem UpperClass.add (h : UpperClass B) (ht : Tendsto B atTop atTop) (c : ℝ) :
    UpperClass (fun t => B t + c) := by
  have hs : Summable (term B) := h
  apply (hs.mul_left (2 * Real.exp (-(c / 2)))).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  have he := ht.comp start_top
  filter_upwards [he.eventually (eventually_ge_atTop |c|)] with j hj
  change |c| ≤ B (start j) at hj
  have hp := (abs_nonneg c).trans hj
  have hc : 0 ≤ B (start j) + c := by linarith only [hj, neg_le_abs c]
  have hs : Real.sqrt (B (start j) + c) ≤ 2 * Real.sqrt (B (start j)) := by
    rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt hp]
    linarith only [le_abs_self c, hj, hp]
  rw [Real.norm_of_nonneg (term_nonneg _ _), term_eq hc, term_eq hp,
    show -((B (start j) + c) / 2) = -(c / 2) + -(B (start j) / 2) by ring, Real.exp_add]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs (width_pos j).le)
    (by positivity)).trans_eq (by ring)

theorem Boundary.shift (h : Boundary B) (c : ℝ) :
    UpperClass (fun t => B t + c) ↔ UpperClass B := by
  refine ⟨fun hu => ?_, fun hu => hu.add h.grow c⟩
  simpa only [add_neg_cancel_right] using hu.add (h.add c).grow (-c)

/-- The upper class is avoided eventually by every fixed margin.
In the divergent case every fixed excess recurs. -/
structure CrossingLaw (B : ℝ → ℝ) (T A : ℕ → ℝ) : Prop where
  upper : UpperClass B → ∀ c : ℝ, ∀ᶠ n in atTop, A n < B (T n) + c
  lower : ¬UpperClass B → ∀ c : ℝ, ∃ᶠ n in atTop, B (T n) + c < A n

namespace CrossingLaw

theorem transfer (h : CrossingLaw B T A) (he : ∀ᶠ n in atTop, |F n - A n| ≤ c) :
    CrossingLaw B T F := by
  constructor
  · intro hu b
    filter_upwards [h.upper hu (b - c), he] with n hn he'
    linarith only [hn, (abs_le.mp he').2]
  intro hl b
  refine ((h.lower hl (b + c)).and_eventually he).mono fun n hn => ?_
  linarith only [hn.1, (abs_le.mp hn.2).1]

theorem crosses_iff (h : CrossingLaw B T A) (c : ℝ) :
    (∃ᶠ n in atTop, B (T n) + c < A n) ↔ ¬UpperClass B := by
  refine ⟨fun hf hu => ?_, fun hu => h.lower hu c⟩
  obtain ⟨_, h₁, h₂⟩ := (hf.and_eventually (h.upper hu c)).exists
  exact h₁.not_ge h₂.le

theorem below_iff (h : CrossingLaw B T A) (c : ℝ) :
    (∀ᶠ n in atTop, A n < B (T n) + c) ↔ UpperClass B := by
  refine ⟨fun he => by_contra fun hu => ?_, fun hu => h.upper hu c⟩
  obtain ⟨_, h₁, h₂⟩ := ((h.lower hu c).and_eventually he).exists
  exact h₁.not_ge h₂.le

end CrossingLaw
/-- The exact leading iterated-logarithm boundary. -/
def leading (t : ℝ) := 2 * Real.log (Real.log t)

theorem leading_boundary : Boundary leading := by
  have ht := Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  refine ⟨ht.const_mul_atTop zero_lt_two, 2, fun x hx y _ h => ?_⟩
  have hp := one_lt_two.trans_le (show 2 ≤ x from hx)
  exact mul_le_mul_of_nonneg_left
    (Real.log_le_log (Real.log_pos hp) (Real.log_le_log (zero_lt_one.trans hp) h)) zero_le_two

theorem leading_diverges : ¬UpperClass leading := by
  intro h
  have ht := leading_boundary.grow.comp start_top
  have he := (show Summable (term leading) from h).tendsto_atTop_zero
  obtain ⟨j, hj, hh⟩ := ((ht.eventually (eventually_ge_atTop 1)).and
    (he.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 10)))).exists
  have hp := zero_lt_one.trans_le (show 1 ≤ leading (start j) from hj)
  have hd := width_pos j
  have hr : 1 ≤ Real.sqrt (leading (start j)) := Real.one_le_sqrt.mpr hj
  have hv : Real.exp (leading (start j) / 2) = 10 * width j := by
    rw [leading, mul_div_cancel_left₀ _ two_ne_zero, Real.exp_log
      (Real.log_pos (one_lt_two.trans_le (start_ge j))), start, Real.log_exp]
  rw [term_eq hp.le, Real.exp_neg, hv, ← div_eq_mul_inv, div_lt_div_iff₀
    (by positivity) (by norm_num)] at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hr hd.le]

end Rati.Learning.LogEpoch
