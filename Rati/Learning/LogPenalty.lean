/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TailSeries

/-! # A penalty representation of the upper class

In log-log information W, write the squared score boundary as
2W + log W + 2 f(W). A single condensation removes all factors
except the exponential penalty exp(-f(n)).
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

structure Penalty (f : ℝ → ℝ) : Prop where
  bounds : ∀ᶠ x in atTop, 0 ≤ f x ∧ f x ≤ x
  mono : ∃ b, MonotoneOn f (Ici b)

def scale (t : ℝ) := log (log t)

theorem scale_boundary : Boundary scale := by
  refine ⟨tendsto_log_atTop.comp tendsto_log_atTop, 2, fun x hx y _ h => ?_⟩
  have hp := one_lt_two.trans_le (show 2 ≤ x from hx)
  exact log_le_log (Real.log_pos hp) (log_le_log (zero_lt_one.trans hp) h)

def adjusted (f : ℝ → ℝ) (t : ℝ) :=
  2 * scale t + log (scale t) + 2 * f (scale t)

def weight (f : ℝ → ℝ) (x : ℝ) := exp (-(f x))

theorem weight_pos (f : ℝ → ℝ) (x : ℝ) : 0 < weight f x := exp_pos _

def Converges (f : ℝ → ℝ) := Summable fun n : ℕ => weight f n

namespace Penalty

theorem decreasing (h : Penalty f) : DecreasingTail (weight f) := by
  obtain ⟨b, hb⟩ := h.mono
  refine ⟨Eventually.of_forall fun x => (weight_pos _ _).le, ?_⟩
  filter_upwards [eventually_ge_atTop b] with x hx y hy
  exact exp_le_exp.mpr (neg_le_neg (hb hx (hx.trans hy) hy))

theorem range (h : Penalty f) :
    ∀ᶠ t in atTop, scale t ≤ adjusted f t ∧ adjusted f t ≤ 9 * scale t := by
  filter_upwards [scale_boundary.grow.eventually h.bounds,
    scale_boundary.grow.eventually (eventually_ge_atTop 1)] with t ht he
  have hp := zero_lt_one.trans_le he
  unfold adjusted
  constructor <;> linarith only [ht.1, ht.2, he, log_nonneg he, Real.log_le_self hp.le]

theorem boundary (h : Penalty f) : Boundary (adjusted f) := by
  obtain ⟨b, hb⟩ := h.mono
  obtain ⟨c, hc⟩ := scale_boundary.mono
  obtain ⟨d, hd⟩ := eventually_atTop.mp (scale_boundary.grow.eventually
    (eventually_ge_atTop (max b 1)))
  refine ⟨tendsto_atTop_mono' atTop (h.range.mono fun _ ht => ht.1) scale_boundary.grow,
    max c d, fun x hx y _ hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (show max c d ≤ x from hx)
  have he := hc h₁ (h₁.trans hxy) hxy
  obtain ⟨hs, hp⟩ := max_le_iff.mp (hd x h₂)
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left he zero_le_two)
    (log_le_log (zero_lt_one.trans_le hp) he))
    (mul_le_mul_of_nonneg_left (hb hs (hs.trans he) he) zero_le_two)

private theorem factor (f : ℝ → ℝ) (hx : 1 < x) :
    density (adjusted f) x = √(adjusted f (exp x)) / √(log x) * (weight f (log x) / x) := by
  have hp := log_pos hx
  have he : -(adjusted f (exp x) / 2) =
      -(f (log x)) - log x - log (log x) / 2 := by
    rw [adjusted, scale, log_exp]
    ring
  rw [density, he, exp_sub, exp_sub, Real.exp_half, exp_log hp, exp_log (zero_lt_one.trans hx),
    weight]
  ring

theorem compare (h : Penalty f) :
    ∀ᶠ x in atTop, weight f (log x) / x ≤ density (adjusted f) x ∧
      density (adjusted f) x ≤ 3 * (weight f (log x) / x) := by
  filter_upwards [tendsto_exp_atTop.eventually h.range, eventually_gt_atTop 1] with x he hx
  simp only [scale, log_exp] at he
  have hp := log_pos hx
  have hj := sqrt_pos.mpr hp
  have hw := (div_pos (weight_pos f (log x)) (zero_lt_one.trans hx)).le
  rw [factor f hx]
  refine ⟨le_mul_of_one_le_left hw ((one_le_div hj).mpr (sqrt_le_sqrt he.1)),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ hj).mpr ?_) hw⟩
  rw [Real.sqrt_le_left (by positivity), mul_pow, sq_sqrt hp.le]
  norm_num
  exact he.2

theorem upper_iff (h : Penalty f) : UpperClass (adjusted f) ↔ Converges f := by
  rw [h.boundary.series, Converges, ← h.decreasing.remove_log]
  have hh := tendsto_natCast_atTop_atTop.eventually h.compare
  constructor
  · intro hs
    apply hs.of_norm_bounded_eventually
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [hh] with n hn
    rw [Real.norm_of_nonneg (div_nonneg (weight_pos _ _).le (Nat.cast_nonneg _))]
    exact hn.1
  intro hs
  apply (hs.mul_left 3).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hh] with n hn
  rw [density, Real.norm_of_nonneg (mul_nonneg (sqrt_nonneg _) (exp_pos _).le)]
  exact hn.2

end Penalty
theorem log_multiple (p : ℝ) : ∀ᶠ x in atTop, p * log x ≤ x := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul p
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one), eventually_gt_atTop 0] with x h hp
  rw [← mul_div_assoc, id_eq, div_lt_one hp] at h
  exact h.le

/-- An outer logarithm consumes exactly one condensation. -/
def step (f : ℝ → ℝ) (x : ℝ) := log x + f (log x)

theorem Penalty.step (h : Penalty f) : Penalty (LogEpoch.step f) := by
  obtain ⟨b, hb⟩ := h.mono
  constructor
  · filter_upwards [eventually_ge_atTop 1, log_multiple 2,
      tendsto_log_atTop.eventually h.bounds] with x hx he hh
    exact ⟨add_nonneg (log_nonneg hx) hh.1,
      (add_le_add le_rfl hh.2).trans (by rwa [← two_mul])⟩
  obtain ⟨c, hc⟩ := eventually_atTop.mp (tendsto_log_atTop.eventually
    (eventually_ge_atTop b))
  refine ⟨max c 1, fun x hx y _ hxy => ?_⟩
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp (show max c 1 ≤ x from hx)
  have hp := log_le_log (zero_lt_one.trans_le h₂) hxy
  exact add_le_add hp (hb (hc x h₁) (hc y (h₁.trans hxy)) hp)

theorem Penalty.step_iff (h : Penalty f) : Converges (LogEpoch.step f) ↔ Converges f := by
  rw [Converges, Converges, ← h.decreasing.remove_log]
  apply summable_congr_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (0 : ℝ))]
    with n hn
  rw [weight, LogEpoch.step, neg_add_rev, ← sub_eq_add_neg, exp_sub, exp_log hn, weight]

end Rati.Learning.LogEpoch
