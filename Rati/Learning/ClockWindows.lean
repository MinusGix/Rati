/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StableFrequency
import Rati.Learning.SlowScore

/-! # Changing clocks and reports in long runs

The late part of a prefix remains a late part under any comparable
clock. Changes in a report that tend to zero also preserve the long
runs. A fixed offset of a diverging normalization clock is harmless.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {T U X Y : ℕ → ℝ} {x y C : ℝ} {f : ℝ → ℝ}

namespace Windows
variable (h : Windows X T x)
include h

theorem change_clock (ht : ∀ i, T i ≤ U i) (hu : ∀ i, U i ≤ C * T i)
    (hp : 0 < C) : Windows X U x := by
  intro ε he δ hd
  refine (h ε he _ (div_pos hd hp)).mono fun k hk => ?_
  obtain ⟨i, hi, hh, hx⟩ := hk
  refine ⟨i, hi, (hu i).trans ?_, hx⟩
  have hl := mul_le_mul_of_nonneg_left hh hp.le
  rw [← mul_assoc, mul_div_cancel₀ _ hp.ne'] at hl
  exact hl.trans (mul_le_mul_of_nonneg_left (ht k) hd.le)

theorem transfer (hc : Clock T) (hf : ContinuousAt f x)
    (he : Tendsto (fun i => Y i - f (X i)) atTop (𝓝 0)) : Windows Y T (f x) := by
  intro ε hε δ hδ
  obtain ⟨η, hη, hh⟩ := Metric.continuousAt_iff.mp hf _ (half_pos hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp he _ (half_pos hε))
  have ht := (hc.grow.const_mul_atTop hδ).eventually (eventually_ge_atTop (T N))
  refine ((h _ hη _ hδ).and_eventually ((eventually_ge_atTop N).and ht)).mono fun k hk => ?_
  obtain ⟨i, hi, hu, hv⟩ := hk.1
  refine ⟨max i N, max_le hi hk.2.1, ?_, fun n hn => ?_⟩
  · rw [hc.mono.map_max]
    exact max_le hu hk.2.2
  have h₁ := hN n ((le_max_right _ _).trans hn.1)
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq] at h₁
  have h₂ := hv n ⟨(le_max_left _ _).trans hn.1, hn.2⟩
  rw [← Real.dist_eq] at h₂ ⊢
  exact (dist_triangle _ (f (X n)) _).trans_lt
    ((add_lt_add h₁ (hh h₂)).trans_eq (add_halves _))

theorem congr (hc : Clock T) (he : Tendsto (fun i => Y i - X i) atTop (𝓝 0)) :
    Windows Y T x :=
  h.transfer hc continuousAt_id he

end Windows

private theorem offset_bound {t s : ℝ} (ht : 1 ≤ t) :
    |s / √t - s / √(2 + t)| ≤ 2 * (|s| / t) := by
  have hp := zero_lt_one.trans_le ht
  have hu := le_add_of_nonneg_left (a := t) zero_le_two
  have hv := sqrt_le_sqrt hu
  have he := short_root ht hu (show 2 + t ≤ t + 2 by rw [add_comm])
  rw [div_sub_div _ _ (sqrt_pos.mpr hp).ne' (sqrt_pos.mpr (hp.trans_le hu)).ne',
    mul_comm (√t) s, ← mul_sub, abs_div, abs_mul, abs_mul, abs_of_pos (sqrt_pos.mpr hp),
    abs_of_pos (sqrt_pos.mpr (hp.trans_le hu)),
    abs_of_nonneg (sub_nonneg.mpr hv)]
  rw [← mul_div_assoc, mul_comm 2]
  exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left he (abs_nonneg _)) hp
    (le_trans (mul_self_sqrt hp.le).symm.le (mul_le_mul_of_nonneg_left hv (sqrt_nonneg _)))

theorem remove_offset (ht : Tendsto T atTop atTop)
    (hx : Tendsto (fun n => X n / T n) atTop (𝓝 0)) :
    Tendsto (fun n => X n / √(T n) - X n / √(2 + T n)) atTop (𝓝 0) := by
  have hh := hx.abs.const_mul 2
  rw [abs_zero, mul_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [ht.eventually (eventually_ge_atTop 1)] with i hi
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (zero_lt_one.trans_le hi)]
  exact offset_bound hi

end Rati.Learning.Tube
