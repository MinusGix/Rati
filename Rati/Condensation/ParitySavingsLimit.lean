/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityHighNoise

/-!
# A logarithmic expansion for the unrestricted saving

If H = log(1/I), then the saving is 2 I² / (H + log H + 1 + o(1)).
The same limits hold for the pinned priority rule and even the explicit
equal marks. The error in the finite bounds is small enough to distinguish
the constant after the iterated logarithm.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set Filter Topology

/-- The two bounds suffice for any intermediate saving. -/
def InBand (w : Noise → ℝ) : Prop :=
  ∀ n, 31 / 64 ≤ n.p →
    2 * information n * scale n * (1 - 3 * scale n) ≤ w n ∧
    w n ≤ 2 * information n * scale n * (1 + 64 * scale n)

theorem optimum_inBand : InBand saving :=
  fun n h => ⟨saving_lower n h, saving_upper n h⟩

theorem pin_inBand : InBand (fun n => information n - Priority.pinScore n) := by
  intro n high
  obtain ⟨a,b,c,d⟩ := saving_bounds n high
  exact ⟨a.trans b, c.trans d⟩

theorem equalMark_inBand :
    InBand (fun n => information n - Priority.cost n.p (equalMark n) (equalMark n)) := by
  intro n high
  obtain ⟨a,b,c,d⟩ := saving_bounds n high
  exact ⟨a,b.trans (c.trans d)⟩

private def denom (n : Noise) := 1 - log (scale n)

private theorem denom_pos (n : Noise) : 0 < denom n :=
  sub_pos.mpr ((log_neg (scale_mem n).1 (scale_mem n).2).trans zero_lt_one)

private theorem factor (n : Noise) : scale n * denom n = information n :=
  (envelope_eq _).symm.trans (scale_eq n)

private theorem log_info (n : Noise) : -log (information n) = denom n - 1 - log (denom n) := by
  rw [← factor, log_mul (scale_mem n).1.ne' (denom_pos n).ne']
  unfold denom
  ring

variable {w : Noise → ℝ}

private theorem reciprocal (band : InBand w) (n : Noise) (h : 31 / 64 ≤ n.p) :
    -64 * information n ≤ 2 * information n ^ 2 / w n - denom n ∧
      2 * information n ^ 2 / w n - denom n ≤ 4 * information n := by
  have pos := (scale_mem n).1
  have k := info_pos n
  have t := scale_small n h
  obtain ⟨lo,hi⟩ := band n h
  have pw := lt_of_lt_of_le (mul_pos (mul_pos (mul_pos two_pos k) pos)
    (show 0 < 1 - 3 * scale n by linarith)) lo
  have a : 1 - 64 * scale n ≤ 2 * information n * scale n / w n := by
    rw [le_div_iff₀ pw]
    have d := mul_le_mul_of_nonneg_left hi (show 0 ≤ 1 - 64 * scale n by linarith)
    linarith only [d,mul_nonneg k.le (pow_nonneg pos.le 3)]
  have b : 2 * information n * scale n / w n ≤ 1 + 4 * scale n := by
    rw [div_le_iff₀ pw]
    have d := mul_le_mul_of_nonneg_left lo (show 0 ≤ 1 + 4 * scale n by positivity)
    have f := mul_nonneg (mul_nonneg k.le (sq_nonneg (scale n)))
      (show 0 ≤ 1 - 12 * scale n by linarith)
    linarith only [d,f]
  have eq : 2 * information n * scale n / w n * denom n =
      2 * information n ^ 2 / w n := by
    rw [div_mul_eq_mul_div,mul_assoc (2 * information n),factor]
    ring
  constructor <;> linarith only [mul_le_mul_of_nonneg_right a (denom_pos n).le,
    mul_le_mul_of_nonneg_right b (denom_pos n).le,eq,factor n]

variable {ι : Type*} {l : Filter ι} {q : ι → Noise}
  (hp : Tendsto (fun i => (q i).p) l (𝓝 (1 / 2 : ℝ)))

include hp

theorem information_zero : Tendsto (fun i => information (q i)) l (𝓝 0) := by
  have h := (tendsto_const_nhds (x := log 2)).sub
    (binEntropy_continuous.continuousAt.tendsto.comp hp)
  simpa [Function.comp_def,one_div,information] using h

theorem scale_zero : Tendsto (fun i => scale (q i)) l (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (information_zero hp)
    (fun i => (scale_mem (q i)).1.le) (fun i => scale_le (q i))

private theorem denom_infinite : Tendsto (fun i => denom (q i)) l atTop := by
  have t : Tendsto (fun i => scale (q i)) l (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨scale_zero hp,Eventually.of_forall fun i => (scale_mem (q i)).1⟩
  apply tendsto_atTop.2
  intro b
  filter_upwards [(tendsto_log_nhdsGT_zero.comp t).eventually (eventually_le_atBot (1-b))]
    with i hi
  change log (scale (q i)) ≤ 1-b at hi
  unfold denom
  linarith

private theorem log_ratio :
    Tendsto (fun i => -log (information (q i)) / denom (q i)) l (𝓝 1) := by
  have top := denom_infinite hp
  have a := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop top
  have b := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp top
  have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub a).sub b
  rw [sub_zero,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [Function.comp_apply, id_eq]
  rw [log_info, sub_div, sub_div, div_self (denom_pos _).ne']

/-- The reciprocal scale contains the iterated logarithm and the
constant term already, before choosing an optimization problem. -/
theorem scale_expansion :
    Tendsto (fun i => 1 - log (scale (q i)) + log (information (q i)) -
      log (-log (information (q i)))) l (𝓝 1) := by
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub ((log_ratio hp).log one_ne_zero)
  rw [log_one,sub_zero] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have u := neg_pos.mpr (log_neg (info_pos (q i)) (info_lt (q i)))
  rw [log_div u.ne' (denom_pos _).ne']
  change 1 - _ = denom (q i) + _ - _
  linarith only [log_info (q i)]

theorem information_times_depth :
    Tendsto (fun i => information (q i) * (1 - log (scale (q i)))) l (𝓝 0) := by
  have a := continuous_negMulLog.continuousAt.tendsto.comp (information_zero hp)
  have b := a.div (log_ratio hp) one_ne_zero
  rw [negMulLog_zero,zero_div] at b
  refine b.congr' (Eventually.of_forall fun i => ?_)
  have u := neg_pos.mpr (log_neg (info_pos (q i)) (info_lt (q i)))
  change negMulLog _ / _ = information (q i) * denom (q i)
  rw [negMulLog, div_div_eq_mul_div]
  rw [div_eq_iff u.ne']
  ring

/-- The leading constant in the saving is two. -/
theorem InBand.rate (band : InBand w) :
    Tendsto (fun i => w (q i) * -log (information (q i)) / information (q i) ^ 2) l (𝓝 2) := by
  have t := scale_zero hp
  have a := (tendsto_const_nhds (x := (1 : ℝ))).sub (t.const_mul 3)
  have b := (tendsto_const_nhds (x := (1 : ℝ))).add (t.const_mul 64)
  simp only [mul_zero,sub_zero,add_zero] at a b
  have ratio : Tendsto (fun i => w (q i) / (2 * information (q i) * scale (q i))) l (𝓝 1) := by
    have high := hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' a b ?_ ?_
    · filter_upwards [high] with i hi
      rw [le_div_iff₀ (mul_pos (mul_pos two_pos (info_pos _)) (scale_mem _).1),mul_comm]
      exact (band _ hi).1
    · filter_upwards [high] with i hi
      rw [div_le_iff₀ (mul_pos (mul_pos two_pos (info_pos _)) (scale_mem _).1),mul_comm]
      exact (band _ hi).2
  have h := (ratio.mul (log_ratio hp)).const_mul 2
  rw [mul_one,mul_one] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  have a := (scale_mem (q i)).1
  have b := denom_pos (q i)
  dsimp only
  rw [← factor]
  field_simp

/-- The constant term in the reciprocal saving is one, in nats. -/
theorem InBand.expansion (band : InBand w) :
    Tendsto (fun i => 2 * information (q i) ^ 2 / w (q i) + log (information (q i)) -
      log (-log (information (q i)))) l (𝓝 1) := by
  have high := hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)
  have t := information_zero hp
  have a := t.const_mul (-64)
  have b := t.const_mul 4
  rw [mul_zero] at a b
  have rem : Tendsto (fun i => 2 * information (q i) ^ 2 / w (q i) - denom (q i)) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
      (high.mono fun i hi => (reciprocal band _ hi).1)
      (high.mono fun i hi => (reciprocal band _ hi).2)
  have h := rem.add (scale_expansion hp)
  rw [zero_add] at h
  refine h.congr' (Eventually.of_forall fun i => ?_)
  dsimp only [denom]
  ring

end Rati.Condensation.NoisyParity.Masks.Weak
