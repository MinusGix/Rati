/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformSize
import Rati.Condensation.ParitySavingsLimit

/-!
# The cost of a uniform alphabet near independence

The least alphabet size has the reciprocal expansion of the optimal
saving. In particular its logarithmic correction has constant one.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Filter Topology

theorem uniformSize_remainder (n : Noise) (weak : corr n ≤ 1 / 32) :
    let d := 1 - log (scale n)
    (-96) * (information n * d) ≤ 2 * information n * uniformSize n - d ∧
      2 * information n * uniformSize n - d ≤ 2 * information n := by
  let d := 1 - log (scale n)
  have eq : scale n * d = information n := (envelope_eq _).symm.trans (scale_eq n)
  have pos : 0 < d := sub_pos.mpr ((log_neg (scale_mem n).1 (scale_mem n).2).trans zero_lt_one)
  obtain ⟨l,r⟩ := uniformSize_bounds weak
  have p := congrArg (· * (uniformSize n : ℝ)) eq
  dsimp only at p ⊢
  constructor <;> linarith only [mul_le_mul_of_nonneg_right l.le pos.le,
    mul_le_mul_of_nonneg_right r.le pos.le,eq,p]

/-- Multiplying the optimum saving by the least useful common uniform
size recovers the report information up to a relative error of order I. -/
theorem size_times_saving (n : Noise) (high : 31 / 64 ≤ n.p) :
    1 - 97 * information n ≤ uniformSize n * saving n / information n ∧
      uniformSize n * saving n / information n ≤ 1 + 12 * information n := by
  have weak := weak_of_high n high
  have pos := info_pos n
  have b := scale_sixth weak
  have t := (scale_mem n).1
  have s := scale_small n high
  have z := info_small weak
  obtain ⟨l,r⟩ := uniformSize_bounds weak
  have below : 1 - 97 * information n ≤ 2 * scale n * uniformSize n * (1 - 3 * scale n) := by
    linarith only [mul_le_mul_of_nonneg_right l.le (show 0 ≤ 1 - 3 * scale n by linarith),
      b,t,mul_nonneg pos.le t.le]
  have above : 2 * scale n * uniformSize n * (1 + 64 * scale n) ≤ 1 + 12 * information n := by
    linarith only [mul_le_mul_of_nonneg_right r.le (show 0 ≤ 1 + 64 * scale n by positivity),
      b,t,mul_le_mul_of_nonneg_right s t.le]
  have k : 0 ≤ (uniformSize n : ℝ) := by positivity
  rw [le_div_iff₀ pos,div_le_iff₀ pos]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right below pos.le,
      mul_le_mul_of_nonneg_left (saving_lower n high) k]
  linarith only [mul_le_mul_of_nonneg_right above pos.le,
    mul_le_mul_of_nonneg_left (saving_upper n high) k]

variable {ι : Type*} {l : Filter ι} {q : ι → Noise}
  (hp : Tendsto (fun i => (q i).p) l (𝓝 (1 / 2 : ℝ)))

include hp

theorem eventually_coarse {U : Type} [Fintype U] (μ : Law U) :
    ∀ᶠ i in l, Coarse (q i) μ := by
  apply eventually_all.mpr
  intro u
  have a := (scale_zero hp).const_mul 2
  have b := ((tendsto_const_nhds (x := (1 : ℝ))).sub ((information_zero hp).const_mul 96)).mul_const
    (μ.p u)
  simp only [mul_zero,sub_zero,one_mul] at a b
  exact (a.eventually_lt b (μ.pos u)).mono (fun _ lt => lt.le)

/-- No fixed finite pair can improve on silence arbitrarily near
independence. The extension and all slots may change with the noise. -/
theorem eventually_no_saving {U V : Type} [Fintype U] [Fintype V] (μ : Law U) (ν : Law V) :
    ∀ᶠ i in l, ¬ CanSave (q i) μ ν := by
  filter_upwards [eventually_coarse hp μ,eventually_coarse hp ν,
    hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)] with i a b h
  exact a.no_saving b (weak_of_high _ h)

theorem uniformSize_rate :
    Tendsto (fun i => 2 * scale (q i) * uniformSize (q i)) l (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1 : ℝ))).sub ((information_zero hp).const_mul 96)
  have b := (tendsto_const_nhds (x := (1 : ℝ))).add ((scale_zero hp).const_mul 2)
  simp only [mul_zero,sub_zero,add_zero] at a b
  have high := hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    (high.mono fun _ h => (uniformSize_bounds (weak_of_high _ h)).1.le)
    (high.mono fun _ h => (uniformSize_bounds (weak_of_high _ h)).2.le)

/-- In nats, the least useful uniform size is
(log(1/I) + log log(1/I) + 1 + o(1)) / (2I). -/
theorem uniformSize_expansion :
    Tendsto (fun i => 2 * information (q i) * uniformSize (q i) + log (information (q i)) -
      log (-log (information (q i)))) l (𝓝 1) := by
  have a := (information_times_depth hp).const_mul (-96)
  have b := (information_zero hp).const_mul 2
  rw [mul_zero] at a b
  have high := hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)
  have rem : Tendsto (fun i => 2 * information (q i) * uniformSize (q i) -
      (1 - log (scale (q i)))) l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
      (high.mono fun _ h => (uniformSize_remainder _ (weak_of_high _ h)).1)
      (high.mono fun _ h => (uniformSize_remainder _ (weak_of_high _ h)).2)
  have t := rem.add (scale_expansion hp)
  rw [zero_add] at t
  refine t.congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  ring

theorem size_times_saving_limit :
    Tendsto (fun i => uniformSize (q i) * saving (q i) / information (q i)) l (𝓝 1) := by
  have a := (tendsto_const_nhds (x := (1 : ℝ))).sub ((information_zero hp).const_mul 97)
  have b := (tendsto_const_nhds (x := (1 : ℝ))).add ((information_zero hp).const_mul 12)
  simp only [mul_zero,sub_zero,add_zero] at a b
  have high := hp.eventually_const_le (by norm_num : (31 : ℝ) / 64 < 1 / 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' a b
    (high.mono fun _ h => (size_times_saving _ h).1)
    (high.mono fun _ h => (size_times_saving _ h).2)

end Rati.Condensation.NoisyParity.Masks.Weak
