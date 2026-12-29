/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CountProfile

/-! # A clock asymptotic to a power of sample size

At the last observation before the clock crosses r, the recent
sample fractions determine the corresponding fractions of r,
uniformly over all those observations.
-/

noncomputable section
namespace Rati.Learning.Tube
open Real Filter Set
open scoped Topology

variable {S T Y Z : ℕ → ℝ} {x y c β ε δ r : ℝ} {f : ℝ → ℝ}
  {i j n m : ℕ}

structure PowerClock (T : ℕ → ℝ) (β c : ℝ) : Prop extends Clock T where
  exponent : 0 < β
  scale : 0 < c
  growth : Tendsto (fun i => T i / (i + 1 : ℝ) ^ β) atTop (𝓝 c)

theorem Clock.last_before (h : Clock T) (hr : T n < r) :
    ∃ m ≥ n, T m < r ∧ r ≤ T (m + 1) := by
  have he := (h.grow.eventually (eventually_ge_atTop r)).exists
  have hl : n < Nat.find he := lt_of_not_ge fun hn =>
    hr.not_ge ((Nat.find_spec he).trans (h.mono hn))
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find he ≠ 0 by omega)
  refine ⟨m, by omega, lt_of_not_ge (Nat.find_min he (by omega)), ?_⟩
  rw [← Nat.succ_eq_add_one, ← hm]
  exact Nat.find_spec he

theorem relative_mem (hj : j < n) : relativeIndex j n ∈ Ioc (0 : ℝ) 1 := by
  have hp : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  rw [relativeIndex]
  exact ⟨by positivity, (div_le_one hp).mpr (by exact_mod_cast Nat.succ_le_of_lt hj)⟩

theorem relative_late (hd : 0 < δ) (n : ℕ) :
    ∀ᶠ k in atTop, ∀ j, δ ≤ relativeIndex j k → n ≤ j := by
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_natCast_atTop_atTop.const_mul_atTop hd).eventually
      (eventually_gt_atTop (n : ℝ))] with k hk he j hj
  have hu := (le_div_iff₀ (Nat.cast_pos.mpr hk)).mp hj
  have : n < j + 1 := by exact_mod_cast (he.trans_le hu)
  exact Nat.le_of_lt_succ this

theorem power_top (hβ : 0 < β) :
    Tendsto (fun n : ℕ => (n + 1 : ℝ) ^ β) atTop atTop :=
  (tendsto_rpow_atTop hβ).comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)

namespace PowerClock
variable (h : PowerClock T β c)
include h

theorem crossing (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ r ∈ Icc (T m) (T (m + 1)), |r / (m + 1 : ℝ) ^ β - c| < ε := by
  have hl := h.growth.add ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (power_top h.exponent))
  rw [add_zero] at hl
  filter_upwards [h.growth.eventually (lt_mem_nhds (sub_lt_self c he)),
    hl.eventually (gt_mem_nhds (lt_add_of_pos_right c he))] with m hm hn r hr
  rw [abs_lt]
  have hp : 0 ≤ (m + 1 : ℝ) ^ β := by positivity
  have ht := div_le_div_of_nonneg_right hr.1 hp
  have hu := div_le_div_of_nonneg_right (hr.2.trans (h.step m)) hp
  rw [add_div] at hu
  constructor <;> linarith only [ht, hu, hm, hn]

theorem relative (hd : 0 < δ) (he : 0 < ε) :
    ∀ᶠ m in atTop, ∀ r ∈ Icc (T m) (T (m + 1)), ∀ j < m + 1, δ ≤ relativeIndex j (m + 1) →
      |T j / r - relativeIndex j (m + 1) ^ β| < ε := by
  have hdv : ContinuousAt (fun p : ℝ × ℝ => p.1 / p.2) (c, c) :=
    continuousAt_fst.div continuousAt_snd h.scale.ne'
  obtain ⟨η, hη, hq⟩ := Metric.continuousAt_iff.mp hdv ε he
  obtain ⟨N, hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp h.growth _ hη)
  filter_upwards [h.crossing hη, (tendsto_add_atTop_nat 1).eventually (relative_late hd N)]
    with m hm hl r hr j hj hv
  have hu := hq (x := (T j / (j + 1 : ℝ) ^ β, r / (m + 1 : ℝ) ^ β)) (by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨hN j (hl j hv), by rw [Real.dist_eq]; exact hm r hr⟩)
  simp only [Real.dist_eq, div_self h.scale.ne'] at hu
  have hr' := (h.pos m).trans_le hr.1
  have hb := relative_mem hj
  have hx := rpow_le_one hb.1.le hb.2 h.exponent.le
  let q := (T j / (j + 1 : ℝ) ^ β) / (r / (m + 1 : ℝ) ^ β)
  have hq' : T j / r = q * relativeIndex j (m + 1) ^ β := by
    rw [relativeIndex, Nat.cast_succ, div_rpow (by positivity) (by positivity)]
    unfold q
    field_simp
  rw [hq', ← sub_one_mul, abs_mul, abs_of_nonneg (rpow_nonneg hb.1.le _)]
  exact (mul_le_of_le_one_right (abs_nonneg _) hx).trans_lt hu

end PowerClock
end Rati.Learning.Tube
