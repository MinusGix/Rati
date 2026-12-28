/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogTail
import RatiSLT.ScoreTail
import RatiSLT.GuardPrice

/-! # Deterministic score cutoffs at high latent odds

The saddle price unit is a power of the reference width. Compare it
to the ordinary probability of the rejected tail, allowing for one
power of log t lost to the gain scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}
variable {K : ℝ} {A : ℕ → ℝ}

theorem price_bound (hn : 1 < atomSize D R n) (hp : 0 < p) (hK : 0 < K)
    (hu : Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) :
    Real.log (time (D n)) * priceUnit D R p n ≤
      Real.sqrt (p / (p + 1)) * (2 * K) ^ (p / 4) *
        (Real.log (time (D n)) ^ (1 + p / 4) / time (D n) ^ (p / 4)) := by
  have ht := time_pos (D n)
  have hl := Real.log_pos hn
  have hr := pos_of_mul_pos_right (hl.trans_le hu) hK.le
  have hd := Real.rpow_le_rpow (by positivity : 0 ≤ 2 * Real.log (atomSize D R n) / time (D n))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hu zero_le_two) ht.le)
    (by positivity : 0 ≤ p / 4)
  rw [priceUnit_eq hn hp]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd
    (Real.sqrt_nonneg _)) hr.le).trans_eq ?_
  rw [← mul_assoc (2 : ℝ), Real.div_rpow (by positivity) ht.le,
    Real.mul_rpow (by positivity) hr.le, Real.rpow_add hr, Real.rpow_one]
  ring

theorem price_tail (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hv : DominantAtom D R) (hp : 0 < p) (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hb : ∀ᶠ n in atTop, 0 ≤ A n)
    (ha : ∀ᶠ n in atTop, A n * Real.sqrt (2 * Real.log (atomSize D R n)) ≤
      inward (Real.sqrt (p / 2)) (time (D n))) {C : ℝ} (hC : 0 ≤ C) :
    ∀ᶠ n in atTop, C * (Real.log (time (D n)) * priceUnit D R p n) <
      P.real {ω | A n ^ 2 < scorePosition D Y (atomSize D R) n ω} := by
  let d := Real.sqrt (p / (p + 1)) * (2 * K) ^ (p / 4)
  have he : Real.sqrt (p / 2) ^ 2 / 2 = p / 4 := by rw [Real.sq_sqrt (by positivity)]; ring
  have hh := log_tail_lower hx hd ht (show 0 < Real.sqrt (p / 2) by positivity)
    (C * d) (1 + p / 4)
  rw [he] at hh
  filter_upwards [hv.grows.eventually (eventually_gt_atTop 1), hu, hb, ha, hh]
    with n hn hi h₁ h₂ ht'
  rw [mul_assoc C] at ht'
  refine ((mul_le_mul_of_nonneg_left (price_bound hn hp hK hi) hC).trans_lt ht').trans_le
    (measureReal_mono ?_)
  intro ω hω
  have hl := mul_pos zero_lt_two (Real.log_pos hn)
  change A n ^ 2 < statistic D Y n ω ^ 2 / (2 * Real.log (atomSize D R n))
  rw [lt_div_iff₀ hl]
  have he' := pow_le_pow_left₀ (mul_nonneg h₁ (Real.sqrt_nonneg _)) h₂ 2
  rw [mul_pow, Real.sq_sqrt hl.le] at he'
  exact he'.trans_lt hω

private theorem transfer_tail {L a U s y v d C : ℝ} (hl : 0 < L) (hc : 0 < a)
    (hu : 0 < U) (hs : 1 / (4 * L) ≤ s) (hy : a * s ≤ y) (hv : y * v ≤ d)
    (ht : (max C 0 * 4 / a) * (L * U) < v) : C < d / U := by
  have hh := mul_lt_mul_of_pos_left ht (by positivity : 0 < a * (1 / (4 * L)))
  have hv' : 0 ≤ v := le_trans (by positivity) ht.le
  rw [lt_div_iff₀ hu]
  refine (mul_le_mul_of_nonneg_right (le_max_left _ 0) hu.le).trans_lt ?_
  refine lt_of_eq_of_lt ?_ (hh.trans_le ((mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hs hc.le).trans hy) hv').trans hv))
  field_simp

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hg : Tendsto (atomSize D (adjustedAtom D R S)) atTop atTop)
    (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hK : 0 < K) (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (hp : 0 < p) (hb : Tendsto A atTop (𝓝 (robustShare p)))
    (ha : ∀ᶠ n in atTop, A n * Real.sqrt (2 * Real.log (atomSize D R n)) ≤
      inward (Real.sqrt (p / 2)) (time (D n)))
include hx hd ht hg hs hK hu hp hb ha

theorem hard_high (C : ℝ) :
    ∀ᶠ n in atTop, 1 / Real.log (time (D n)) ≤ S n →
      C < decisionGap P D Y R S p n (referenceCut D Y R (A n) n) / priceUnit D R p n := by
  obtain ⟨hv, h⟩ := polynomial_atoms ht hg hs hu
  have hm := robustShare_mem hp
  have hl := half_lt_self hm.1
  have hj := half_pos hm.1
  obtain ⟨a, ha', hh⟩ := gain_margin hx hd ht h hs hp
    (show robustShare p / 2 ∈ Ioo (0 : ℝ) 1 from ⟨hj, hl.trans hm.2⟩)
  have h₀ := (hb.eventually (lt_mem_nhds hm.1)).mono fun _ hi => hi.le
  have he := price_tail hx hd ht hv hp hK hu h₀ ha
    (show 0 ≤ max C 0 * 4 / a by positivity)
  have ht' : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  filter_upwards [hh, he, hb.eventually (lt_mem_nhds hl), priceUnit_pos ht hv hp, hv.positive,
    ht'.eventually (eventually_ge_atTop 1), hg.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp hg).eventually (eventually_ge_atTop 1), hs,
    (criticalOdds_zero ht h hp).eventually (ge_mem_nhds zero_lt_one), cutoff_valid ht h hs]
    with n hy ht₀ hb' h₁ hr ht₁ hn hl' hi h₂ hw hρ
  exact transfer_tail (zero_lt_one.trans_le ht₁) ha' h₁
    (contrast_large hw.1 hp h₂ hρ ht₁ (width_log_le hl')) hy
    (gain_tail_lower (hx n) hr.le hi hn hp (pow_le_pow_left₀ hj.le hb'.le 2)) ht₀

end Rati.SLT.DiscountProbe.Local
