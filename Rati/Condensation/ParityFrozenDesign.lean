/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenNumbers
import Rati.Learning.MixtureComparison

/-!
# Ordered records fitted at any noise above or at the crossing

The word "design" refers to the noise at which an encoder attains
minimum cost. Later experiments use the same encoder.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open Channel.BinaryMixture

structure Design where
  noise : Noise
  high : star.p ≤ noise.p

def threshold : Design := ⟨crossingNoise, le_rfl⟩

namespace Design

variable (a : Design)

def q := Risk.first a.noise
def r := Risk.second a.noise
def sensitivity := a.q * a.r

theorem rates : 0 < a.q ∧ a.q < a.r ∧ a.r ≤ 0.15 :=
  ⟨(pinScore_pinned _ a.high).biases.1, (pinScore_pinned _ a.high).biases.2.1,
    Risk.small a.high⟩

theorem valid :
    0 < a.sensitivity ∧ a.sensitivity ≤ keep ∧ a.sensitivity < a.r / 2 := by
  obtain ⟨l, lt, h⟩ := a.rates
  have hp := l.trans lt
  have hh := marks_le_star a.high
  refine ⟨mul_pos l hp, mul_le_mul hh.1 hh.2 hp.le (l.le.trans hh.1), ?_⟩
  unfold sensitivity
  linarith only [mul_lt_mul_of_pos_right (show a.q < 1/2 from by linarith) hp]

theorem falls {a b : Design} (h : a.noise.p < b.noise.p) :
    b.q < a.q ∧ b.r < a.r ∧ b.sensitivity < a.sensitivity := by
  obtain ⟨hq, hr⟩ := marks_fall a.high h
  have hp := b.rates.1.trans b.rates.2.1
  exact ⟨hq, hr, mul_lt_mul hq hr.le hp a.rates.1.le⟩

/-- The first mark has fixed probability. A gate hit moves a mass
q r from the second mark to silence. -/
def draw (b : Bool) : ProbDist (Bool × Bool) ℝ where
  prob z :=
    if z.1 then
      if z.2 then 0 else a.q / 2
    else if z.2 then a.r / 2 - (if b then a.sensitivity else 0)
    else 1 - a.q / 2 - a.r / 2 + (if b then a.sensitivity else 0)
  nonneg := by
    rintro ⟨i, j⟩
    obtain ⟨hq, lt, hr⟩ := a.rates
    cases i <;> cases j <;> cases b <;> norm_num <;>
      linarith only [hq, lt, hr, a.valid.1, a.valid.2.2]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]
    cases b <;> simp

def post : Channel Bool (Bool × Bool) ℝ := ⟨a.draw⟩

theorem post_tv : tvDist (a.post false) (a.post true) = a.sensitivity := by
  rw [tvDist, Fintype.sum_prod_type]
  simp [post, draw, abs_of_pos a.valid.1]
  ring

theorem post_changes : a.post false ≠ a.post true := by
  intro e
  have h := a.post_tv
  rw [e, tvDist_self] at h
  exact a.valid.1.ne h

theorem extend_post (y : Bool × Bool) : 0 ≤ row a.post (-1) y := by
  rcases y with ⟨i,j⟩
  cases i <;> cases j <;> norm_num [row, post, draw] <;>
    linarith only [a.rates.1, a.rates.2.1, a.rates.2.2, a.valid.1, a.valid.2.1, keep_box.2]

variable {a b : Design}

theorem sensitivity_iff : b.sensitivity ≤ a.sensitivity ↔ a.noise.p ≤ b.noise.p :=
  ⟨fun h => le_of_not_gt fun lt => (falls lt).2.2.not_ge h,
    fun h => by
      rcases h.eq_or_lt with eq|lt
      · simp [sensitivity, q, r, Noise.p_injective eq]
      exact (falls lt).2.2.le⟩

theorem dilute_post (h : a.noise.p ≤ b.noise.p) : a.post.BlackwellDominates b.post := by
  have hq : b.q ≤ a.q := by
    rcases h.eq_or_lt with e|lt
    · simp [q, Noise.p_injective e]
    exact (falls lt).1.le
  have hr : b.r ≤ a.r := by
    rcases h.eq_or_lt with e|lt
    · simp [r, Noise.p_injective e]
    exact (falls lt).2.1.le
  let d := b.sensitivity / a.sensitivity
  have hd : 0 ≤ d := div_nonneg b.valid.1.le a.valid.1.le
  have ho : d ≤ 1 := (div_le_one a.valid.1).mpr (sensitivity_iff.mpr h)
  have he : d * a.sensitivity = b.sensitivity := div_mul_cancel₀ _ a.valid.1.ne'
  refine dilute hd ?_ ?_
  · have eq : d * a.q ≤ b.q := by
      apply le_of_mul_le_mul_right _ (a.rates.1.trans a.rates.2.1)
      rw [mul_assoc]
      exact he.le.trans (mul_le_mul_of_nonneg_left hr b.rates.1.le)
    have er : d * a.r ≤ b.r := by
      apply le_of_mul_le_mul_left _ a.rates.1
      rw [mul_left_comm]
      exact he.le.trans (mul_le_mul_of_nonneg_right hq (b.rates.1.trans b.rates.2.1).le)
    rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [post, draw]
    · have hh := mul_le_of_le_one_left ((a.post false).nonneg (false, false)) ho
      simp [post, draw] at hh
      linarith only [hh, hq, hr]
    all_goals linarith only [eq, er]
  rintro ⟨i,j⟩
  cases i <;> cases j <;> simp [post, draw] <;> linarith only [he]

/-- Evaluate just where an input's second mark would disappear.
An earlier design would already need a negative probability. -/
theorem blocks_return (h : b.noise.p < a.noise.p) :
    ∃ t : ℝ, (∀ y, 0 ≤ row a.post t y) ∧ row b.post t (false, true) < 0 := by
  let t := 1 / (2 * a.q)
  have hx : 2 * a.q * t = 1 := mul_one_div_cancel (by linarith only [a.rates.1])
  have hp : 0 < t := one_div_pos.mpr (by linarith only [a.rates.1])
  have h1 : t * a.sensitivity = a.r/2 := by
    unfold sensitivity
    linarith only [congrArg (fun z => z * a.r) hx]
  have h2 : b.r/2 < t * b.sensitivity := by
    have hv := mul_lt_mul_of_pos_right (falls h).1 hp
    have hl := mul_lt_mul_of_pos_right (show 1/2 < b.q*t by linarith only [hv, hx])
      (b.rates.1.trans b.rates.2.1)
    unfold sensitivity
    linarith only [hl]
  refine ⟨t, ?_, ?_⟩
  · rintro ⟨i,j⟩
    cases i <;> cases j <;> simp [row, post, draw] <;>
      linarith only [h1, a.rates.1, a.rates.2.1, a.rates.2.2]
  simp [row, post, draw]
  linarith only [h2]

end Design

end Rati.Condensation.NoisyParity.Masks.Frozen
