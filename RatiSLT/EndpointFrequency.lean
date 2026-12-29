/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CenterComparison
import RatiSLT.ActionFloor

/-! # The endpoint prevents early switching

When the stake binds, a rule with polynomial risk has
exponentially small endpoint error. Its frequency in Fisher
units cannot undershoot the predicted center by much.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {Z X : A → ℝ} {G m M w b u t a d e K L T U : ℝ} {f : A → Bool}
    {p q : ProbDist A ℝ} {g : A → ℝ} {s v : unitInterval}

theorem ProfileAt.coarse (h : ProfileAt P f G w U m)
    (hc : ∀ y, Continuous fun u => P u y) (hg : 0 < G) (hm : m ∈ Icc 1 G)
    (hs : loss P (centerRule P f G w U m) (G ^ 2) U (m / G) ≤ 1)
    (ha : actionShift P (centerRule P f G w U m) G m ≤ 1) :
    loss P f (G ^ 2) U w ≤ 4 * m ^ 2 := by
  have hn := zero_le_one.trans hm.1
  have hh := (h.comparison hc hg ⟨hn, hm.2⟩).2
  have hb := sub_nonneg.mpr h.gap
  have hb' := sub_le_self m (mul_nonneg hg.le h.valid.1)
  refine hh.trans ?_
  nlinarith only [hs, mul_le_mul_of_nonneg_left ha hb, pow_le_pow_left₀ hb hb' 2,
    hb', hm.1, sq_nonneg (m - 1)]

theorem ProfileAt.budget (h : ProfileAt P f G w U m)
    (hb : G * w < m) (he : 2 ≤ exp (m ^ 2 / 2))
    (hr : loss P f (G ^ 2) U w ≤ 4 * m ^ 2) :
    exp (m ^ 2 / 2) * miss (P 0) f ≤ 8 * m ^ 2 := by
  have hu := (scoreCenter_spec h.stake h.center).2.2.resolve_left hb.ne'
  have hh := (endpoint_part P f (sq_nonneg G) U w).trans hr
  rw [← hu] at hh
  linarith only [hh, mul_le_mul_of_nonneg_right he (miss_nonneg (P 0) f)]

def frequencyError (K G m d : ℝ) :=
  d + m⁻¹ + 8 * windowError K G m m / d + 16 * m ^ 3 * exp (-(m * d / 4))

theorem ProfileAt.floor (h : ProfileAt P f G w U m)
    (hw : ScoreWindow P Z K G m m) (hd : d ∈ Ioc 0 m)
    (hb : G * w < m) (he : 2 ≤ exp (m ^ 2 / 2))
    (hr : loss P f (G ^ 2) U w ≤ 4 * m ^ 2) :
    -actionShift P f G m ≤ frequencyError K G m d := by
  have hn := hw.radius
  refine (hw.action_floor hd f).trans (add_le_add_right ?_ _)
  have hh := mul_le_mul_of_nonneg_left (h.budget hb he hr)
    (by positivity : 0 ≤ 2 * m * exp (-(m * d / 4)))
  rw [frequencyCeiling, sub_eq_add_neg, exp_add]
  linarith only [hh]

end Rati.SLT.Switch
