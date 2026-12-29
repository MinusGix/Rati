/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GateIntegral

/-! # The information geometry of a decision threshold

All assumptions concern the observed laws. In particular the
log likelihood variance and the test are needed at each
individual mixture weight, with no uniformity over records.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L : ℝ} {x y : unitInterval}

def divergence (P : unitInterval → ProbDist A ℝ) (x : unitInterval) :=
  klDiv (P x) (P 0)

structure Geometry (P : unitInterval → ProbDist A ℝ) (B k L : ℝ) : Prop where
  positive : ∀ x a, 0 < P x a
  continuous : ∀ a, Continuous fun x => P x a
  growth : ∀ x y : unitInterval, x.val ≤ y.val → y.val ≤ 1 / 2 →
    divergence P y - divergence P x ∈
      Icc (k * B * (y.val ^ 2 - x.val ^ 2)) (L * B * (y.val ^ 2 - x.val ^ 2))
  variance : ∀ x : unitInterval, x.val ≤ 1 / 2 →
    (P x).expect (fun a => (logRatio (P 0) (P x) a - divergence P x) ^ 2) ≤ L * B * x.val ^ 2
  test : ∀ v : unitInterval, v.val ∈ Ioc (0 : ℝ) (1 / 2) → ∃ f : A → Bool,
    (∀ w ≥ 0, cutRisk P f w 0 ≤ w * exp (-divergence P v)) ∧
    ∀ x : unitInterval, cutRisk P f v.val x ≤
      2 * (|x.val - v.val| * exp (-(k * B) * (x.val - v.val) ^ 2))

theorem Geometry.zero (h : Geometry P B k L) : divergence P 0 = 0 := by
  simp [divergence, klDiv, div_self (h.positive 0 _).ne']

theorem Geometry.bounds (h : Geometry P B k L) (hx : x.val ≤ 1 / 2) :
    divergence P x ∈ Icc (k * B * x.val ^ 2) (L * B * x.val ^ 2) := by
  simpa [h.zero] using h.growth 0 x x.property.1 hx

theorem Geometry.strict (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k)
    (hxy : x.val < y.val) (hy : y.val ≤ 1 / 2) :
    divergence P x < divergence P y := by
  have he := sub_pos.mpr (pow_lt_pow_left₀ hxy x.property.1 (by decide : 2 ≠ 0))
  exact sub_pos.mp ((mul_pos (mul_pos hk hb) he).trans_le (h.growth _ _ hxy.le hy).1)

theorem Geometry.continuous_divergence (h : Geometry P B k L) : Continuous (divergence P) := by
  refine continuous_finsetSum _ fun a _ => (h.continuous a).mul ?_
  exact ((h.continuous a).div_const _).log fun x =>
    (div_pos (h.positive _ _) (h.positive _ _)).ne'

end Rati.SLT.Switch
