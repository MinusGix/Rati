/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreSmoothing
import RatiSLT.RewardSaddle

/-! # Gain at a reference score scale

The adjusted logarithmic score can be much smaller in the original
units. A gradual decrease in retention preserves a fraction of the
attainable gain proportional to the ratio of log sizes.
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

def scoreFraction (D : Design) (R S : ℕ → ℝ) (n : ℕ) :=
  Real.log (atomSize D (adjustedAtom D R S) n) / Real.log (atomSize D R n)

theorem adjusted_size (hs : 0 ≤ S n)
    (hn : 1 < atomSize D (adjustedAtom D R S) n) :
    atomSize D (adjustedAtom D R S) n ≤ atomSize D R n := by
  have hh : atomSize D (adjustedAtom D R S) n = atomSize D R n / adjustment D S n :=
    (mul_div_assoc _ _ _).symm
  have hp := adjustment_pos hs D
  rw [hh] at hn ⊢
  exact div_le_self ((div_pos_iff_of_pos_right hp).mp (zero_lt_one.trans hn)).le
    (le_add_of_nonneg_right (mul_nonneg hs (allowance_pos _).le))

theorem scoreFraction_mem (hs : 0 ≤ S n)
    (hn : 1 < atomSize D (adjustedAtom D R S) n) :
    scoreFraction D R S n ∈ Ioc (0 : ℝ) 1 := by
  have hh := adjusted_size hs hn
  have hp := Real.log_pos (hn.trans_le hh)
  exact ⟨div_pos (Real.log_pos hn) hp,
    (div_le_one hp).mpr (Real.log_le_log (zero_lt_one.trans hn) hh)⟩

omit [MeasurableSpace Ω] in
theorem scoreFraction_eq (hs : 0 ≤ S n)
    (hn : 1 < atomSize D (adjustedAtom D R S) n) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (ω : Ω) :
    scorePosition D Y (atomSize D R) n ω =
      scoreFraction D R S n * scorePosition D Y (atomSize D (adjustedAtom D R S)) n ω := by
  have hl := Real.log_pos hn
  have hr := Real.log_pos (hn.trans_le (adjusted_size hs hn))
  unfold scorePosition scoreFraction
  field_simp

theorem reward_order (hx : IsProbeSample P (D n) 0 (Y n)) (hr : 0 ≤ R n) (hs : 0 ≤ S n)
    (hv : 1 < atomSize D V n) (hp : 0 < p) :
    OrderedReports P (signalReport D Y R S 0 n) (fullReport D Y R S p n)
      (scorePosition D Y (atomSize D V) n) := by
  have hh := (ranked_reward hx hr hs hp).ordered
  refine ⟨hh.first, hh.second, ?_, fun _ _ he => hh.ordered _ _ ?_⟩
  · exact (measurable_of_finite (fun a => tilt (D n) a ^ 2 /
      (2 * Real.log (atomSize D V n)))).comp hx.joint_law.measurable
  unfold scorePosition statistic tilt at he
  rw [div_le_div_iff_of_pos_right (mul_pos zero_lt_two (Real.log_pos hv)), sq_le_sq,
    abs_div, abs_div, div_le_div_iff_of_pos_right (abs_pos.mpr (root_pos _).ne')] at he
  exact he

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem gain_margin (hp : 0 < p) (hb : b ∈ Ioo (0 : ℝ) 1) :
    ∃ c > 0, ∀ᶠ n in atTop,
      c * gainScale D R S p n ≤ decisionGap P D Y R S p n (gainCut D Y R S n b) := by
  let a := min (powerDeficit p b) (Real.negMulLog b)
  have ha : 0 < a := lt_min (deficit_pos hp hb) (entropy_pos hb)
  have hg := reward_tradeoff hx hd ht h hs hp
  refine ⟨_, half_pos ha, ?_⟩
  filter_upwards [hg.parameter, hg.pos, hg.attain (half_pos ha)] with n hm hn hi
  have hh := (abs_lt.mp (hi _ (Ioo_subset_Icc_self hb)).2).1
  rw [← le_div_iff₀ hn]
  change a / 2 ≤
    scaledGain P (signalReport D Y R S 0 n) (fullReport D Y R S p n) (gainScale D R S p n) _
  have hf : a ≤ gainCurve p (gainWeight D R S p n) b := gain_floor hm p b
  linarith only [hf, hh]

theorem soft_margin (hp : 0 < p) :
    ∃ c > 0, ∀ᶠ n in atTop,
      c * scoreFraction D R S n * gainScale D R S p n ≤
        decisionGap P D Y R S p n (softCut (scorePosition D Y (atomSize D R) n)) := by
  obtain ⟨a, ha, h₁⟩ := gain_margin hx hd ht h hs hp
    (show (1 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  obtain ⟨b, hb, h₂⟩ := gain_margin hx hd ht h hs hp
    (show (2 / 3 : ℝ) ∈ Ioo (0 : ℝ) 1 by constructor <;> norm_num)
  have hc := lt_min ha hb
  refine ⟨min a b / 3, by positivity, ?_⟩
  filter_upwards [original_pos h hs, hs, h.grows.eventually (eventually_gt_atTop 1),
    (reward_tradeoff hx hd ht h hs hp).pos, h₁, h₂] with n hr hi hn hg hl hu
  have ho := reward_order (hx n) hr.le hi hn hp
  have hq := scoreFraction_mem hi hn
  have hh := ho.soft_lower (r := (1 / 3 : ℝ) ^ 2) (s := (2 / 3 : ℝ) ^ 2)
    (Ioc_subset_Icc_self hq) (scoreFraction_eq hi hn Y) (by norm_num) (by norm_num)
    (by norm_num) (mul_pos hc hg).le
    ((mul_le_mul_of_nonneg_right (min_le_left a b) hg.le).trans hl)
    ((mul_le_mul_of_nonneg_right (min_le_right a b) hg.le).trans hu)
  exact le_trans (le_of_eq (by ring)) hh

end Rati.SLT.DiscountProbe.Local
