/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenControl
import Rati.Learning.ThinnedRate

/-!
# The reverse rate for a growing sample

The first announcement is independent of the parameter. Draw
these positions separately. Conditional on their complement, the
ordered record is binary. Its success probability has an unbiased
score on a single gate observation.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open CountSimulation SampleConversion Filter Topology

def toss (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : ProbDist Bool ℝ :=
  ProbDist.mix x hx.1 hx.2 (ProbDist.dirac false) (ProbDist.dirac true)

theorem toss_yes {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : toss x hx true = x := by simp [toss]

def activity := toss active ⟨active_pos.le, by linarith only [active_box.2]⟩

theorem activity_yes : activity true = active := toss_yes _

def conditionalRate (p : ℝ) := lastChance p / active

theorem conditional_box {x : ℝ} (hx : x ∈ Icc (0 : ℝ) (1 / 2)) :
    conditionalRate x ∈ Icc (0.06 : ℝ) 0.08 := by
  rw [conditionalRate, mem_Icc, le_div_iff₀ active_pos, div_le_iff₀ active_pos]
  constructor <;> linarith only [(last_box hx).1, (last_box hx).2, active_box.1, active_box.2]

def secondary : Channel Noise Bool ℝ :=
  ⟨fun w => toss (conditionalRate w.p) (by
    have he := conditional_box ⟨w.pos.le, w.small.le⟩
    constructor <;> linarith only [he.1, he.2])⟩

theorem secondary_yes (w : Noise) : secondary w true = conditionalRate w.p := by
  have he := conditional_box ⟨w.pos.le, w.small.le⟩
  exact toss_yes (by constructor <;> linarith only [he.1, he.2])

theorem secondary_min (w : Noise) : 0.05 ≤ coinVar (secondary w true) := by
  have hh := conditional_box ⟨w.pos.le, w.small.le⟩
  rw [secondary_yes, coinVar]
  nlinarith only [hh.1, hh.2]

theorem secondary_lower (w : Noise) :
    coinVar (conditionalRate 0) ≤ coinVar (secondary w true) := by
  have hz := conditional_box (by constructor <;> norm_num : (0:ℝ) ∈ Icc (0:ℝ) (1 / 2))
  have hw := conditional_box ⟨w.pos.le, w.small.le⟩
  have hu : conditionalRate 0 ≤ conditionalRate w.p :=
    div_le_div_of_nonneg_right (last_mono w.pos.le) active_pos.le
  rw [secondary_yes, coinVar, coinVar]
  linarith only [mul_nonneg (sub_nonneg.mpr hu)
    (show 0 ≤ 1 - conditionalRate 0 - conditionalRate w.p by linarith only [hz.2, hw.2])]

def back (x : Bool) := (star.r / 2 - keep * CountSimulation.hit x) / active

def unitCost := 1 / ratio 0 / active

theorem ratio_zero_pos : 0 < ratio 0 := by linarith only [ratio_end.2.1]

theorem unit_pos : 0 < unitCost :=
  div_pos (one_div_pos.mpr ratio_zero_pos) active_pos

theorem unit_identity :
    unitCost * coinVar (conditionalRate 0) = (keep / active)^2 * (1 / 4) := by
  have he := last_box (by constructor <;> norm_num : (0:ℝ) ∈ Icc (0:ℝ) (1 / 2))
  have hh : 0 < active - lastChance 0 := by linarith only [he.2, active_box.1]
  have hp : 0 < lastChance 0 := by linarith only [he.1]
  have ha := active_pos
  have hk := keep_pos
  rw [unitCost, ratio_formula, coinVar, conditionalRate]
  norm_num
  field_simp

namespace Device

variable (D : Device) (w : Noise)

theorem back_mean : (D.gates w).expect back = secondary w true := by
  change (D.gateLaw w).expect back = _
  rw [ProbDist.expect, Fintype.sum_bool, D.gate_no, D.gate_yes, secondary_yes]
  simp only [back, CountSimulation.hit, Bool.false_eq_true, ↓reduceIte,
    conditionalRate, lastChance, secondMass]
  ring

theorem back_variance : spread (D.gates w) back =
    (keep / active) ^ 2 * coinVar (D.gates w true) := by
  rw [spread, ProbDist.expect, ProbDist.expect, Fintype.sum_bool, Fintype.sum_bool,
    complement (D.gates w)]
  simp only [back, CountSimulation.hit, coinVar, Bool.false_eq_true, ↓reduceIte]
  ring

theorem back_bound :
    spread (D.gates w) back ≤ unitCost * coinVar (secondary w true) := by
  rw [D.back_variance]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (secondary_lower w) unit_pos.le)
  rw [unit_identity, D.gate_coinVar]
  exact mul_le_mul_of_nonneg_left (by linarith only [sq_nonneg w.p]) (sq_nonneg _)

theorem thin_eq :
    thin activity (true, false) (fun y => (false,y)) secondary = D.flags := by
  ext x y
  have he : active * conditionalRate x.p = lastChance x.p :=
    mul_div_cancel₀ _ active_pos.ne'
  have hf : activity false = firstChance := by
    rw [complement, activity_yes, active]
    ring
  change ((activity.prod (secondary x)).map (expose (true,false) (fun z => (false,z)))) y =
    D.flagLaw x y
  rcases y with ⟨a,b⟩
  cases a <;> cases b <;> norm_num [expose, ProbDist.map_apply, Fintype.sum_prod_type,
    hf, activity_yes, complement (secondary x), secondary_yes,
    D.flag_first, D.law_last, D.law_quiet, D.no_double, firstChance, mul_sub, he]

/-- The exact asymptotic price of a public ordered record in gates. -/
theorem make_flags {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing D.gates D.flags M N ↔ AtLeast M N (1 / ratio 0) := by
  constructor
  · intro h c hc ht
    obtain ⟨e,he,hh⟩ := vanishing_iff.mp h
    exact D.necessary_gates hh hn he hc ((lt_div_iff₀ ratio_zero_pos).mp ht)
  intro h
  rw [← D.thin_eq]
  refine thinning _ _ _ _ _ (r := unitCost) ?_ (by rw [activity_yes]; exact active_pos) hn ?_
  · intro J hj
    exact coins back unit_pos (by norm_num : (0:ℝ) < 0.05) D.back_mean secondary_min
      D.back_bound hj
  rwa [activity_yes, unitCost, div_mul_cancel₀ _ active_pos.ne']

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
