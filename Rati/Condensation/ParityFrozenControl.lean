/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenStream
import Rati.Learning.CoinConversion

/-!
# A fixed score attaining the limiting obstruction

The first announcement has constant probability. Subtracting a
fixed multiple of its centered indicator reduces the variance of
the estimate based on the second announcement. Choose that
multiple at the endpoint where the ratio is largest.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader

open CountSimulation SampleConversion Filter Topology

def firstChance := star.q / 2

def active := 1 - firstChance

def lastChance (p : ℝ) := secondMass p / 2

def control := lastChance (1 / 2) / active

theorem first_box : firstChance ∈ Icc (0.06 : ℝ) 0.07 := by
  unfold firstChance
  constructor <;> linarith only [q_box.1, q_box.2]

theorem active_box : active ∈ Icc (0.93 : ℝ) 0.94 := by
  unfold active
  constructor <;> linarith only [first_box.1, first_box.2]

theorem active_pos : 0 < active := by linarith only [active_box.1]

theorem last_box {p : ℝ} (hp : p ∈ Icc (0 : ℝ) (1 / 2)) :
    lastChance p ∈ Icc (0.06 : ℝ) 0.07 := by
  unfold lastChance
  constructor <;> linarith only [(mass_box hp).1, (mass_box hp).2]

theorem last_mono : Monotone lastChance := by
  intro x y h
  unfold lastChance secondMass
  linarith only [mul_le_mul_of_nonneg_left h keep_pos.le]

theorem control_box : control ∈ Icc (0 : ℝ) 0.08 := by
  have hu := last_box (by constructor <;> norm_num : (1 : ℝ)/2 ∈ Icc (0 : ℝ) (1 / 2))
  rw [control, mem_Icc, le_div_iff₀ active_pos, div_le_iff₀ active_pos]
  constructor <;> linarith only [hu.1, hu.2, active_box.1]

def controlled (y : Bool × Bool) : ℝ :=
  (star.r / 2 - (if y.2 then 1 else 0) -
    control * ((if y.1 then 1 else 0) - firstChance)) / keep

def residual (d : ℝ) :=
  d*(1-d) + control^2 * firstChance * active - 2 * control * firstChance * d

theorem residual_mono : MonotoneOn residual (Icc (0.06 : ℝ) 0.07) := by
  intro d hd e he h
  have hu := mul_le_mul control_box.2 first_box.2
    (by linarith only [first_box.1]) (by norm_num)
  have hp : 0 ≤ 1 - d - e - 2*control*firstChance := by
    linarith only [hd.2, he.2, hu]
  unfold residual
  linarith only [mul_nonneg (sub_nonneg.mpr h) hp]

theorem residual_end :
    residual (lastChance (1 / 2)) =
      lastChance (1 / 2) * (active - lastChance (1 / 2)) / active := by
  have hh := active_pos
  unfold residual control
  field_simp
  unfold active
  ring

theorem ratio_formula (x : ℝ) :
    ratio x = lastChance x * (active - lastChance x) / active /
      keep ^ 2 / ((1 - x^2) / 4) := by
  unfold ratio scale slope lastChance active firstChance
  rw [show 1 - star.q / 2 = (2 - star.q) / 2 by ring]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

namespace Device

variable (D : Device) (w : Noise)

theorem law_last : D.flagLaw w (false, true) = lastChance w.p := by
  rw [D.second_eq, lastChance, secondMass]
  ring

theorem law_quiet : D.flagLaw w (false, false) = active - lastChance w.p := by
  rw [← D.law_last, D.quiet, D.flag_last]
  rfl

theorem controlled_mean : (D.flagLaw w).expect controlled = D.gateLaw w true := by
  rw [ProbDist.expect, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, D.no_double, D.flag_first, D.law_last, D.law_quiet,
    controlled, D.gate_yes, Bool.false_eq_true, ↓reduceIte]
  have hh := keep_pos
  unfold lastChance secondMass active firstChance
  field_simp
  ring

theorem controlled_variance :
    spread (D.flagLaw w) controlled = residual (lastChance w.p) / keep ^ 2 := by
  have he : (D.flagLaw w).expect controlled = (star.r / 2 - lastChance w.p) / keep := by
    rw [D.controlled_mean, D.gate_yes, ← D.law_last, D.second_eq]
    field_simp [keep_pos.ne']
    ring
  rw [spread_eq, he, ProbDist.expect, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, D.no_double, D.flag_first, D.law_last, D.law_quiet,
    controlled, Bool.false_eq_true, ↓reduceIte]
  have hh := keep_pos
  unfold residual active firstChance
  field_simp
  ring

theorem gate_coinVar : coinVar (D.gates w true) = (1 - w.p ^ 2) / 4 := by
  change coinVar (D.gateLaw w true) = _
  rw [coinVar, D.gate_yes]
  ring

theorem gate_min : 3 / 16 ≤ coinVar (D.gates w true) := by
  rw [D.gate_coinVar]
  nlinarith only [w.pos, w.small]

theorem variance_le :
    spread (D.flags w) controlled ≤ ratio (1 / 2) * coinVar (D.gates w true) := by
  have hu := last_box (by constructor <;> norm_num : (1 : ℝ)/2 ∈ Icc (0 : ℝ) (1 / 2))
  have he := residual_mono (last_box ⟨w.pos.le, w.small.le⟩) hu (last_mono w.small.le)
  have hp : 0 < ratio (1 / 2) := by linarith only [ratio_end.1.1]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (D.gate_min w) hp.le)
  change spread (D.flagLaw w) controlled ≤ _
  rw [D.controlled_variance, ratio_formula, ← residual_end]
  refine (div_le_div_of_nonneg_right he (sq_nonneg keep)).trans_eq ?_
  ring

/-- Sharp in both directions of the equivalence, including
approach to the critical ratio from below. -/
theorem make_gates {M N : ℕ → ℕ} (hn : Tendsto N atTop atTop) :
    Vanishing D.flags D.gates M N ↔ AtLeast M N (ratio (1 / 2)) := by
  constructor
  · intro h c hc ht
    obtain ⟨e,he,hh⟩ := vanishing_iff.mp h
    exact D.necessary_flags hh hn he hc ht
  exact coins controlled (by linarith only [ratio_end.1.1])
    (by norm_num : (0:ℝ) < 3 / 16) D.controlled_mean D.gate_min D.variance_le hn

end Device

end Rati.Condensation.NoisyParity.Masks.Frozen
