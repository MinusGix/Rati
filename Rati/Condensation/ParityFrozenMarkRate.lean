/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Condensation.ParityFrozenConditional
import Rati.Condensation.ParityFrozenMarked

/-!
# Comparing the gate with a mark to the mark alone

A frequent mark can move the worst case to the opposite end
of the noise interval. Compute both costs from the two conditional
rows, allowing any positive binary mask law.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Frozen
open Rati.Learning Set Real Priority TwoReader
open SampleConversion Filter Topology Channel.MixtureBudget CountSimulation

open SampleConversion.BinarySource

theorem rate_from_fractions {Y : Type} [Fintype Y] {K : Channel Bool Y ℝ}
    {M N : ℕ → ℕ} {u v : ℝ} (hn : Tendsto N atTop atTop)
    (hu : 0 < u) (hv : 0 < v) (h₀ : fraction K 0 = 1 / u)
    (h₁ : fraction K (1 / 2) = 1 / v) :
    Vanishing (K.comp disagreements) disagreements M N ↔ AtLeast M N (max u v) := by
  have he : min (fraction K 0) (fraction K (1/2)) = 1 / max u v := by
    rw [h₀,h₁]
    rcases le_total u v with h|h
    · rw [max_eq_right h,min_eq_right (one_div_le_one_div_of_le hu h)]
    rw [max_eq_left h,min_eq_left (one_div_le_one_div_of_le hv h)]
  have hp : 0 < min (fraction K 0) (fraction K (1/2)) := by rw [he]; positivity
  rw [disagreement_range.sharp hp hn,he,one_div_one_div]

namespace Selection

variable (μ ν : Law Bool) {M N : ℕ → ℕ}

/-- The second private draw is irrelevant to both conditional laws. -/
theorem with_gate (j : Bool) (z : Bool × Bool) :
    rows μ ν label j z =
      if j then
        if z.1 then 0 else if z.2 then μ.p true else 1 - μ.p true
      else if z.2 then 0 else 1 / 2 := by
  classical
  rcases z with ⟨u,v⟩
  cases j <;> cases u <;> cases v <;>
    simp [rows,Channel.comp_apply,conditional,Fintype.sum_prod_type,label,mark,fire,gate,
      bits,complement μ.p,complement ν.p] <;> ring

theorem without_gate (j : Bool) :
    rows μ ν mark j true = if j then μ.p true else 0 := by
  classical
  cases j <;> simp [rows,Channel.comp_apply,conditional,Fintype.sum_prod_type,mark,
    complement ν.p]
  ring

theorem marked_zero : fraction (rows μ ν label) 0 = μ.p true := by
  rw [fraction_zero]
  norm_num [certified,Fintype.sum_prod_type,with_gate]

theorem marked_half : fraction (rows μ ν label) (1 / 2) = 1 / (3 - 2 * μ.p true) := by
  have h : 0 < 3 - 2 * μ.p true := by linarith only [μ.p.le_one true]
  simp only [fraction,Fintype.sum_prod_type,Fintype.sum_bool,Channel.BinaryMixture.row,with_gate,
    Bool.false_eq_true,↓reduceIte,zero_mul,mul_zero,zero_div,add_zero,zero_add]
  rw [show (1 - 1/2) * (1/2) + 1/2 * (1 - μ.p true) = (3 - 2 * μ.p true)/4 by ring]
  field_simp
  ring

theorem alone_zero : fraction (rows μ ν mark) 0 = μ.p true := by
  rw [fraction_zero]
  norm_num [certified,without_gate,complement]

theorem alone_half : fraction (rows μ ν mark) (1 / 2) = μ.p true / (2 - μ.p true) := by
  have h : 0 < 2 - μ.p true := by linarith only [μ.p.le_one true]
  simp only [fraction,Fintype.sum_bool,Channel.BinaryMixture.row,complement,without_gate,
    Bool.false_eq_true,↓reduceIte,zero_mul,one_mul,mul_one,zero_div,sub_zero,zero_add]
  rw [show 1 - 1/2 + 1/2 * (1 - μ.p true) = (2 - μ.p true)/2 by ring]
  field_simp
  ring

theorem all_rates (hn : Tendsto N atTop atTop) :
    Vanishing (record (fun n => law n μ ν) label) disagreements M N ↔
      AtLeast M N (max (1 / μ.p true) (3 - 2 * μ.p true)) := by
  rw [measured]
  exact rate_from_fractions hn (one_div_pos.mpr (μ.pos true))
    (by linarith only [μ.p.le_one true]) (by rw [one_div_one_div,marked_zero])
    (marked_half μ ν)

theorem alone (hn : Tendsto N atTop atTop) :
    Vanishing (record (fun n => law n μ ν) mark) disagreements M N ↔
      AtLeast M N (2 / μ.p true - 1) := by
  have hp := μ.pos true
  have hu := μ.p.le_one true
  have hd : 1 / μ.p true ≤ 2 / μ.p true - 1 := by
    field_simp
    linarith
  rw [measured,← max_eq_right hd]
  refine rate_from_fractions hn (one_div_pos.mpr hp) ((one_div_pos.mpr hp).trans_le hd)
    (by rw [one_div_one_div,alone_zero]) ?_
  rw [alone_half,show 2 / μ.p true - 1 = (2 - μ.p true) / μ.p true by field_simp,
    one_div_div]

end Selection

end Rati.Condensation.NoisyParity.Masks.Frozen
