/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityUniformBound

/-!
# An additive converse for the least useful uniform mask

The cost of missing an announcement gives an absolute rounding
window. Its excess over one tends to zero with the correlation.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

open Rati.Learning TwoReader

/-- The (real-valued) size whose report atoms have mass exactly `scale n`. -/
def sizeCenter (n : Noise) := 1 / (2 * scale n)

variable {n : Noise} {a : ℝ}

private theorem near_gap (h : MarkRange n a)
    (b : envelope a - information n ≤ a ^ 2 * (2 * unitPrice a + 3.81)) :
    a - scale n ≤ 3 * a ^ 2 := by
  have c := envelope_gap (scale_mem n).1 h.pos
  rw [scale_eq] at c
  have d := h.deep
  unfold unitPrice at d b
  by_contra! lt
  linarith only [mul_lt_mul_of_pos_right lt (show 0 < -log a by linarith only [d]),
    b,c,mul_le_mul_of_nonneg_left d (sq_nonneg a),sq_nonneg a]

private theorem log_gap (h : MarkRange n a) (b : a - scale n ≤ 3 * a ^ 2) :
    depth n + log a ≤ 6 * a := by
  have p := (scale_mem n).1
  have t := log_le_sub_one_of_pos (div_pos h.pos p)
  rw [log_div h.pos.ne' p.ne'] at t
  unfold depth
  rw [neg_add_eq_sub]
  refine t.trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ p]
  linarith only [b,mul_le_mul_of_nonneg_left h.upper h.pos.le]

theorem MarkRange.reciprocal (h : MarkRange n a)
    (b : envelope a - information n ≤ a ^ 2 * (2 * unitPrice a + 3.81)) :
    sizeCenter n - 1 - 3 / depth n < 1 / (2 * a) := by
  have p := (scale_mem n).1
  have q := h.pos
  have d := depth_pos n
  have gap := near_gap h b
  have k := mul_le_mul_of_nonneg_left (log_gap h gap) (sub_nonneg.mpr h.lower)
  have u : 2 * a * depth n + 12 * a ≤ 0.01 := by
    linarith only [mul_le_mul_of_nonneg_right h.upper d.le,info_depth n,info_small h.weak,
      h.small,p]
  have cost := mul_le_mul_of_nonneg_left u (sub_nonneg.mpr h.lower)
  have c := envelope_gap p q
  rw [scale_eq] at c
  have t := mul_le_mul_of_nonneg_left h.price_le (sq_nonneg a)
  unfold sizeCenter
  field_simp
  linarith only [gap,k,c,cost,t,b,pow_pos q 2]

variable {U E S : Type} [Fintype U] [Nonempty U] [Fintype E]
    {ρ : Law E} {proj : E → World U U} {s : E → S}

theorem report_reciprocal (U : Type) [Fintype U] [Nonempty U] :
    1 / (2 * reportMass U) = (Fintype.card U : ℝ) := by
  have p : (0 : ℝ) < Fintype.card U := by exact_mod_cast Fintype.card_pos
  unfold reportMass
  field_simp

/-- The full converse includes ties. A nonconstant shared record at
the silence budget forces the size to be above this lower bound. -/
theorem uniform_constant (weak : corr n ≤ 1 / 32)
    (small : (Fintype.card U : ℝ) ≤ sizeCenter n - 1 - 3 / depth n)
    (push : ρ.Push (law n (uniform U) (uniform U)) proj)
    (cheap : objective ρ (fun i => obs i ∘ proj) s ≤ information n) :
    ∃ z, ∀ e, s e = z := by
  by_contra vary
  obtain ⟨z,rare⟩ := dominant_of_nonconstant weak push cheap vary
  let T : UniformModel n U E S := ⟨ρ,proj,push,s,z⟩
  have h := T.eligible_of_objective weak rare cheap
  rw [← report_reciprocal U] at small
  have large : scale n ≤ reportMass U := by
    have k : 1 / (2 * reportMass U) ≤ 1 / (2 * scale n) :=
      small.trans ((sub_le_self _ (div_nonneg (by norm_num) (depth_pos n).le)).trans
        (sub_le_self _ zero_le_one))
    exact le_of_mul_le_mul_left
      ((one_div_le_one_div (by linarith only [reportMass_pos U])
        (by linarith only [(scale_mem n).1])).mp k) zero_lt_two
  obtain ⟨near,b⟩ := T.envelope_bound h large
  exact small.not_gt (near.reciprocal b)

theorem uniform_lower (weak : corr n ≤ 1 / 32)
    (help : CanSave n (uniform U) (uniform U)) :
    sizeCenter n - 1 - 3 / depth n < (Fintype.card U : ℝ) := by
  by_contra! small
  obtain ⟨_,_,_,_,_,_,push,dec,win⟩ := help
  rw [target_of_weak weak] at win
  have cheap := (TwoReader.lower _ dec).trans_lt win
  exact cheap.ne (constant_cost push (uniform_constant weak small push cheap.le))

theorem uniformSize_lower (weak : corr n ≤ 1 / 32) :
    sizeCenter n - 1 - 3 / depth n < (uniformSize n : ℝ) := by
  obtain ⟨_,_,_,e,help⟩ := uniformSize_mem weak
  rw [← e]
  exact uniform_lower weak help

end Rati.Condensation.NoisyParity.Masks.Weak
