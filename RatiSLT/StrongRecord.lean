/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FisherCorrection

/-! # A vanishing mismatch with nonvanishing information per person

Let record lengths increase as the sign becomes weaker.
For a positive limiting exposure r in each record, the
information per unit of exposure tends to (exp(4r)-1)/r.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {m k n : ℕ} {d L : ℝ}

theorem recordFisher_sandwich (m : ℕ) (d : ℝ) :
    exp (4 * info m d / (1 + 4 * d ^ 2)) - 1 ≤ recordFisher m d ∧
      recordFisher m d ≤ exp (4 * info m d) - 1 := by
  refine ⟨?_, recordFisher_upper m d⟩
  have h := (log_ratio_bounds one_pos (by positivity : 0 < 1 + 4 * d ^ 2)).1
  rw [div_one, add_sub_cancel_left] at h
  have hh := exp_le_exp.mpr h
  rw [exp_log (by positivity)] at hh
  have he := le_trans hh ((le_add_of_nonneg_right (sq_nonneg _)).trans (reflected_base_lower d))
  rw [recordFisher_eq, info, mul_left_comm (4 : ℝ), mul_div_assoc, exp_nat_mul]
  exact sub_le_sub (pow_le_pow_left₀ (exp_pos _).le he m) (le_refl _)

variable {r : ℝ}

theorem recordFisher_limit
    (hd : Tendsto S.d atTop (𝓝 0))
    (h : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r)) :
    Tendsto (fun i => recordFisher (S.m i) (S.d i)) atTop (𝓝 (exp (4 * r) - 1)) := by
  have hu := ((h.const_mul 4).rexp).sub_const 1
  have hh := ((hd.pow 2).const_mul 4).const_add 1
  have hl := (((h.const_mul 4).div hh (by norm_num)).rexp).sub_const 1
  norm_num only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
    add_zero, div_one] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu
    (fun i => (recordFisher_sandwich _ _).1) (fun i => (recordFisher_sandwich _ _).2)

def strongEfficiency (r : ℝ) := (exp (4 * r) - 1) / r

theorem strongEfficiency_pos (hr : 0 < r) : 0 < strongEfficiency r :=
  div_pos (sub_pos.mpr (one_lt_exp_iff.mpr (by positivity))) hr

theorem recordFisher_ratio (hr : 0 < r)
    (hd : Tendsto S.d atTop (𝓝 0))
    (h : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r)) :
    Tendsto (fun i => recordFisher (S.m i) (S.d i) / info (S.m i) (S.d i)) atTop
      (𝓝 (strongEfficiency r)) :=
  (recordFisher_limit hd h).div h hr.ne'

theorem Pooled.strong_fisher (hs : Pooled S 1) (hr : 0 < r)
    (hd : Tendsto S.d atTop (𝓝 0))
    (h : Tendsto (fun i => info (S.m i) (S.d i)) atTop (𝓝 r)) :
    S.contaminationFisher ~[atTop] (fun n => strongEfficiency r * S.exposure n) := by
  let w (i : ℕ) : ℝ := S.N i
  let f i := recordFisher (S.m i) (S.d i)
  let g i := strongEfficiency r * info (S.m i) (S.d i)
  have hc := strongEfficiency_pos hr
  have he : f ~[atTop] g := by
    apply isEquivalent_of_tendsto_one
    have hh := (recordFisher_ratio hr hd h).div_const (strongEfficiency r)
    rw [div_self hc.ne'] at hh
    exact hh.congr fun i => by simp only [Pi.div_apply, f, g]; ring
  have hw : w ~[atTop] w := .refl
  have hsum (n) : ∑ i ∈ Finset.range n, (w * g) i = strongEfficiency r * S.exposure n := by
    rw [Schedule.exposure, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  have hu := (hw.mul he).isLittleO.sum_range
    (fun i => mul_nonneg (Nat.cast_nonneg _) (mul_nonneg hc.le (by unfold info; positivity)))
    ((hs.exposure.const_mul_atTop hc).congr fun n => (hsum n).symm)
  have hf (n) : ∑ i ∈ Finset.range n, (w * f) i = S.contaminationFisher n :=
    (S.fisher_sum n).symm
  simp only [Pi.sub_apply, Finset.sum_sub_distrib, hf, hsum] at hu
  exact hu

end Rati.SLT.DiscountProbe.FreshPanel
