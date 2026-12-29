/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeMomentRatio
import RatiSLT.SliceCost

/-! # Integrated likelihoods on empirical probe records

A sublogarithmic squared standardized score makes the direct
evidence negligible relative to the likelihood at zero. This
controls the exceptional slice of a product signal above zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open ProductModel Filter Set ScaleIdentity
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
  {D : Design} {a : (n : ℕ) → Fin n → Bool} {m : ℕ}
  {g w h v : ℝ → ℝ} {s t u c C q : ℝ}

namespace SublogScore
variable (hs : SublogScore D a)
include hs

theorem relative_mass :
    Tendsto (fun n => mass (tilt (D n) (a n)) / root (D n)) atTop (𝓝 0) := by
  have he := (hs.limit.div_const 2).sub_const (1 / 2)
  rw [zero_div, zero_sub] at he
  have ht := (Real.tendsto_exp_atBot.comp
    (he.neg_mul_atTop (by norm_num) hs.log_top)).const_mul (Real.sqrt (2 * Real.pi))
  rw [mul_zero] at ht
  refine ht.congr fun n => ?_
  have hh := log_pos (D n)
  rw [Function.comp_apply, mass, root, Real.sqrt_eq_rpow (time (D n)),
    Real.rpow_def_of_pos (time_pos _),
    sub_mul, div_mul_eq_mul_div, div_mul_cancel₀ _ hh.ne', mul_comm (1 / 2 : ℝ),
    Real.exp_sub, mul_div_assoc]

theorem relative_evidence :
    Tendsto (fun n => evidence (D n) (tilt (D n) (a n)) / root (D n)) atTop (𝓝 0) := by
  have he := hs.evidence_limit zero_lt_one
  simp only [Real.rpow_zero, one_mul] at he
  have ht : Tendsto (fun n => root (D n)) atTop atTop := Real.tendsto_sqrt_atTop.comp hs.grow
  simpa only [sub_div, sub_add_cancel, add_zero] using (he.div_atTop ht).add hs.relative_mass

theorem direct_peak :
    Tendsto (fun n => likelihoods D a n 0 / direct (likelihoods D a n) 1) atTop atTop := by
  have he : Tendsto (fun n => direct (likelihoods D a n) 1 / likelihoods D a n 0)
      atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n =>
      div_pos (direct_pos (hs.concentration.cont n) (hs.concentration.pos n))
        (hs.concentration.pos n 0)⟩
    have hh := hs.relative_evidence.div_const 2
    rw [zero_div] at hh
    refine hh.congr fun n => ?_
    rw [evidence, moment_eq, likelihoods]
    have hp := root_pos (D n)
    have hq := likelihood_pos (D n) (a n) 0
    change 2 * root (D n) / _ * direct _ 1 / root (D n) / 2 = _
    field_simp
  exact (tendsto_inv_nhdsGT_zero.comp he).congr fun n => inv_div ..

theorem slice_limit : SliceLimit (fun n => sliceWeight (likelihoods D a n)) :=
  hs.concentration.slice_limit hs.direct_peak

end SublogScore
end Rati.SLT.DiscountProbe.Local
