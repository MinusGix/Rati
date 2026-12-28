/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NormalThreshold
import Rati.Learning.ScoreCluster

/-! # Joint limiting decisions on a recurrent score history

A single scalar score visits every finite neighborhood. The direct
quadratic report determines the absolute score asymptotically, so
the joint cluster set is a curve, including at its left endpoint.
-/

noncomputable section
namespace Rati.SLT.NormalBand
open Rati.Learning MeasureTheory Filter Set
open scoped Topology

variable {Z D L : ℕ → ℝ} {g : ℝ → ℝ} {x y : ℝ}

def Recurrent (Z : ℕ → ℝ) : Prop := ∀ x, MapClusterPt x atTop Z

theorem IncreasingReport.abs (hg : IncreasingReport g) (x : ℝ) : g |x| = g x := by
  apply le_antisymm <;> exact le_of_not_gt fun h => by simpa using hg.lt.mp h

theorem IncreasingReport.minimum (hg : IncreasingReport g) (x : ℝ) : g 0 ≤ g x := by
  exact le_of_not_gt fun h => (abs_nonneg x).not_gt (by simpa using hg.lt.mp h)

theorem Recurrent.lower (hz : Recurrent Z) (hg : IncreasingReport g)
    (he : Tendsto (fun n => L n - g (Z n)) atTop (𝓝 0)) : LowerLimit L (g 0) := by
  refine LowerLimit.transfer (S := fun n => g (Z n)) ?_ he
  constructor
  · exact fun _ hx => Eventually.of_forall fun n => hx.trans_le (hg.minimum (Z n))
  intro b hb
  exact (hz 0).frequently ((hg.continuous.tendsto _).eventually (gt_mem_nhds hb))

theorem Recurrent.high (hz : Recurrent Z) (hg : IncreasingReport g)
    (he : Tendsto (fun n => L n - g (Z n)) atTop (𝓝 0)) (b : ℝ) :
    ∃ᶠ n in atTop, b < L n := by
  obtain ⟨x, hx⟩ := (hg.top.eventually (eventually_gt_atTop (b + 1))).exists
  have hh : ∃ᶠ n in atTop, b + 1 < g (Z n) :=
    (hz x).frequently ((hg.continuous.tendsto _).eventually (lt_mem_nhds hx))
  refine (hh.and_eventually (he.eventually (lt_mem_nhds (neg_lt_zero.mpr zero_lt_one)))).mono
    fun n hn => ?_
  linarith only [hn.1, hn.2]

theorem direct_report : IncreasingReport (fun z => 1 + z ^ 2) := by
  refine ⟨by fun_prop, fun {x y} => ?_, tendsto_atTop_add_const_left _ 1
    (tendsto_pow_atTop (by decide : (2 : ℕ) ≠ 0))⟩
  rw [add_lt_add_iff_left, sq_lt_sq]

theorem Recurrent.joint (hz : Recurrent Z) (hg : IncreasingReport g)
    (hd : Tendsto (fun n => D n - (1 + Z n ^ 2)) atTop (𝓝 0))
    (hl : Tendsto (fun n => L n - g (Z n)) atTop (𝓝 0)) :
    MapClusterPt (x, y) atTop (fun n => (D n, L n)) ↔
      1 ≤ x ∧ y = g (Real.sqrt (x - 1)) := by
  constructor
  · intro h
    obtain ⟨ψ, hψ, hp⟩ := h.tendsto_subseq
    have ht := hψ.tendsto_atTop
    have h₁ : Tendsto (fun n => D (ψ n)) atTop (𝓝 x) := (continuous_fst.tendsto _).comp hp
    have h₂ : Tendsto (fun n => L (ψ n)) atTop (𝓝 y) := (continuous_snd.tendsto _).comp hp
    have hu : Tendsto (fun n => Z (ψ n) ^ 2) atTop (𝓝 (x - 1)) := by
      have ha := (h₁.sub (hd.comp ht)).sub_const 1
      rw [sub_zero] at ha
      refine ha.congr fun n => ?_
      simp only [Function.comp_apply]
      ring
    have hs := (hg.continuous.tendsto _).comp hu.sqrt
    have hr : Tendsto (fun n => L (ψ n)) atTop (𝓝 (g (Real.sqrt (x - 1)))) := by
      have hh := (hl.comp ht).add hs
      rw [zero_add] at hh
      refine hh.congr fun n => ?_
      simp only [Function.comp_apply, Real.sqrt_sq_eq_abs, hg.abs, sub_add_cancel]
    exact ⟨sub_nonneg.mp (ge_of_tendsto hu (Eventually.of_forall fun _ => sq_nonneg _)),
      tendsto_nhds_unique h₂ hr⟩
  rintro ⟨hx, rfl⟩
  obtain ⟨ψ, hψ, hp⟩ := (hz (Real.sqrt (x - 1))).tendsto_subseq
  have ht := hψ.tendsto_atTop
  have hx' := (hd.comp ht).add ((hp.pow 2).const_add 1)
  rw [Real.sq_sqrt (sub_nonneg.mpr hx), add_sub_cancel, zero_add] at hx'
  have hy' := (hl.comp ht).add ((hg.continuous.tendsto _).comp hp)
  rw [zero_add] at hy'
  refine MapClusterPt.of_comp (φ := ψ) ht (Tendsto.mapClusterPt ?_)
  exact (hx'.prodMk_nhds hy').congr fun n => by simp only [Function.comp_apply, sub_add_cancel]

end Rati.SLT.NormalBand
