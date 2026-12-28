/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.QuantileCurve
import Rati.Learning.MassShare
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Power laws for a share of the mean

Convergence of contributions below each interior threshold yields
uniform convergence over the whole real line. An inverse result recovers
a moving threshold up to clipping to the support.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {ι Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {F : ι → ℝ → ℝ} {p x : ℝ}

def clipUnit (x : ℝ) := max 0 (min x 1)

theorem clipUnit_mem (x : ℝ) : clipUnit x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩

theorem clipUnit_eq (hx : x ∈ Icc (0 : ℝ) 1) : clipUnit x = x := by
  rw [clipUnit, min_eq_left hx.2, max_eq_right hx.1]

def powerCDF (p x : ℝ) := clipUnit x ^ p

structure PowerCDF (L : Filter ι) (F : ι → ℝ → ℝ) (p : ℝ) : Prop where
  pos : 0 < p
  valid : ∀ᶠ i in L, Monotone (F i) ∧ ∀ x, F i x ∈ Icc (0 : ℝ) 1
  interior : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => F i x) L (𝓝 (x ^ p))

namespace PowerCDF

theorem of_massShare {f X : ι → Ω → ℝ} (hp : 0 < p)
    (hi : ∀ᶠ i in L, Integrable (f i) P ∧ 0 ≤ᵐ[P] f i ∧ 0 < ∫ ω, f i ω ∂P)
    (ht : ∀ x ∈ Ioo (0 : ℝ) 1, Tendsto (fun i => massShare P (f i) {ω | X i ω ≤ x})
      L (𝓝 (x ^ p))) :
    PowerCDF L (fun i x => massShare P (f i) {ω | X i ω ≤ x}) p := by
  refine ⟨hp, ?_, ht⟩
  filter_upwards [hi] with i hi
  exact ⟨fun _ _ hab => massShare_mono hi.1 hi.2.1 fun _ hw => le_trans hw hab,
    fun _ => massShare_mem hi.1 hi.2.1 hi.2.2 _⟩

variable (h : PowerCDF L F p)
include h

theorem quantiles : QuantileCurve L F (powerCDF p) univ := by
  refine ⟨h.valid.mono fun _ hi => ⟨hi.1.monotoneOn _, fun _ _ => hi.2 _⟩, ?_, ?_, ?_⟩
  · intro a _ b _ hab
    exact Real.rpow_le_rpow (clipUnit_mem a).1
      (max_le_max le_rfl (min_le_min hab le_rfl)) h.pos.le
  · intro a _
    exact ⟨Real.rpow_nonneg (clipUnit_mem a).1 _,
      Real.rpow_le_one (clipUnit_mem a).1 (clipUnit_mem a).2 h.pos.le⟩
  intro y hy
  have ht : y ^ p⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hy.1 _, Real.rpow_lt_one hy.1.le hy.2 (inv_pos.mpr h.pos)⟩
  refine ⟨_, mem_univ (y ^ p⁻¹), ?_, ?_⟩
  · rw [powerCDF, clipUnit_eq (Ioo_subset_Icc_self ht), Real.rpow_inv_rpow hy.1.le h.pos.ne']
  rw [powerCDF, clipUnit_eq (Ioo_subset_Icc_self ht)]
  exact h.interior _ ht

theorem uniform : TendstoUniformly F (powerCDF p) L :=
  tendstoUniformlyOn_univ.mp h.quantiles.uniform

theorem track (a : ι → ℝ) :
    Tendsto (fun i => F i (a i) - powerCDF p (a i)) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h.uniform ε hε] with i hi
  rw [Real.dist_eq, sub_zero, abs_sub_comm, ← Real.dist_eq]
  exact hi _

theorem limit_iff {a : ι → ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun i => F i (a i)) L (𝓝 (x ^ p)) ↔
      Tendsto (fun i => clipUnit (a i)) L (𝓝 x) := by
  constructor
  · intro ht
    have he := ht.sub (h.track a)
    simp only [sub_sub_cancel, sub_zero, powerCDF] at he
    have hu := he.rpow_const (p := p⁻¹) (Or.inr (inv_nonneg.mpr h.pos.le))
    simpa only [Real.rpow_rpow_inv hx.1 h.pos.ne',
      fun i => Real.rpow_rpow_inv (clipUnit_mem (a i)).1 h.pos.ne'] using hu
  intro ht
  have hu := (h.track a).add (ht.rpow_const (p := p) (Or.inr h.pos.le))
  simpa only [powerCDF, sub_add_cancel, zero_add] using hu

theorem zero_iff {a : ι → ℝ} (ha : ∀ᶠ i in L, 0 ≤ a i) :
    Tendsto (fun i => F i (a i)) L (𝓝 0) ↔ Tendsto a L (𝓝 0) := by
  have hh := h.limit_iff (a := a) (left_mem_Icc.mpr zero_le_one)
  rw [Real.zero_rpow h.pos.ne'] at hh
  refine hh.trans ⟨fun ht => ht.congr' ?_, fun ht => ht.congr' ?_⟩
  · filter_upwards [ha, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
    have hg : a i ≤ 1 := by
      by_contra! hn
      exact hu.not_ge ((min_eq_right hn.le).symm.trans_le (le_max_right _ _))
    exact clipUnit_eq ⟨hi, hg⟩
  filter_upwards [ha, ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hu
  exact (clipUnit_eq ⟨hi, hu.le⟩).symm

end PowerCDF
end Rati.Learning
