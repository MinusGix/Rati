/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeSampling
import RatiSLT.MovingPowers

/-! # Simulating the data responsible for a posterior cost

First sample a parameter according to the cost-weighted prior restricted
to the moving loss ball. Then draw the record under this parameter.
The joint law approximates the sampling law tilted by posterior cost
together with a cost-weighted posterior draw, uniformly on all events.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open Rati.Learning
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

/-- Data probability from conditioning the prior on A and simulating. -/
def simulated (P : Measure Ω) (ν : Measure W) (A : Set W) (F : Ω → W → ℝ) (G : Set Ω) :=
  (∫ w in A, ∫ ω in G, F ω w ∂P ∂ν) / ν.real A

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem joint_l1 (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) :
    let ν := weightedPrior μ g
    Tendsto (fun n => (∫ z, |jointKernel (relative μ (R n)) S (F n) z -
      jointRegion {w | K w ≤ 1 / J n} (F n) z| ∂P.prod (ν.restrict S)) /
      laplaceScale (l + r) m (J n)) atTop (𝓝 0) := by
  intro ν
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  refine (hw.cutoff_l1 h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv).congr' ?_
  filter_upwards [he] with n hn
  obtain ⟨D, hf⟩ := hn
  rw [hf.joint_gap hS (relative_finite _ hμ) hν (measurableSet_le hK measurable_const)]
  rfl

theorem joint_uniform (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    let ν := weightedPrior μ g
    let Q := P.prod (ν.restrict S)
    ∀ᶠ n in atTop, ∀ G : Set (Ω × W),
      |massShare Q (jointKernel (relative μ (R n)) S (F n)) G -
        massShare Q (jointRegion {w | K w ≤ 1 / J n} (F n)) G| < ε := by
  intro ν Q
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  have hd := hw.cutoff_l1 h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv
  have hp := hw.leading h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv
  have hv' := (window_volume hv zero_lt_one).comp hw.narrows
  rw [Real.one_rpow, mul_one] at hv'
  have ht := (hd.const_mul 2).div hp hc.ne'
  rw [mul_zero, zero_div] at ht
  filter_upwards [ht.eventually (gt_mem_nhds hε), he, hw.basic,
    hp.eventually (lt_mem_nhds hc), hv'.eventually (lt_mem_nhds hc)] with n hn hf ht hp hv G
  obtain ⟨D, hf⟩ := hf
  have hL : 0 < laplaceScale (l + r) m (J n) := laplaceScale_pos ht.2.1
  have hq : 0 < ν.real (S ∩ {w | K w ≤ 1 / J n}) := by
    exact (zero_mul _).symm.trans_lt ((lt_div_iff₀ hL).mp hv)
  have hy : 0 < ∫ ω, cost (relative μ (R n)) ν S (F n ω) ∂P := by
    simp_rw [fun ω => cost_relative μ ν S (F n ω) ht.2.2.2, integral_const_mul]
    exact (zero_mul _).symm.trans_lt ((lt_div_iff₀ hL).mp hp)
  refine (hf.joint_share hS (relative_finite _ hμ) hν
    (measurableSet_le hK measurable_const) hy hq G).trans_lt ?_
  simp_rw [fun ω => cost_relative μ (weightedPrior μ g) S (F n ω) ht.2.2.2, integral_const_mul]
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ hL.ne'] at hn
  exact hn

theorem record_uniform (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) (hc : 0 < c) {ε : ℝ} (hε : 0 < ε) :
    let ν := weightedPrior μ g
    ∀ᶠ n in atTop, ∀ G : Set Ω,
      |massShare P (fun ω => movingCost μ ν S (R n) (F n ω)) G -
        simulated P ν (S ∩ {w | K w ≤ 1 / J n}) (F n) G| < ε := by
  intro ν
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  filter_upwards [hw.joint_uniform h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv hc hε, he,
    hw.basic] with n hn hf ht G
  obtain ⟨D, hf⟩ := hf
  have hh := hn (G ×ˢ univ)
  have hA : MeasurableSet {w | K w ≤ 1 / J n} := measurableSet_le hK measurable_const
  have hρ := relative_finite (R n) hμ
  rw [massShare, massShare, hf.jointKernel_integral hS hρ hν, hf.jointKernel_total hS hρ hν,
    hf.jointRegion_integral hS hν hA, hf.jointRegion_total hS hν hA] at hh
  simp_rw [fun ω => cost_relative μ (weightedPrior μ g) S (F n ω) ht.2.2.2, integral_const_mul,
    mul_div_mul_left _ _ ht.2.2.2.ne'] at hh
  exact hh

theorem record_limit (h : Regular P S K T F) (htest : HasTests P S U F)
    (hm : HasLLCExponentsOn μ S K l m) (hl : 0 < l)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hν : weightedPrior μ g S ≠ ⊤)
    (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r)
    (hv : HasLLCOn (weightedPrior μ g) S K (l + r) m c) (hc : 0 < c)
    {G : ℕ → Set Ω} {z : ℝ}
    (hs : Tendsto (fun n => simulated P (weightedPrior μ g)
      (S ∩ {w | K w ≤ 1 / J n}) (F n) (G n)) atTop (𝓝 z)) :
    Tendsto (fun n => massShare P (fun ω =>
      movingCost μ (weightedPrior μ g) S (R n) (F n ω)) (G n)) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hw.record_uniform h htest hm hl hS hμ hK h₀ hg hν hB hb hr hv hc (half_pos hε),
    Metric.tendsto_nhds.mp hs _ (half_pos hε)] with n hn hsn
  rw [Real.dist_eq] at hsn ⊢
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add (hn (G n)) hsn).trans_eq (add_halves ε))

end Window
end Rati.SLT.Spike
