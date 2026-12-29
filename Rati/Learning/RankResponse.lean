/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankFrequencies

/-! # Responses driven by one uniform rank

A continuous function of the same empirical rank approximates every
report. We can therefore study all subsequential values and the
joint distribution of several reports without extra independence
assumptions.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w q : ℕ → ℝ} {E : Type*} [MetricSpace E] {X : ℕ → E} {f : ℝ → E} {a : E}

structure Response (w q : ℕ → ℝ) (X : ℕ → E) (f : ℝ → E) : Prop where
  weights : Weights w
  calibrated : Calibrated w q
  unit : ∀ i, q i ∈ Icc (0 : ℝ) 1
  cont : ContinuousOn f (Icc 0 1)
  error : Tendsto (fun n => dist (X n) (f (q n))) atTop (𝓝 0)

namespace Response
variable (h : Response w q X f)
include h

theorem along {φ : ℕ → ℕ} (ht : Tendsto φ atTop atTop) (hp : p ∈ Icc (0 : ℝ) 1)
    (he : Tendsto (q ∘ φ) atTop (𝓝 p)) : Tendsto (X ∘ φ) atTop (𝓝 (f p)) := by
  have hh := (h.cont p hp).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨he, Eventually.of_forall (fun _ => h.unit _)⟩)
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(h.error.comp ht).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp hh _ (half_pos hε)] with n hn hm
  exact (dist_triangle _ (f (q (φ n))) _).trans_lt
    ((add_lt_add hn hm).trans_eq (add_halves _))

theorem cluster (a : E) :
    MapClusterPt a atTop X ↔ ∃ p ∈ Icc (0 : ℝ) 1, f p = a := by
  constructor
  · intro ha
    obtain ⟨φ, hφ, ht⟩ := ha.tendsto_subseq
    obtain ⟨p, hp, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := q ∘ φ) (fun _ => h.unit _)
    exact ⟨p, hp, tendsto_nhds_unique
      (h.along (hφ.tendsto_atTop.comp hψ.tendsto_atTop) hp he) (ht.comp hψ.tendsto_atTop)⟩
  rintro ⟨p, hp, rfl⟩
  obtain ⟨φ, hφ, he⟩ := (h.calibrated.cluster h.weights hp).tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop (h.along hφ.tendsto_atTop hp he).mapClusterPt

theorem converges (a : E) : Tendsto X atTop (𝓝 a) ↔ ∀ p ∈ Icc (0 : ℝ) 1, f p = a := by
  constructor
  · intro ht p hp
    obtain ⟨φ, hφ, he⟩ := ((h.cluster (f p)).mpr ⟨p, hp, rfl⟩).tendsto_subseq
    exact tendsto_nhds_unique he (ht.comp hφ.tendsto_atTop)
  intro hh
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.error.eventually (gt_mem_nhds hε)] with n hn
  rwa [hh _ (h.unit n)] at hn

theorem joint {F : Type*} [MetricSpace F] {Y : ℕ → F} {g : ℝ → F}
    (hh : Response w q Y g) :
    Response w q (fun i => (X i, Y i)) (fun t => (f t, g t)) := by
  refine ⟨h.weights, h.calibrated, h.unit, h.cont.prodMk hh.cont, ?_⟩
  simpa only [Prod.dist_eq, max_self] using h.error.max hh.error

theorem distribution [MeasurableSpace E] [BorelSpace E] :
    SampleLimit w X (f ∘ rank) := by
  let k := fun t : ℝ => max 0 (min t 1)
  have hc : Continuous (f ∘ k) :=
    h.cont.comp_continuous (by unfold k; fun_prop)
      (fun _ => ⟨le_max_left _ _, max_le zero_le_one (min_le_right _ _)⟩)
  have hk (p : ℝ) (hp : p ∈ Icc (0 : ℝ) 1) : k p = p :=
    (congrArg (max 0) (min_eq_left hp.2)).trans (max_eq_right hp.1)
  have he : SampleLimit w ((f ∘ k) ∘ q) ((f ∘ k) ∘ rank) :=
    TendstoInDistribution.continuous_comp hc h.calibrated
  rw [show (f ∘ k) ∘ rank = f ∘ rank by
    ext z
    simp only [Function.comp_apply, hk _ (Ioo_subset_Icc_self (mem z))],
    show (f ∘ k) ∘ q = f ∘ q by
      ext i
      simp only [Function.comp_apply, hk _ (h.unit i)]] at he
  exact he.transfer h.weights h.error

end Response
end Rati.Learning.NormalRank
