/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RefiningInformation
import Rati.Learning.LabelLimit

/-! # Information beyond an asymptotically recoverable observation

If a finite experiment can be recovered from a growing record, its
information is a lower bound on the limiting information. Under a
full-support prior, equality holds precisely when this experiment
can also simulate every prefix. A single prefix gives a quantitative
lower bound on any surplus.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {K : ∀ n, Channel Θ (I n) ℝ} {π : ProbDist Θ ℝ} {c : ℝ}
  {Y : Type*} [Fintype Y] [Nonempty Y] {A : Channel Θ Y ℝ}

omit [∀ n, Nonempty (I n)] in
theorem Refining.recovered_info (h : Refining K)
    (ha : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0)) (π : ProbDist Θ ℝ) :
    mutualInfo π A ≤ infoLimit π K := by
  apply sub_nonpos.mp
  exact le_of_tendsto_of_tendsto ((h.info_tendsto π).const_sub _)
    (tendsto_modulus (Fintype.card_pos (α := Θ)) ha)
    (Eventually.of_forall fun n => info_le_deficiency _ _ _)

theorem Refining.surplus_bound (h : Refining K)
    (ha : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0))
    (hc : 0 < c) (hp : ∀ i, c ≤ π i) (m : ℕ) :
    2 * c * A.deficiency (K m) ^ 2 ≤ infoLimit π K - mutualInfo π A := by
  have hu := ha.add ((((h.info_tendsto π).sub_const (mutualInfo π A)).add
    (tendsto_modulus (Fintype.card_pos (α := Θ)) ha)).div_const (2 * c)).sqrt
  rw [add_zero, zero_add] at hu
  have hh : A.deficiency (K m) ≤ √((infoLimit π K - mutualInfo π A) / (2 * c)) := by
    refine ge_of_tendsto hu ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    exact (deficiency_mono (.refl A) (h hn)).trans (reverse_deficiency hc hp)
  have hs := (sq_le_sq₀ deficiency_nonneg (Real.sqrt_nonneg _)).mpr hh
  have ht := mul_pos two_pos hc
  rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr (h.recovered_info ha π)) ht.le)] at hs
  rw [mul_comm]
  exact (le_div_iff₀ ht).mp hs

theorem Refining.recovered_eq (h : Refining K)
    (ha : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0))
    (hp : ∀ i, 0 < π i) :
    infoLimit π K = mutualInfo π A ↔ LimitExperiment K A := by
  refine ⟨fun he => ⟨ha, ?_⟩, fun he => tendsto_nhds_unique (h.info_tendsto π) (he.info π)⟩
  apply (reverse_iff_info (K := K) (L := fun _ => A) ha hp).mpr
  simpa only [he, sub_self] using (h.info_tendsto π).sub_const (mutualInfo π A)

theorem Refining.recovered_strict (h : Refining K)
    (ha : Tendsto (fun n => (K n).deficiency A) atTop (𝓝 0))
    (hp : ∀ i, 0 < π i) :
    mutualInfo π A < infoLimit π K ↔ ¬ LimitExperiment K A := by
  rw [(h.recovered_info ha π).lt_iff_ne, ne_comm, Ne, h.recovered_eq ha hp]

theorem Refining.below_entropy [DecidableEq Θ] (h : Refining K) (hp : ∀ i, 0 < π i) :
    infoLimit π K < entropy π ↔ ¬ LimitExperiment K Channel.id := by
  rw [(infoLimit_le π K).lt_iff_ne, Ne, perfect_iff_info hp]
  exact not_congr ⟨fun he => he ▸ h.info_tendsto π,
    fun he => tendsto_nhds_unique (h.info_tendsto π) he⟩

end Rati.Learning.Channel
