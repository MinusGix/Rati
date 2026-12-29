/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ApproximateInformation
import Rati.Learning.LimitExperiment

/-! # A single prior test for reversing approximate simulation

When a first experiment can asymptotically reproduce a second,
a vanishing mutual information gap under one full-support prior
suffices for the reverse simulation. In the forward implication,
the prior can be arbitrary and vary with the index.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ] {Y : Type*} [Fintype Y] [Nonempty Y]
  {ι : Type*} {I J : ι → Type*} [∀ i, Fintype (I i)] [∀ i, Fintype (J i)]
  [∀ i, Nonempty (I i)] [∀ i, Nonempty (J i)]
  {K : ∀ i, Channel Θ (I i) ℝ} {L : ∀ i, Channel Θ (J i) ℝ}
  {π : ProbDist Θ ℝ} {l : Filter ι}

theorem min_prior_pos (hp : ∀ θ, 0 < π θ) : 0 < finMin π.prob := by
  obtain ⟨θ, he⟩ := finMin_exists π.prob
  rw [he]
  exact hp θ

theorem tendsto_modulus {e : ι → ℝ} {d : ℕ} (hd : 0 < d)
    (h : Tendsto e l (𝓝 0)) : Tendsto (fun i => infoModulus d (e i)) l (𝓝 0) := by
  have he := (infoModulus_continuous d).continuousAt.tendsto.comp h
  rwa [infoModulus_zero hd] at he

theorem info_gap_of_deficiencies
    (h : Tendsto (fun i => (K i).deficiency (L i)) l (𝓝 0))
    (g : Tendsto (fun i => (L i).deficiency (K i)) l (𝓝 0))
    (p : ι → ProbDist Θ ℝ) :
    Tendsto (fun i => mutualInfo (p i) (K i) - mutualInfo (p i) (L i)) l (𝓝 0) := by
  have hu := tendsto_modulus (Fintype.card_pos (α := Θ)) g
  have hl := (tendsto_modulus (Fintype.card_pos (α := Θ)) h).neg
  rw [neg_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun i => ?_) (fun i =>
    info_le_deficiency _ _ _)
  rw [neg_le, neg_sub]
  exact info_le_deficiency _ _ _

theorem reverse_iff_info
    (h : Tendsto (fun i => (K i).deficiency (L i)) l (𝓝 0))
    (hp : ∀ θ, 0 < π θ) :
    Tendsto (fun i => (L i).deficiency (K i)) l (𝓝 0) ↔
      Tendsto (fun i => mutualInfo π (K i) - mutualInfo π (L i)) l (𝓝 0) := by
  refine ⟨fun g => info_gap_of_deficiencies h g (fun _ => π), fun hi => ?_⟩
  have hm := tendsto_modulus (Fintype.card_pos (α := Θ)) h
  have hu := h.add ((hi.add hm).div_const (2 * finMin π.prob)).sqrt
  simp only [zero_add, zero_div, Real.sqrt_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
    (fun _ => deficiency_nonneg)
    (fun _ => reverse_deficiency (min_prior_pos hp) (finMin_le π.prob))

omit [Nonempty Θ] in
theorem info_id [DecidableEq Θ] (π : ProbDist Θ ℝ) :
    mutualInfo π (Channel.id (Θ := Θ)) = entropy π :=
  mutualInfo_ofDet_injective π Function.injective_id

variable {U : ℕ → Type*} [∀ n, Fintype (U n)] [∀ n, Nonempty (U n)]
  {F : ∀ n, Channel Θ (U n) ℝ} {A : Channel Θ Y ℝ}

theorem LimitExperiment.info_gap (h : LimitExperiment F A) (p : ℕ → ProbDist Θ ℝ) :
    Tendsto (fun n => mutualInfo (p n) (F n) - mutualInfo (p n) A) atTop (𝓝 0) :=
  info_gap_of_deficiencies (J := fun _ => Y) (L := fun _ => A)
    h.to_limit h.from_limit p

theorem LimitExperiment.info (h : LimitExperiment F A) (π : ProbDist Θ ℝ) :
    Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (mutualInfo π A)) := by
  simpa only [sub_add_cancel, zero_add] using (h.info_gap (fun _ => π)).add_const
    (mutualInfo π A)

theorem limit_iff_info (h : ∀ n, A.BlackwellDominates (F n)) (hp : ∀ θ, 0 < π θ) :
    LimitExperiment F A ↔
      Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (mutualInfo π A)) := by
  refine ⟨fun ha => ha.info π, fun hi => ?_⟩
  have he : Tendsto (fun n => A.deficiency (F n)) atTop (𝓝 0) :=
    tendsto_const_nhds.congr fun n => (deficiency_zero.mpr (h n)).symm
  refine ⟨(reverse_iff_info (K := fun _ => A) (I := fun _ => Y) he hp).mpr ?_, he⟩
  simpa only [sub_self] using hi.const_sub (mutualInfo π A)

theorem perfect_iff_info [DecidableEq Θ] (hp : ∀ θ, 0 < π θ) :
    LimitExperiment F Channel.id ↔
      Tendsto (fun n => mutualInfo π (F n)) atTop (𝓝 (entropy π)) := by
  have h : ∀ n, Channel.id.BlackwellDominates (F n) := fun n => ⟨F n, (F n).comp_id⟩
  rw [limit_iff_info h hp, info_id]

theorem perfect_iff_condEntropy [DecidableEq Θ] (hp : ∀ θ, 0 < π θ) :
    LimitExperiment F Channel.id ↔
      Tendsto (fun n => condEntropy π (F n)) atTop (𝓝 0) := by
  rw [perfect_iff_info hp]
  constructor
  · intro h
    simpa only [mutualInfo, sub_sub_cancel, sub_self] using h.const_sub (entropy π)
  intro h
  simpa only [sub_zero, mutualInfo] using h.const_sub (entropy π)

end Rati.Learning.Channel
