/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankThresholds
import Rati.Learning.ThresholdFamily

/-! # Every monotone price curve on histories with full score profiles

Parameterized by the rank, the price decreases. The ordinary
deployment fraction can converge pointwise to any nonincreasing
share function on the open unit interval. A common subsequence can
be selected for strict and weak decisions and countably many priors.
-/

noncomputable section
namespace Rati.Learning.NormalRank
open ProbabilityTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {x y p : ℝ}
open Occupation

variable {w X Y : ℕ → ℝ}
variable {q : ℕ → ℝ} {f : ℝ → ℝ}
open Tube
variable {T Z : ℕ → ℝ} {l r : ℝ}
variable {F : ℝ → ℝ} {ι : Type*} {A : ι → ℕ → ℝ} {g : ι → ℝ → ℝ}

def PriceShares (F : ℝ → ℝ) :=
  AntitoneOn F (Ioo 0 1) ∧ MapsTo F (Ioo 0 1) (Icc 0 1)

theorem reversed_onto (hp : p ∈ Ioo (0 : ℝ) 1) : ∃ z, rank (-z) = p := by
  obtain ⟨z, hz⟩ := onto hp
  exact ⟨-z, by rwa [neg_neg]⟩

theorem PriceShares.lift (h : PriceShares F) : ShareCurve (fun z => F (rank (-z))) :=
  ⟨fun _ _ hxy => h.1 (mem _) (mem _) (strict.monotone (neg_le_neg hxy)), fun _ => h.2 (mem _)⟩

theorem CountCurve.shares (h : CountCurve X f F) (hf : StrictAntiOn f (Icc 0 1)) :
    PriceShares F := by
  obtain ⟨φ, _, hh⟩ := h
  constructor
  · intro l hl r hr hle
    have hv := hf.antitoneOn (Ioo_subset_Icc_self hl) (Ioo_subset_Icc_self hr) hle
    exact le_of_tendsto_of_tendsto' (hh r hr) (hh l hl)
      (fun _ => fraction_mono count_weights.nonneg (fun _ hx => hx.trans_le hv) _)
  intro p hp
  exact isClosed_Icc.mem_of_tendsto (hh p hp) (Eventually.of_forall fun k =>
    fraction_mem count_weights.nonneg _ (φ k))

namespace Response
variable (h : Response w q X f)
include h

theorem approximate (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) :
    Tendsto (fun i => X i - f (rank (-Z i))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨δ, hd, hh⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous h.cont) _ (half_pos hε)
  filter_upwards [Metric.tendsto_nhds.mp he _ hd,
    h.error.eventually (gt_mem_nhds (half_pos hε))] with i hi hl
  rw [Real.dist_eq, sub_zero, ← Real.dist_eq] at hi ⊢
  exact (dist_triangle _ (f (q i)) _).trans_lt ((add_lt_add hl
    (hh _ (h.unit i) _ (Ioo_subset_Icc_self (mem _)) hi)).trans_eq (add_halves ε))

theorem price_tests (hf : StrictAntiOn f (Icc 0 1))
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) (weak : Bool) :
    ThresholdFamily Z (fun z i =>
      if weak then X i ≤ f (rank (-z)) else X i < f (rank (-z))) := by
  have hm : StrictMono (fun z => f (rank (-z))) := fun _ _ hlt =>
    hf (Ioo_subset_Icc_self (mem _)) (Ioo_subset_Icc_self (mem _)) (strict (neg_lt_neg hlt))
  cases weak
  · exact ThresholdFamily.of_strict hm (h.approximate he)
  exact ThresholdFamily.of_weak hm (h.approximate he)

end Response

theorem simultaneous_prices [Countable ι] (h : PrefixSupport Z)
    (hr : ∀ i, Response w q (A i) (g i))
    (hf : ∀ i, StrictAntiOn (g i) (Icc 0 1))
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) (hF : PriceShares F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1,
      Tendsto (fraction count (fun j => A i j < g i p) ∘ φ) atTop (𝓝 (F p)) ∧
      Tendsto (fraction count (fun j => A i j ≤ g i p) ∘ φ) atTop (𝓝 (F p)) := by
  let D := fun (b : ι × Bool) (z : ℝ) (j : ℕ) =>
    if b.2 then A b.1 j ≤ g b.1 (rank (-z)) else A b.1 j < g b.1 (rank (-z))
  obtain ⟨φ, hφ, hh⟩ := h.simultaneous (D := D)
    (fun b => (hr b.1).price_tests (hf _) he b.2) hF.lift
  refine ⟨φ, hφ, fun i p hp => ?_⟩
  obtain ⟨z, rfl⟩ := reversed_onto hp
  exact ⟨hh (i, false) z, hh (i, true) z⟩

theorem Response.full_curves (h : Response w q X f) (hz : PrefixSupport Z)
    (hf : StrictAntiOn f (Icc 0 1)) (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) :
    CountCurve X f F ↔ PriceShares F := by
  refine ⟨fun hc => hc.shares hf, fun hF => ?_⟩
  obtain ⟨φ, hp, ht⟩ := simultaneous_prices (A := fun _ : Unit => X) (g := fun _ => f)
    hz (fun _ => h) (fun _ => hf) he hF
  exact ⟨φ, hp, fun p h' => (ht () p h').1⟩

end Rati.Learning.NormalRank
