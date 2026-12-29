/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankProfiles

/-! # Prescribing the current rank independently of past deployment shares

Stable ranks move negligibly between the end of the counted record
and the next decision. Even a target at zero or one is permitted,
since the continuous score profiles may end arbitrarily far out.
-/

noncomputable section
namespace Rati.Learning.Tube
open MeasureTheory Filter Set
open scoped Topology

theorem Stable.last {E : Type*} [MetricSpace E] {T : ℕ → ℝ} {X : ℕ → E}
    (h : Stable T X) (hc : Clock T) :
    Tendsto (fun n => dist (X (n - 1)) (X n)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [(tendsto_sub_atTop_nat 1).eventually (h 1 ε hε),
    eventually_ge_atTop 1] with n hn hn'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg, dist_comm]
  apply hn _ (Nat.sub_le _ _)
  simpa only [Function.comp_apply, Nat.sub_add_cancel hn', Nat.cast_one] using hc.step (n - 1)

end Rati.Learning.Tube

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
variable {φ : ℕ → ℕ} {d : ℝ}

theorem target (hr : r ∈ Icc (0 : ℝ) 1) :
    ∃ Z : ℕ → ℝ, Tendsto (fun i => rank (-Z i)) atTop (𝓝 r) := by
  rw [← closure_Ioo zero_ne_one, mem_closure_iff_seq_limit] at hr
  obtain ⟨p, hp, he⟩ := hr
  choose Z hZ using fun i => reversed_onto (hp i)
  exact ⟨Z, he.congr fun i => (hZ i).symm⟩

theorem last_rank {V : ℕ → ℝ} (hs : Stable T q) (hc : Clock T)
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0))
    (ht : Tendsto φ atTop atTop) (hr : Tendsto (fun n => rank (-V n)) atTop (𝓝 r))
    (hz : Tendsto (fun n => Z (φ n - 1) - V n) atTop (𝓝 0)) :
    Tendsto (q ∘ φ) atTop (𝓝 r) := by
  have hh : Tendsto (fun n => rank (-Z (φ n - 1))) atTop (𝓝 r) := by
    refine hr.congr_dist (Metric.tendsto_nhds.mpr fun ε hε => ?_)
    obtain ⟨δ, hd, hu⟩ := Metric.uniformContinuous_iff.mp uniform _ hε
    filter_upwards [Metric.tendsto_nhds.mp hz _ hd] with n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
    apply hu
    rw [dist_neg_neg, dist_comm]
    rwa [Real.dist_eq, sub_zero, ← Real.dist_eq] at hn
  have hy := (he.comp ((tendsto_sub_atTop_nat 1).comp ht)).add hh
  simp only [Function.comp_def, sub_add_cancel, zero_add] at hy
  exact hy.congr_dist ((hs.last hc).comp ht)

theorem prices_at_rank [Countable ι] [Nonempty ι] (h : PrefixSupport Z)
    (hs : Stable T q) (hc : Clock T) (hr : r ∈ Icc (0 : ℝ) 1)
    (ha : ∀ i, Response w q (A i) (g i))
    (hf : ∀ i, StrictAntiOn (g i) (Icc 0 1))
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) (hF : PriceShares F) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 r) ∧
      ∀ i, ∀ p ∈ Ioo (0 : ℝ) 1,
        Tendsto (fraction count (fun j => A i j < g i p) ∘ φ) atTop (𝓝 (F p)) ∧
        Tendsto (fraction count (fun j => A i j ≤ g i p) ∘ φ) atTop (𝓝 (F p)) := by
  let D := fun (b : ι × Bool) (z : ℝ) (j : ℕ) =>
    if b.2 then A b.1 j ≤ g b.1 (rank (-z)) else A b.1 j < g b.1 (rank (-z))
  obtain ⟨V, hv⟩ := target hr
  obtain ⟨φ, hφ, hz, hh⟩ := h.simultaneous_final (D := D)
    (fun b => (ha b.1).price_tests (hf _) he b.2) hF.lift V
  refine ⟨φ, hφ, last_rank hs hc he hφ.tendsto_atTop hv hz, fun i p hp => ?_⟩
  obtain ⟨z, rfl⟩ := reversed_onto hp
  exact ⟨hh (i, false) z, hh (i, true) z⟩

end Rati.Learning.NormalRank
