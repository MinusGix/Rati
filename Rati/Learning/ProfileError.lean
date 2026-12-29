/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RankEndpoint
import Rati.Learning.CutoffError

/-! # Joint errors and ranks on histories with full profiles

Raising the reference curve by a constant and clipping to one
produces the desired worst deviation. With full profiles, any
combination of current rank and historical error occurs as a
subsequential limit. Bounded gain restricts this square to a graph.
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
variable {φ : ℕ → ℕ} {d : ℝ}

def raised (d p : ℝ) := min 1 (1 - p + d)

theorem raised_shares (hd : 0 ≤ d) : PriceShares (raised d) := by
  refine ⟨fun _ _ _ _ h => min_le_min le_rfl
    (add_le_add_left (sub_le_sub_left h _) _), fun p hp => ?_⟩
  exact ⟨le_min zero_le_one (add_nonneg (sub_nonneg.mpr hp.2.le) hd), min_le_left _ _⟩

theorem raised_error (hp : 0 ≤ p) (hd : 0 ≤ d) : |raised d p - (1 - p)| = min p d := by
  rw [raised, ← min_sub_sub_right, sub_sub_cancel, add_sub_cancel_left,
    abs_of_nonneg (le_min hp hd)]

theorem raised_limit (hd : d ∈ Icc (0 : ℝ) 1) (hf : StrictAntiOn f (Icc 0 1))
    (ht : ∀ p ∈ Ioo (0 : ℝ) 1,
      Tendsto (fraction count (fun j => X j < f p) ∘ φ) atTop (𝓝 (raised d p))) :
    Tendsto (discrepancy X f ∘ φ) atTop (𝓝 d) := by
  have hb : DenseBound (fun n => deployment X f (φ n)) d := by
    intro a b ha hab hb
    obtain ⟨p, hp, hp'⟩ := exists_between hab
    have hu := ha.trans_lt hp
    refine ⟨p, ⟨hp, hp'⟩, _, ht p ⟨hu, hp'.trans_le hb⟩, ?_⟩
    rw [raised_error hu.le hd.1]
    exact min_le_right _ _
  apply hb.tendsto (fun _ => deployment_anti X hf _) (fun _ => deployment_maps X f _) hd.1
  intro a ha
  obtain ⟨p, hp, hp'⟩ := exists_between (max_lt zero_lt_one (ha.trans_le hd.2))
  obtain ⟨h0, hl⟩ := max_lt_iff.mp hp
  refine ⟨p, ⟨h0.le, hp'.le⟩, _, ht p ⟨h0, hp'⟩, ?_⟩
  rw [raised_error h0.le hd.1]
  exact lt_min hl ha

theorem errors_at_rank [Countable ι] [Nonempty ι] (h : PrefixSupport Z)
    (hs : Stable T q) (hc : Clock T) (hr : r ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (ha : ∀ i, Response w q (A i) (g i)) (hf : ∀ i, StrictAntiOn (g i) (Icc 0 1))
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ Tendsto (q ∘ φ) atTop (𝓝 r) ∧
      ∀ i, Tendsto (A i ∘ φ) atTop (𝓝 (g i r)) ∧
        Tendsto (discrepancy (A i) (g i) ∘ φ) atTop (𝓝 d) := by
  obtain ⟨φ, hφ, hq, ht⟩ := prices_at_rank h hs hc hr ha hf he (raised_shares hd.1)
  exact ⟨φ, hφ, hq, fun i => ⟨(ha i).along hφ.tendsto_atTop hr hq,
    raised_limit hd (hf i) fun p hp => (ht i p hp).1⟩⟩

namespace Response
variable (h : Response w q X f) (hs : Stable T q) (hc : Clock T)
  (hf : StrictAntiOn f (Icc 0 1))
include h hs hc hf

theorem error_square (hz : PrefixSupport Z)
    (he : Tendsto (fun i => q i - rank (-Z i)) atTop (𝓝 0)) :
    MapClusterPt (r, d) atTop (fun n => (q n, discrepancy X f n)) ↔
      r ∈ Icc (0 : ℝ) 1 ∧ d ∈ Icc (0 : ℝ) 1 := by
  constructor
  · intro hb
    obtain ⟨φ, _, ht⟩ := hb.tendsto_subseq
    have hq : Tendsto (q ∘ φ) atTop (𝓝 r) := ht.fst_nhds
    have hd : Tendsto (discrepancy X f ∘ φ) atTop (𝓝 d) := ht.snd_nhds
    exact ⟨isClosed_Icc.mem_of_tendsto hq (Eventually.of_forall fun n => h.unit (φ n)),
      isClosed_Icc.mem_of_tendsto hd (Eventually.of_forall fun n => discrepancy_mem X f (φ n))⟩
  rintro ⟨hr, hd⟩
  obtain ⟨φ, hφ, hq, ht⟩ := errors_at_rank (A := fun _ : Unit => X) (g := fun _ => f)
    hz hs hc hr hd (fun _ => h) (fun _ => hf) he
  exact MapClusterPt.of_comp hφ.tendsto_atTop (hq.prodMk_nhds (ht ()).2).mapClusterPt

theorem error_graph (hg : BoundedGain T) :
    MapClusterPt (r, d) atTop (fun n => (q n, discrepancy X f n)) ↔
      r ∈ Icc (0 : ℝ) 1 ∧ d = farthest r := by
  rw [((h.calibrated.response h.weights h.unit).joint (h.stable_discrepancy hs hc hg hf)).cluster]
  simp [eq_comm (a := d)]

end Response
theorem Response.joint_report (h : Response w q X f) {a : ℝ} {Y : ℕ → ℝ} :
    MapClusterPt (a, d) atTop (fun n => (X n, Y n)) ↔
      ∃ p ∈ Icc (0 : ℝ) 1, f p = a ∧ MapClusterPt (p, d) atTop (fun n => (q n, Y n)) := by
  constructor
  · intro ha
    obtain ⟨φ, hφ, ht⟩ := ha.tendsto_subseq
    obtain ⟨p, hp, ψ, hψ, he⟩ := isCompact_Icc.tendsto_subseq
      (x := q ∘ φ) (fun _ => h.unit _)
    have hv := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    exact ⟨p, hp, tendsto_nhds_unique (h.along hv hp he)
      (ht.fst_nhds.comp hψ.tendsto_atTop), MapClusterPt.of_comp hv
        (he.prodMk_nhds (ht.snd_nhds.comp hψ.tendsto_atTop)).mapClusterPt⟩
  rintro ⟨p, hp, rfl, hh⟩
  obtain ⟨φ, hφ, ht⟩ := hh.tendsto_subseq
  exact MapClusterPt.of_comp hφ.tendsto_atTop
    ((h.along hφ.tendsto_atTop hp ht.fst_nhds).prodMk_nhds ht.snd_nhds).mapClusterPt

end Rati.Learning.NormalRank
