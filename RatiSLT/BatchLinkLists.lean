/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BatchLocalLimit
import RatiSLT.PopulationLists

/-!
# A necessary budget for learning from noisy reports on every list

Each known countable list may have its own adaptive protocol and
decoder. A single fixed pair already tests the weak-record budget.
An infinite list tests the total strength.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

/-- The questions, as well as the estimator, may depend on the list. -/
def AdaptiveLists (S : Schedule) {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    (L : Links S Y) {D : Type*} [MetricSpace D] (F : Population → D) :=
  ∀ e : ℕ → Population, BinaryLink.Adaptive L (fun i j => S.individual i (e j)) (F ∘ e)

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k : ℕ} {D : Type*} [MetricSpace D]
    {F : Population → D} {μ ν : Population}

theorem AdaptiveLists.grows (h : AdaptiveLists S L F) (hi : (range F).Infinite) :
    Tendsto (fun i => BinaryLink.total (L i)) atTop atTop := by
  let a := hi.natEmbedding _
  choose e he using fun j => (a j).property
  have hin : Function.Injective (F ∘ e) := fun x y hu =>
    a.injective (Subtype.ext ((he x).symm.trans (hu.trans (he y))))
  exact (h e).central.grows (Set.infinite_range_of_injective hin)

theorem AdaptiveLists.linkEnough (hc : AdaptiveLists S L F) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, 0 < S.m i) (hf : Continuous F)
    (ha : MatchBelow k μ ν) (h : F μ ≠ F ν) : LinkEnough S L k := by
  have hg := hc.grows (infinite_population_target hf h)
  obtain ⟨n, hn⟩ := separating_dilution hf h
  let e := fun j : ℕ => if j = 0 then dilute n μ else dilute n ν
  have ht := (hc e).necessary (r := fun i => fair (S.m i)) (x := 0) (z := 1)
    (show (F ∘ e) 0 ≠ (F ∘ e) 1 from hn) (share_pos n) (fun _ => fair_pos _)
    (fun _ => dilute_record _ _ _ _) (fun _ => dilute_record _ _ _ _)
  exact (ha.dilute_both n).effective_grows hs hm (fun _ => total_nonneg _) hg ht

theorem AdaptiveLists.determined (hc : AdaptiveLists S L F) (hs : Vanishing S)
    (hm : ∀ᶠ i in atTop, 0 < S.m i) (hf : Continuous F) :
    FromMoments (LinkEnough S L) F :=
  fromMoments_of_separation fun _ ha hn => hc.linkEnough hs hm hf ha hn

theorem adaptiveLists_of_adaptive (hc : Adaptive L S.individual F) :
    AdaptiveLists S L F := by
  obtain ⟨g, d, hg, hd⟩ := hc
  exact fun e => ⟨g, d, hg, fun j => hd (e j)⟩

end Rati.SLT.DiscountProbe.FreshPanel
