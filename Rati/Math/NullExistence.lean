/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Math.NullBelief
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Every nonempty region has a belief that keeps the odds

`exists_keepsOdds`: condition the prior on the histories of length `k` that the region allows, and
let `k` grow. Every limit point keeps the odds, and compactness supplies one. The region need not
be measurable, and may have probability zero.

`keepsOdds_of_null_cell`: if the region is a single finite history of probability zero, such as an
act the agent is sure it will not take, then every law on it keeps the odds.

By `tail_belief_exploitable` such a belief need not know what was learned.
-/

namespace Rati.Math.NullBelief

open MeasureTheory Set Filter Topology
open scoped ENNReal

variable {α : Type*}

/-- The streams whose first `k` observations are allowed by `Z`. -/
def stage (Z : Set (ℕ → α)) (k : ℕ) : Set (ℕ → α) :=
  {x | (tails Z fun i : Fin k => x i).Nonempty}

theorem subset_stage (Z : Set (ℕ → α)) (k : ℕ) : Z ⊆ stage Z k := by
  intro x hx
  refine ⟨fun i => x (i + k), ?_⟩
  have : glue (fun i : Fin k => x i) (fun i => x (i + k)) = x := by
    funext i
    by_cases h : i < k
    · simp [glue, h]
    · simp [glue, h, Nat.sub_add_cancel (not_lt.mp h)]
  change glue _ _ ∈ Z
  rwa [this]

/-- After `n ≤ k` observations, the continuations allowed at stage `k` depend only on the
continuations allowed by `Z`. -/
theorem mem_tails_stage {Z : Set (ℕ → α)} {n k : ℕ} (hnk : n ≤ k) (u : Fin n → α) (t : ℕ → α) :
    t ∈ tails (stage Z k) u ↔ ∃ s ∈ tails Z u, ∀ i < k - n, s i = t i := by
  constructor
  · rintro ⟨r, hr⟩
    have hr : glue (fun i : Fin k => glue u t i) r ∈ Z := hr
    refine ⟨fun i => glue (fun i : Fin k => glue u t i) r (i + n), ?_, fun i hi => ?_⟩
    · have : glue u (fun i => glue (fun i : Fin k => glue u t i) r (i + n)) =
          glue (fun i : Fin k => glue u t i) r := by
        funext i
        by_cases h : i < n
        · simp [glue, h, h.trans_le hnk]
        · simp [glue, h, Nat.sub_add_cancel (not_lt.mp h)]
      change glue u _ ∈ Z
      rwa [this]
    · have : i + n < k := by omega
      simp [glue, this]
  · rintro ⟨s, hs, hst⟩
    have : glue u s ∈ stage Z k := subset_stage Z k hs
    have e : (fun i : Fin k => glue u t i) = fun i : Fin k => glue u s i := by
      funext i
      by_cases h : (i : ℕ) < n
      · simp [glue, h]
      · simp only [glue, h, dif_neg, not_false_eq_true]
        exact (hst _ (by omega)).symm
    change (tails Z fun i : Fin k => glue u t i).Nonempty
    rw [e]
    exact this

variable [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α]

theorem measurableSet_stage (Z : Set (ℕ → α)) (k : ℕ) : MeasurableSet (stage Z k) := by
  have : stage Z k = ⋃ w : {w : Fin k → α // (tails Z w).Nonempty}, cell w.1 := by
    ext x
    simp only [mem_iUnion]
    exact ⟨fun h => ⟨⟨_, h⟩, rfl⟩, fun ⟨w, hw⟩ => by
      have : (fun i : Fin k => x i) = w.1 := hw
      change (tails Z fun i : Fin k => x i).Nonempty
      rw [this]; exact w.2⟩
  rw [this]
  exact MeasurableSet.iUnion fun w => measurableSet_cell w.1

/-- **There is always an answer.** Let the prior give every history a chance. For every nonempty
region some belief keeps the odds. -/
theorem exists_keepsOdds (μ : Measure (ℕ → α)) [IsProbabilityMeasure μ]
    (hpos : ∀ {n : ℕ} (u : Fin n → α), μ (cell u) ≠ 0) {Z : Set (ℕ → α)} (hZ : Z.Nonempty) :
    ∃ ν : Measure (ℕ → α), IsProbabilityMeasure ν ∧ KeepsOdds μ Z ν := by
  classical
  letI : TopologicalSpace α := ⊥
  haveI : DiscreteTopology α := ⟨rfl⟩
  haveI : Countable α := Finite.to_countable
  haveI : BorelSpace α := ⟨by
    rw [borel_eq_top_of_discrete]
    exact eq_top_iff.mpr fun s _ => (Set.toFinite s).measurableSet⟩
  have hs : ∀ k, μ (stage Z k) ≠ 0 := by
    intro k h
    obtain ⟨x, hx⟩ := hZ
    refine hpos (fun i : Fin k => x i) (measure_mono_null (fun y hy => ?_) h)
    have : (fun i : Fin k => y i) = fun i : Fin k => x i := hy
    change (tails Z fun i : Fin k => y i).Nonempty
    rw [this]
    exact subset_stage Z k hx
  let b : ℕ → ProbabilityMeasure (ℕ → α) := fun k =>
    ⟨(μ (stage Z k))⁻¹ • μ.restrict (stage Z k), ⟨by
      simp [ENNReal.inv_mul_cancel (hs k) (measure_ne_top _ _)]⟩⟩
  have hb : ∀ k, KeepsOdds μ (stage Z k) (b k : Measure (ℕ → α)) := fun k =>
    bayes_keepsOdds μ (measurableSet_stage Z k)
  let F : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨ν, -, hν⟩ := (isCompact_univ (X := ProbabilityMeasure (ℕ → α))).ultrafilter_le_nhds
    (F.map b) (by simp)
  have hν : Tendsto b F (𝓝 ν) := hν
  have hF : ∀ n : ℕ, ∀ᶠ k in (F : Filter ℕ), n ≤ k := fun n =>
    Ultrafilter.of_le atTop (eventually_ge_atTop n)
  have hc : ∀ {n : ℕ} (u : Fin n → α), IsClopen (cell u) := by
    intro n u
    have : cell u = (fun (x : ℕ → α) (i : Fin n) => x i) ⁻¹' {u} := rfl
    rw [this]
    exact (isClopen_discrete _).preimage (by fun_prop)
  have hlim : ∀ {n : ℕ} (u : Fin n → α),
      Tendsto (fun k => (b k : Measure (ℕ → α)) (cell u)) F (𝓝 ((ν : Measure (ℕ → α)) (cell u))) :=
    fun u => ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hν
      (by simp [(hc u).frontier_eq])
  refine ⟨ν, inferInstance, ⟨fun {n} u hu => ?_, fun {n} u v hf huv => ?_⟩⟩
  · refine tendsto_nhds_unique (hlim u) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hF n] with k hk
    refine ((hb k).miss u ?_).symm
    ext t
    simp [mem_tails_stage hk, hu]
  · refine tendsto_nhds_unique
      (ENNReal.Tendsto.mul_const (hlim u) (Or.inr (measure_ne_top _ _)))
      ((ENNReal.Tendsto.mul_const (hlim v) (Or.inr (measure_ne_top _ _))).congr' ?_)
    filter_upwards [hF n] with k hk
    refine ((hb k).odds u v hf ?_).symm
    ext t
    simp [mem_tails_stage hk, huv]

omit [Fintype α] in
/-- **The rule is silent about an act the agent is sure it will not take.** If the finite history
`w` has probability zero, every law on it keeps the odds. All its continuations have probability
zero too, so the prior has no odds to keep. -/
theorem keepsOdds_of_null_cell {μ ν : Measure (ℕ → α)} {m : ℕ} (w : Fin m → α)
    (hw : μ (cell w) = 0) (hν : ν (cell w)ᶜ = 0) : KeepsOdds μ (cell w) ν := by
  have miss : ∀ {n : ℕ} (u : Fin n → α), tails (cell w) u = ∅ → ν (cell u) = 0 := by
    intro n u hu
    refine measure_mono_null (t := (cell w)ᶜ) (fun x hx (hxw : x ∈ cell w) => ?_) hν
    have hx : (fun i : Fin n => x i) = u := hx
    have : (fun i => x (i + n)) ∈ tails (cell w) u := by
      have e : glue u (fun i => x (i + n)) = x := by
        funext i
        by_cases h : i < n
        · simp [glue, h, ← hx]
        · simp [glue, h, Nat.sub_add_cancel (not_lt.mp h)]
      change glue u _ ∈ cell w
      rwa [e]
    simp [hu] at this
  refine ⟨miss, fun {n} u v _ huv => ?_⟩
  rcases (tails (cell w) u).eq_empty_or_nonempty with hu | ⟨t, ht⟩
  · rw [miss u hu, miss v (huv ▸ hu)]; simp
  have agree : ∀ a : Fin n → α, t ∈ tails (cell w) a →
      ∀ (i : ℕ) (hi : i < n) (hm : i < m), a ⟨i, hi⟩ = w ⟨i, hm⟩ := by
    intro a ha i hi hm
    have := congrFun (show (fun i : Fin m => glue a t i) = w from ha) ⟨i, hm⟩
    simpa [glue, hi] using this
  rcases le_total n m with hnm | hmn
  · have : u = v := funext fun i =>
      (agree u ht i i.2 (i.2.trans_le hnm)).trans (agree v (huv ▸ ht) i i.2 (i.2.trans_le hnm)).symm
    rw [this]
  · have null : ∀ a : Fin n → α, t ∈ tails (cell w) a → μ (cell a) = 0 := fun a ha =>
      measure_mono_null (fun x hx => funext fun i => by
        rw [← agree a ha i (i.2.trans_le hmn) i.2]
        exact congrFun (show (fun i : Fin n => x i) = a from hx) ⟨i, i.2.trans_le hmn⟩) hw
    rw [null u ht, null v (huv ▸ ht)]; simp

end Rati.Math.NullBelief
