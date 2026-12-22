/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.Metrizable.Basic
import Mathlib.Topology.Metrizable.CompletelyMetrizable

/-!
# Keeping the odds inside a region of probability zero

Observations arrive one at a time. After `n` of them we are in a *cell*. Suppose we learn that we
are in a region `Z`, which may be null. If two cells predict the same future and contain the same
continuations of `Z`, learning `Z` gives no reason to change the odds between them (`KeepsOdds`).

For a prior with independent observations:

* `belief_eq_of_sameTails`: if all cells that meet `Z` meet it alike, this fixes every answer.
* `tail_belief`: if `Z` is untouched by any finite change, the belief is the prior.
* `tail_belief_exploitable`: if such a `Z` is null, that belief sells a sure win inside `Z` for
  almost nothing. So keeping the odds is not a safe rule for updating there.
* `always_belief`: if `Z` says that a rule never fails, the prior is restricted to the histories
  that obey the rule.
For every prior, `bayes_keepsOdds`: Bayes' rule keeps the odds.

See `docs/threads/PROBABILITY_ZERO.md`.
-/

namespace Rati.Math.NullBelief

open MeasureTheory Set
open scoped ENNReal BigOperators

variable {α : Type*}

/-- The streams that begin with `u`. -/
def cell {n : ℕ} (u : Fin n → α) : Set (ℕ → α) := {x | (fun i : Fin n => x i) = u}

/-- Follow `u` by the stream `t`. -/
def glue {n : ℕ} (u : Fin n → α) (t : ℕ → α) : ℕ → α :=
  fun i => if h : i < n then u ⟨i, h⟩ else t (i - n)

/-- The continuations of `u` that lie in `Z`. -/
def tails (Z : Set (ℕ → α)) {n : ℕ} (u : Fin n → α) : Set (ℕ → α) := {t | glue u t ∈ Z}

variable [MeasurableSpace α]

/-- After `u` and after `v` the prior predicts the same future, seen from stage `n`. -/
def SameFuture (μ : Measure (ℕ → α)) {n : ℕ} (u v : Fin n → α) : Prop :=
  ∀ T : Set (ℕ → α), MeasurableSet T →
    μ (cell u ∩ {x | (fun i => x (i + n)) ∈ T}) * μ (cell v) =
      μ (cell v ∩ {x | (fun i => x (i + n)) ∈ T}) * μ (cell u)

/-- The past never changes the predicted future. -/
def Independent (μ : Measure (ℕ → α)) : Prop :=
  ∀ {n : ℕ} (u v : Fin n → α), SameFuture μ u v

/-- A belief `ν` keeps the odds of `μ` inside `Z`: it ignores cells that miss `Z`, and it gives
two cells with the same future and the same continuations in `Z` the odds they had before. -/
structure KeepsOdds (μ : Measure (ℕ → α)) (Z : Set (ℕ → α)) (ν : Measure (ℕ → α)) : Prop where
  miss : ∀ {n : ℕ} (u : Fin n → α), tails Z u = ∅ → ν (cell u) = 0
  odds : ∀ {n : ℕ} (u v : Fin n → α), SameFuture μ u v → tails Z u = tails Z v →
    ν (cell u) * μ (cell v) = ν (cell v) * μ (cell u)

/-- All the cells that meet `Z` meet it in the same continuations. -/
def SameTails (Z : Set (ℕ → α)) : Prop :=
  ∀ {n : ℕ} (u v : Fin n → α), (tails Z u).Nonempty → (tails Z v).Nonempty → tails Z u = tails Z v

variable [Fintype α] [MeasurableSingletonClass α]

omit [Fintype α] in
theorem measurableSet_cell {n : ℕ} (u : Fin n → α) : MeasurableSet (cell u) := by
  have : cell u = ⋂ i : Fin n, (fun x : ℕ → α => x i) ⁻¹' {u i} := by
    ext x; simp [cell, funext_iff]
  rw [this]
  exact MeasurableSet.iInter fun i => measurable_pi_apply _ (measurableSet_singleton _)

theorem sum_cell (ν : Measure (ℕ → α)) [IsProbabilityMeasure ν] (n : ℕ) :
    ∑ u : Fin n → α, ν (cell u) = 1 := by
  classical
  rw [← tsum_fintype (L := .unconditional _), ← measure_iUnion _ fun u => measurableSet_cell u]
  · have : (⋃ u : Fin n → α, cell u) = univ := by
      ext x; simp [cell]
    rw [this, measure_univ]
  · intro u v huv
    refine Set.disjoint_left.mpr fun x hx hy => huv ?_
    exact (show _ = u from hx).symm.trans hy

open Classical in
/-- **The answer is forced.** If all cells that meet `Z` meet it alike, every belief that keeps the
odds is the prior restricted to those cells, at each finite stage. -/
theorem belief_eq_of_sameTails {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure ν]
    {Z : Set (ℕ → α)} (hμ : Independent μ) (hZ : SameTails Z) (h : KeepsOdds μ Z ν)
    {n : ℕ} (u : Fin n → α) (hu : (tails Z u).Nonempty) :
    ν (cell u) * ∑ v : Fin n → α with (tails Z v).Nonempty, μ (cell v) = μ (cell u) := by
  have hν : ∑ v : Fin n → α with (tails Z v).Nonempty, ν (cell v) = 1 := by
    rw [← sum_cell ν n]
    refine Finset.sum_subset (Finset.subset_univ _) fun v _ hv => h.miss v ?_
    simpa [not_nonempty_iff_eq_empty] using hv
  calc _ = ∑ v : Fin n → α with (tails Z v).Nonempty, ν (cell v) * μ (cell u) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        exact h.odds u v (hμ u v) (hZ u v hu (by simpa using hv))
    _ = μ (cell u) := by rw [← Finset.sum_mul, hν, one_mul]

/-- The cells, with the empty set. -/
def cells (α : Type*) : Set (Set (ℕ → α)) := {s | s = ∅ ∨ ∃ (n : ℕ) (u : Fin n → α), s = cell u}

theorem generateFrom_cells :
    (inferInstance : MeasurableSpace (ℕ → α)) = MeasurableSpace.generateFrom (cells α) := by
  refine le_antisymm (iSup_le fun i => ?_) (MeasurableSpace.generateFrom_le ?_)
  · rintro _ ⟨s, _, rfl⟩
    have hs : (fun x : ℕ → α => x i) ⁻¹' s =
        ⋃ u : {u : Fin (i + 1) → α // u (Fin.last i) ∈ s}, cell u.1 := by
      ext x
      simp only [mem_preimage, mem_iUnion, cell, mem_ofPred_eq]
      constructor
      · intro hx; exact ⟨⟨fun j => x j, by simpa using hx⟩, rfl⟩
      · rintro ⟨⟨u, hu⟩, hx⟩
        have := congrFun hx (Fin.last i)
        simp only [Fin.val_last] at this
        rwa [this]
    change MeasurableSet[MeasurableSpace.generateFrom (cells α)] _
    rw [hs]
    exact MeasurableSet.iUnion fun u =>
      MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨_, _, rfl⟩)
  · rintro _ (rfl | ⟨n, u, rfl⟩)
    · exact MeasurableSet.empty
    · exact measurableSet_cell u

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem isPiSystem_cells : IsPiSystem (cells α) := by
  have key : ∀ {m n : ℕ} (u : Fin m → α) (v : Fin n → α), m ≤ n →
      cell u ∩ cell v = ∅ ∨ cell u ∩ cell v = cell v := by
    intro m n u v hmn
    by_cases huv : ∀ i : Fin m, v (Fin.castLE hmn i) = u i
    · right
      refine inter_eq_right.mpr fun x hx => ?_
      funext i
      rw [← huv i]
      exact congrFun (show _ = v from hx) (Fin.castLE hmn i)
    · left
      refine eq_empty_of_forall_notMem fun x hx => huv fun i => ?_
      rw [← congrFun (show _ = u from hx.1) i]
      exact (congrFun (show _ = v from hx.2) (Fin.castLE hmn i)).symm
  rintro _ (rfl | ⟨m, u, rfl⟩) _ (rfl | ⟨n, v, rfl⟩) _
  · simp [cells]
  · simp [cells]
  · simp [cells]
  · rcases le_total m n with hmn | hmn
    · rcases key u v hmn with e | e
      · exact Or.inl e
      · exact Or.inr ⟨n, v, e⟩
    · rw [inter_comm]
      rcases key v u hmn with e | e
      · exact Or.inl e
      · exact Or.inr ⟨m, u, e⟩

/-- Two finite laws that agree on every cell are equal. -/
theorem ext_cell {μ ν : Measure (ℕ → α)} [IsFiniteMeasure μ]
    (h : ∀ (n : ℕ) (u : Fin n → α), μ (cell u) = ν (cell u)) : μ = ν := by
  have huniv : cell (Fin.elim0 : Fin 0 → α) = univ :=
    eq_univ_of_forall fun x => funext fun i => i.elim0
  refine ext_of_generate_finite _ generateFrom_cells isPiSystem_cells ?_ (huniv ▸ h 0 _)
  rintro _ (rfl | ⟨n, u, rfl⟩)
  · simp
  · exact h n u

/-- **Tail regions teach nothing about finite questions.** Suppose finite changes never lead into
or out of the nonempty region `Z`. The prior is the only belief that keeps the odds. The mass of
`Z` plays no part. -/
theorem tail_belief {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Set (ℕ → α)} (hμ : Independent μ) (hne : Z.Nonempty)
    (htail : ∀ {n : ℕ} (u v : Fin n → α), tails Z u = tails Z v) :
    KeepsOdds μ Z ν ↔ ν = μ := by
  have hmeet : ∀ {n : ℕ} (u : Fin n → α), (tails Z u).Nonempty := by
    intro n u
    obtain ⟨x, hx⟩ := hne
    rw [htail u fun i => x i]
    refine ⟨fun i => x (i + n), ?_⟩
    have : glue (fun i : Fin n => x i) (fun i => x (i + n)) = x := by
      funext i
      by_cases h : i < n
      · simp [glue, h]
      · simp [glue, h, Nat.sub_add_cancel (not_lt.mp h)]
    change glue _ _ ∈ Z
    rwa [this]
  constructor
  · intro h
    refine ext_cell fun n u => ?_
    have := belief_eq_of_sameTails hμ (fun u v _ _ => htail u v) h u (hmeet u)
    simpa [hmeet, sum_cell] using this
  · rintro rfl
    exact ⟨fun u hu => absurd (hmeet u) (by simp [hu]), fun u v _ _ => mul_comm _ _⟩

/-- The region where every observation obeys the rule `S`. -/
def always (S : Set α) : Set (ℕ → α) := {x | ∀ i, x i ∈ S}

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem tails_always {S : Set α} {n : ℕ} (u : Fin n → α) (hu : ∀ i, u i ∈ S) :
    tails (always S) u = always S := by
  ext t
  constructor
  · intro h i
    have := h (i + n)
    simpa [glue] using this
  · intro h i
    by_cases hi : i < n
    · simpa [glue, hi] using hu ⟨i, hi⟩
    · simpa [glue, hi] using h (i - n)

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem obeys_of_tails_nonempty {S : Set α} {n : ℕ} (u : Fin n → α)
    (hu : (tails (always S) u).Nonempty) (i : Fin n) : u i ∈ S := by
  obtain ⟨t, ht⟩ := hu
  have := ht i
  simpa [glue] using this

open Classical in
/-- **A rule without exceptions.** Learning that every observation obeys `S`, even when this has
probability zero, restricts the prior at each stage to the histories that obey `S`. -/
theorem always_belief {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure ν] {S : Set α}
    (hμ : Independent μ) (hS : S.Nonempty) (h : KeepsOdds μ (always S) ν)
    {n : ℕ} (u : Fin n → α) (hu : ∀ i, u i ∈ S) :
    ν (cell u) * ∑ v : Fin n → α with (∀ i, v i ∈ S), μ (cell v) = μ (cell u) := by
  have hne : (always S).Nonempty := ⟨fun _ => hS.some, fun _ => hS.some_mem⟩
  have hiff : ∀ v : Fin n → α, (tails (always S) v).Nonempty ↔ ∀ i, v i ∈ S := fun v =>
    ⟨obeys_of_tails_nonempty v, fun hv => by rwa [tails_always v hv]⟩
  have := belief_eq_of_sameTails (Z := always S) hμ (fun a b ha hb => by
    rw [tails_always a (obeys_of_tails_nonempty a ha),
      tails_always b (obeys_of_tails_nonempty b hb)]) h u ((hiff u).mpr hu)
  simpa only [hiff] using this

omit [MeasurableSpace α] [Fintype α] [MeasurableSingletonClass α] in
theorem cell_inter (Z : Set (ℕ → α)) {n : ℕ} (u : Fin n → α) :
    cell u ∩ Z = cell u ∩ {x | (fun i => x (i + n)) ∈ tails Z u} := by
  ext x
  refine and_congr_right fun hx => ?_
  have : glue u (fun i => x (i + n)) = x := by
    funext i
    by_cases h : i < n
    · simpa [glue, h] using (congrFun (show _ = u from hx) ⟨i, h⟩).symm
    · simp [glue, h, Nat.sub_add_cancel (not_lt.mp h)]
  change x ∈ Z ↔ glue u _ ∈ Z
  rw [this]

omit [Fintype α] [MeasurableSingletonClass α] in
theorem measurable_glue {n : ℕ} (u : Fin n → α) : Measurable (glue u) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases h : i < n
  · simpa [glue, h] using measurable_const
  · simpa [glue, h] using measurable_pi_apply (i - n)

omit [Fintype α] in
/-- **Bayes' rule keeps the odds**, for every prior and every measurable region. -/
theorem bayes_keepsOdds (μ : Measure (ℕ → α)) {Z : Set (ℕ → α)} (hZ : MeasurableSet Z) :
    KeepsOdds μ Z ((μ Z)⁻¹ • μ.restrict Z) := by
  constructor
  · intro n u hu
    simp [Measure.restrict_apply (measurableSet_cell u), cell_inter Z u, hu]
  · intro n u v hf huv
    have := hf (tails Z u) (measurable_glue u hZ)
    simp only [FunLike.coe_smul, Pi.smul_apply, Measure.restrict_apply (measurableSet_cell _),
      smul_eq_mul]
    rw [cell_inter Z u, cell_inter Z v, ← huv, mul_assoc, mul_assoc, this]

/-- **Keeping the odds can mean not knowing what was learned.** Let `Z` be a null region that finite
changes never affect, under a prior with independent observations. A belief that keeps the odds
sells, at any price `ε > 0`, a ticket that is certain to pay inside `Z`. The ticket is an open set, so
it pays after finitely many observations. -/
theorem tail_belief_exploitable [TopologicalSpace α] [DiscreteTopology α] [BorelSpace α]
    {μ ν : Measure (ℕ → α)} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {Z : Set (ℕ → α)} (hμ : Independent μ) (hne : Z.Nonempty)
    (htail : ∀ {n : ℕ} (u v : Fin n → α), tails Z u = tails Z v) (hnull : μ Z = 0)
    (h : KeepsOdds μ Z ν) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ U, Z ⊆ U ∧ IsOpen U ∧ ν U < ε := by
  obtain rfl := (tail_belief hμ hne htail).mp h
  have : Countable α := Finite.to_countable
  have : SecondCountableTopology α := inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace α := inferInstance
  have : BorelSpace (ℕ → α) := inferInstance
  have : ν.WeaklyRegular := inferInstance
  exact Z.exists_isOpen_lt_of_lt ε (by rwa [hnull])

end Rati.Math.NullBelief
