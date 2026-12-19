/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Bridge.TimeGranularity
public import Rati.Physics.DecisionMemory
public import Mathlib.Data.Stream.Defs

/-!
# Minimal memory for continuation preferences

Past observations arrive one at a time. At any finite stopping time the
agent can be asked any ordered pair of plans. A plan may itself specify
an infinite future. No clock or side information is supplied.
See `docs/TEMPORAL_COMPRESSION.md`.
-/

@[expose] public section

namespace Rati.Bridge.TemporalCompression

open Rati.Physics

variable {X A M : Type}

/-- A ranking after a finite history. Both directions are queried, so
ties and incomparable pairs remain distinct. -/
abbrev Ranking (X A : Type) := List X → A → A → Prop

/-- Memory suffices to answer the current menu of comparisons. -/
def Exact (P : Ranking X A) (store : List X → M) : Prop :=
  Function.FactorsThrough P store

theorem exact_score_iff {U : Type} [LE U] (u : List X → A → U) (store : List X → M) :
    Exact (fun h a b => u h a ≤ u h b) store ↔ HistoryOrder.Sufficient u store := by
  constructor
  · intro h i j eq a b
    exact Iff.of_eq (congrFun (congrFun (h eq) a) b)
  · intro h i j eq
    exact funext fun a => funext fun b => propext (h i j eq a b)

/-- A deterministic update using only the old message and the new observation. -/
def Updatable (store : List X → M) : Prop :=
  ∃ step : M → X → M, ∀ h x, store (h ++ [x]) = step (store h) x

theorem updatable_iff (store : List X → M) :
    Updatable store ↔ ∀ h k, store h = store k → ∀ x, store (h ++ [x]) = store (k ++ [x]) := by
  constructor
  · rintro ⟨step, update⟩ h k eq x
    rw [update, update, eq]
  · intro stable
    let _ : Nonempty M := ⟨store []⟩
    have fact : Function.FactorsThrough (fun h x => store (h ++ [x])) store :=
      fun {h k} eq => funext (stable h k eq)
    obtain ⟨step, h⟩ := (Function.factorsThrough_iff _).mp fact
    exact ⟨step, fun k x => congrFun (congrFun h k) x⟩

theorem Updatable.append {store : List X → M} (u : Updatable store) {h k : List X}
    (eq : store h = store k) (z : List X) : store (h ++ z) = store (k ++ z) := by
  induction z using List.reverseRecOn with
  | nil => simpa using eq
  | append_singleton z x ih =>
    simpa only [List.append_assoc] using (updatable_iff store).mp u _ _ ih x

/-- The table of all delayed comparisons. Only realized tables will count. -/
def profile (P : Ranking X A) (h : List X) (q : List X × A × A) : Prop :=
  P (h ++ q.1) q.2.1 q.2.2

/-- The earlier decision-memory problem with one right answer, no new
side observation and a query specifying the delay and both plans. -/
def task (P : Ranking X A) : DecisionTask (List X × A × A) (List X) Unit Prop :=
  DecisionTask.predict ⟨fun _ _ => ()⟩ ⟨fun q h => profile P h q⟩

theorem works_iff (P : Ranking X A) (store : List X → M) :
    (task P).Works store ↔ Function.FactorsThrough (profile P) store :=
  DecisionTask.blind_iff _ _

theorem profile_eq_iff (P : Ranking X A) (h k : List X) :
    profile P h = profile P k ↔ ∀ z, P (h ++ z) = P (k ++ z) := by
  constructor
  · intro e z
    exact funext fun a => funext fun b => congrFun e (z, a, b)
  · intro e
    exact funext fun q => congrFun (congrFun (e q.1) q.2.1) q.2.2

theorem online_iff {P : Ranking X A} {store : List X → M} (u : Updatable store) :
    Exact P store ↔ (task P).Works store := by
  rw [works_iff]
  constructor
  · intro h i j eq
    exact (profile_eq_iff P i j).mpr fun z => h (u.append eq z)
  · intro h i j eq
    simpa using (profile_eq_iff P i j).mp (h eq) []

/-- The update shifts the query. It can be evaluated without a representative history. -/
theorem profile_step (P : Ranking X A) (h : List X) (x : X) :
    profile P (h ++ [x]) = fun q => profile P h (x :: q.1, q.2) := by
  funext q
  simp [profile]

abbrev State (P : Ranking X A) := Set.range (profile P)

def state (P : Ranking X A) : List X → State P := Set.rangeFactorization (profile P)

/-- The same representation is coarsest for the delayed decision task and
can be maintained online. -/
theorem canonical (P : Ranking X A) :
    (task P).Coarsest (state P) ∧ Updatable (state P) := by
  constructor
  · refine ⟨(works_iff P _).mpr (fun _ _ eq => congrArg Subtype.val eq), ?_⟩
    intro B f ok i j eq
    exact Subtype.ext ((works_iff P f).mp ok eq)
  · apply (updatable_iff _).mpr
    intro h k eq x
    have same : profile P h = profile P k := congrArg Subtype.val eq
    apply Subtype.ext
    change profile P (h ++ [x]) = profile P (k ++ [x])
    rw [profile_step, profile_step, same]

/-- Compress a block before knowing its incoming state. Each realized
table stays realizable when all its future queries start with this block. -/
def block (P : Ranking X A) (z : List X) (s : State P) : State P :=
  ⟨fun q => s.val (z ++ q.1, q.2), by
    obtain ⟨h, hh⟩ := s.property
    refine ⟨h ++ z, ?_⟩
    funext q
    rw [← hh]
    simp [profile]⟩

theorem block_state (P : Ranking X A) (h z : List X) :
    block P z (state P h) = state P (h ++ z) := by
  apply Subtype.ext
  funext q
  simp [block, state, Set.rangeFactorization, profile]

theorem block_append (P : Ranking X A) (u v : List X) :
    block P (u ++ v) = block P v ∘ block P u := by
  funext s
  apply Subtype.ext
  funext q
  simp [block]

/-- This transformation keeps exactly the distinctions visible when the
block is placed between arbitrary past and future observations. -/
theorem block_eq_iff (P : Ranking X A) (u v : List X) :
    block P u = block P v ↔ ∀ h z, P (h ++ u ++ z) = P (h ++ v ++ z) := by
  have test (h : List X) :
      block P u (state P h) = block P v (state P h) ↔
        ∀ z, P (h ++ u ++ z) = P (h ++ v ++ z) := by
    rw [block_state, block_state, ← profile_eq_iff]
    exact ⟨fun eq => congrArg Subtype.val eq, fun eq => Subtype.ext eq⟩
  constructor
  · exact fun eq h => (test h).mp (congrFun eq _)
  · intro same
    funext s
    obtain ⟨h, rfl⟩ := (show Function.Surjective (state P) from Set.rangeFactorization_surjective) s
    exact (test h).mpr (same h)

/-- Choosing one representative per realized table gives the lower bound,
even for an encoder allowed to read the entire history at once. -/
theorem state_embeds {P : Ranking X A} {store : List X → M} (ok : (task P).Works store) :
    Nonempty (State P ↪ M) := by
  have h := (works_iff P store).mp ok
  let rep := fun s : State P => s.property.choose
  refine ⟨⟨fun s => store (rep s), ?_⟩⟩
  intro i j eq
  apply Subtype.ext
  exact i.property.choose_spec.symm.trans ((h eq).trans j.property.choose_spec)

/-- An updatable code exists exactly when the alphabet can name the realized tables. -/
theorem capacity_iff (P : Ranking X A) (M : Type) :
    (∃ store : List X → M, Exact P store ∧ Updatable store) ↔ Nonempty (State P ↪ M) := by
  constructor
  · rintro ⟨store, exactNow, u⟩
    exact state_embeds ((online_iff u).mp exactNow)
  · rintro ⟨code⟩
    obtain ⟨coarse, update⟩ := canonical P
    let store := code ∘ state P
    have u : Updatable store := by
      apply (updatable_iff _).mpr
      exact fun h k eq x => congrArg code ((updatable_iff _).mp update h k (code.injective eq) x)
    refine ⟨store, (online_iff u).mpr ((works_iff P _).mpr ?_), u⟩
    exact fun _ _ eq => (works_iff P _).mp coarse.1 (code.injective eq)

/-- Compiling the delay into the query gives a one-shot decision task
with exactly the same state budget. The actual encoding may change. -/
theorem fits_iff (P : Ranking X A) (n : ℕ) :
    (task P).FitsIn n ↔ ∃ store : List X → Fin n, Exact P store ∧ Updatable store := by
  constructor
  · rintro ⟨_, ok⟩
    exact (capacity_iff P _).mpr (state_embeds ok)
  · rintro ⟨store, h, u⟩
    exact ⟨store, (online_iff u).mp h⟩

/-- The finite capacity is the number of *realized* tables, even if
the query set and the space of histories are infinite. -/
theorem finite_iff (P : Ranking X A) [Fintype (State P)] (n : ℕ) :
    (∃ store : List X → Fin n, Exact P store ∧ Updatable store) ↔
      Fintype.card (State P) ≤ n := by
  rw [capacity_iff, Function.Embedding.nonempty_iff_card_le, Fintype.card_fin]

/-- The exact current ranking is enough as an online state precisely when
two identical rankings never develop differently after one common event. -/
theorem current_iff (P : Ranking X A) :
    (task P).Coarsest P ↔ Updatable P := by
  constructor
  · intro h
    apply (updatable_iff _).mpr
    intro i j eq x
    exact (profile_eq_iff P i j).mp ((works_iff P P).mp h.1 eq) [x]
  · intro u
    refine ⟨(online_iff u).mp (fun _ _ eq => eq), ?_⟩
    intro B f h i j eq
    simpa using (profile_eq_iff P i j).mp ((works_iff P f).mp h eq) []

/-- For a fixed preference on complete histories, comparing two tails
after x is already an available comparison before x. -/
theorem prepend_closed (P : Ranking X A) (prepend : X → A → A)
    (law : ∀ h x a b, P (h ++ [x]) a b ↔ P h (prepend x a) (prepend x b)) :
    (task P).Coarsest P := by
  apply (current_iff P).mpr
  apply (updatable_iff _).mpr
  intro h k eq x
  funext a b
  apply propext
  rw [law, law, eq]

/-- The result applies to arbitrary relations on *infinite* streams, even
if no finite prefix decides a comparison. -/
theorem streams (R : Stream' X → Stream' X → Prop) :
    let P : Ranking X (Stream' X) :=
      fun h a b => R (h.foldr Stream'.cons a) (h.foldr Stream'.cons b)
    (task P).Coarsest P := by
  intro P
  apply prepend_closed P Stream'.cons
  intro h x a b
  simp [P, List.foldr_append]

/-- If a change of recording granularity is invisible to the rankings in
every context, the minimal online memory also ignores it, and conversely. -/
theorem split_iff (P : Ranking (ℕ × X) A) :
    TimeGranularity.CanSplit (state P) ↔ TimeGranularity.CanSplit P := by
  rw [TimeGranularity.canSplit_iff, TimeGranularity.canSplit_iff]
  constructor
  · intro h i j eq
    obtain ⟨ok, u⟩ := canonical P
    exact ((online_iff u).mpr ok.1) (h eq)
  · intro h i j eq
    refine Subtype.ext ((profile_eq_iff P i j).mpr fun z => h ?_)
    unfold TimeGranularity.ticks at *
    rw [List.flatMap_append, List.flatMap_append, eq]

end Rati.Bridge.TemporalCompression
