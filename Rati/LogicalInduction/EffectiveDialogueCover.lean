/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveDialogue

/-!
# Stopping at the first matching finite test

We use the countable subcover property only for covers by basic
cylinders. It holds for a countable promise, for a countable language,
and for the full binary cube even with uncountably many tests.
-/

namespace Rati.LogicalInduction.Universal.Effective.Dialogue

open Adaptive Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {A : Set (ι → Bool)} {r : (ι → Bool) → Policy Φ}

open Finset

theorem matches_self {S : Finset ι} {v : ι → Bool} : Match S v v :=
  fun _ _ => rfl

/-- For a nonempty promise this is the Lindelöf property for basic
neighborhoods specified by finitely many coordinates. -/
def CountableSubcover (A : Set (ι → Bool)) : Prop :=
  ∀ ask : A → Finset ι, ∃ tape : ℕ → A, ∀ v : A, ∃ i, Match (ask (tape i)) v (tape i)

theorem subcover_of_countable (count : A.Countable) (ne : A.Nonempty) :
    CountableSubcover A := by
  have : Countable A := Set.countable_coe_iff.mpr count
  have : Nonempty A := ne.to_subtype
  obtain ⟨tape, hits⟩ := exists_surjective_nat A
  intro ask
  refine ⟨tape, fun v => ?_⟩
  obtain ⟨i, rfl⟩ := hits v
  exact ⟨i, matches_self⟩

theorem subcover_truthful (test : ι → ℚ → Bool) : CountableSubcover (truthful test) :=
  subcover_of_countable (truthful_countable test) ⟨_, truthful_mem le_rfl zero_le_one⟩

theorem subcover_of_countable_tests [Countable ι] (ne : A.Nonempty) :
    CountableSubcover A := by
  classical
  intro ask
  let key := fun v : A => (ask v, (ask v).filter fun i => v.val i)
  obtain ⟨v, hv⟩ := ne
  have : Nonempty A := ⟨v, hv⟩
  obtain ⟨seq, cover⟩ := (Set.to_countable (Set.range key)).exists_eq_range
    (Set.range_nonempty _)
  have rep (n) : ∃ w, key w = seq n := by
    change seq n ∈ Set.range key
    rw [cover]
    exact Set.mem_range_self n
  choose tape picked using rep
  refine ⟨tape, fun x => ?_⟩
  have hx : key x ∈ Set.range seq := cover ▸ Set.mem_range_self x
  obtain ⟨n, eq⟩ := hx
  have keq := (picked n).trans eq
  obtain ⟨fst, snd⟩ := Prod.mk.inj keq
  refine ⟨n, fun i hi => Bool.eq_iff_iff.mpr ?_⟩
  have h := Finset.ext_iff.mp snd.symm i
  rw [← fst] at h
  simpa [hi] using h

theorem subcover_univ : CountableSubcover (Set.univ : Set (ι → Bool)) := by
  classical
  intro ask
  have uniform : ∃ S : Finset ι, ∀ x : ι → Bool,
      ∃ v : (Set.univ : Set (ι → Bool)), ask v ⊆ S ∧ Match (ask v) x v := by
    by_contra! fail
    choose x miss using fail
    obtain ⟨v, cluster⟩ := consistent_answers x
    let w : (Set.univ : Set (ι → Bool)) := ⟨v, trivial⟩
    obtain ⟨T, sub, ok⟩ := cluster (ask w)
    exact miss T w sub ok
  obtain ⟨S, hit⟩ := uniform
  let tape := fun b : Finset ι => fun i => decide (i ∈ b)
  choose pick sub eq using fun b => hit (tape b)
  let seq := Set.enumerateCountable S.powerset.countable_toSet ∅
  refine ⟨fun n => pick (seq n), fun x => ?_⟩
  let b := S.filter fun i => x.val i
  have mem : b ∈ (S.powerset : Set (Finset ι)) := mem_powerset.mpr (filter_subset ..)
  obtain ⟨n, same⟩ : b ∈ Set.range seq := Set.subset_range_enumerate _ _ mem
  refine ⟨n, ?_⟩
  change Match (ask (pick (seq n))) x (pick (seq n))
  rw [same]
  intro i hi
  exact (show x.val i = tape b i by simp [tape, b, sub b hi]).trans (eq b i hi)

/-- Test members of a countable subcover in order. At a promised
answer tape the first hit and every earlier miss are witnessed by a
finite union of finite test sets. -/
theorem CountableSubcover.choose (cover : CountableSubcover A)
    (ask : A → Finset ι) :
    ∃ pick : (ι → Bool) → A, ∀ v ∈ A, Match (ask (pick v)) v (pick v) ∧
      ∃ S : Finset ι, ∀ w ∈ A, Match S w v → pick w = pick v := by
  classical
  obtain ⟨seq, hits⟩ := cover ask
  let good := fun v i => Match (ask (seq i)) v (seq i)
  let first := fun v => if h : ∃ i, good v i then Nat.find h else 0
  refine ⟨fun v => seq (first v), fun v hv => ?_⟩
  have h : ∃ i, good v i := hits ⟨v, hv⟩
  have found : first v = Nat.find h := dite_eq_left h
  have tick := Nat.find_spec h
  refine ⟨?_, (range (Nat.find h + 1)).biUnion (fun i => ask (seq i)), fun w hw eq => ?_⟩
  · change good v (first v)
    rw [found]
    exact tick
  have agree (i : ℕ) (le : i ≤ Nat.find h) : good w i ↔ good v i := by
    have same : Match (ask (seq i)) w v := eq.mono fun _ hj =>
      mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), hj⟩
    exact ⟨fun ok j hj => (same j hj).symm.trans (ok j hj),
      fun ok j hj => (same j hj).trans (ok j hj)⟩
  have reach : ∃ i, good w i := hits ⟨w, hw⟩
  have le := Nat.find_min' reach ((agree _ le_rfl).mpr tick)
  have ge := Nat.find_min' h ((agree _ le).mp (Nat.find_spec reach))
  exact congrArg seq ((dite_eq_left reach).trans ((le.antisymm ge).trans found.symm))

end Rati.LogicalInduction.Universal.Effective.Dialogue
