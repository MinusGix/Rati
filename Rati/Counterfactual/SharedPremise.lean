/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Counterfactual.Memory

/-!
# One shared premise and many conclusions

The common premise is missing. Each conclusion wire may independently
survive. How much information about the surviving set must be retained
before the next query and observation arrive?
-/

namespace Rati.Counterfactual.SharedPremise

open Physics

/-- The root is none. Each conclusion some i has just the root as a premise. -/
def network (I : Type) [DecidableEq I] : RelCloth (Option I) where
  clashes := ∅
  nonempty_clashes := by simp
  deps
    | none => ∅
    | some _ => {none}

variable {I : Type} [DecidableEq I]

def damaged (S : Finset I) : Finset (Option I) := S.image some

private theorem needs_root (u : Option I) : (network I).DependsOn u none := by
  cases u with
  | none => exact (network I).dependsOn_refl _
  | some _ => exact (network I).dependsOn_of_mem_deps (by simp [network])

private theorem only_root {u v : Option I} (h : (network I).DependsOn u v) :
    v = u ∨ v = none := by
  induction h with
  | refl => exact .inl rfl
  | @tail a b _ edge _ =>
    cases a with
    | none => exact (Finset.notMem_empty _ edge).elim
    | some _ => exact .inr (Finset.mem_singleton.mp edge)

variable [Fintype I]

/-- One constant answer handles every possible additional deletion. -/
theorem all_dark (S : Finset I) (u : Option I) (D : Finset (Option I)) :
    (network I).furtherCuts.run (u, D) (damaged S) = false := by
  simp only [RelCloth.furtherCuts, RelCloth.support, decide_eq_false_iff_not]
  intro h
  have hn := h none (needs_root u)
  simp [damaged] at hn

/-- A single fixed repair, adding the missing root, precedes each query. -/
def repaired (I : Type) [DecidableEq I] [Fintype I] : Experiment I (Finset I) Bool :=
  ⟨fun i S => (network I).restore.run (some i, {none}) (damaged S)⟩

theorem repaired_iff (i : I) (S : Finset I) :
    (repaired I).run i S = true ↔ i ∈ S := by
  simp only [repaired, RelCloth.restore, RelCloth.support, decide_eq_true_eq]
  constructor
  · intro h
    simpa [damaged] using h _ ((network I).dependsOn_refl _)
  · intro hi v hv
    rcases only_root hv with rfl | rfl <;> simp [damaged, hi]

/-- With no later evidence every surviving subset must be distinguished. -/
theorem repaired_injective : Function.Injective (repaired I).response := by
  intro S T he
  ext i
  rw [← repaired_iff, ← repaired_iff]
  exact iff_of_eq (congrArg (· = true) (congrFun he i))

theorem repaired_lower {M : Type} [Fintype M] {store : Finset I → M}
    (h : (repaired I).Sufficient store) :
    2 ^ Fintype.card I ≤ Fintype.card M := by
  rw [← Fintype.card_finset]
  exact Fintype.card_le_of_injective store (fun _ _ he => repaired_injective (h he))

/-! ## Free evidence after the message is written -/

variable (visible : I → Prop) [DecidablePred visible]

/-- At decoding time the reasoner can inspect a fixed subset of conclusion
wires. Its message was written before the queried conclusion was chosen. -/
def inspect : DecisionTask I (Finset I) (Finset {i // visible i}) Bool :=
  DecisionTask.predict ⟨fun _ S => S.subtype visible⟩ (repaired I)

theorem inspect_works_iff {M : Type} (store : Finset I → M) :
    (inspect visible).Works store ↔
      Function.Injective (fun S => (store S, S.subtype visible)) := by
  rw [inspect, DecisionTask.predict_works]
  constructor
  · intro h S T he
    apply repaired_injective
    funext i
    exact by_contra fun hn => h (x := S) (y := T)
      ⟨i, congrArg Prod.snd he, hn⟩ (congrArg Prod.fst he)
  · rintro h S T ⟨i, hs, hn⟩ he
    exact hn (congrArg ((repaired I).run i) (h (Prod.ext he hs)))

def hidden (S : Finset I) : Finset {i // ¬ visible i} :=
  S.subtype (fun i => ¬ visible i)

theorem hidden_works : (inspect visible).Works (hidden visible) := by
  rw [inspect_works_iff]
  intro S T he
  ext i
  by_cases hi : visible i
  · simpa using congrArg (fun a => (⟨i, hi⟩ : {i // visible i}) ∈ a) (congrArg Prod.snd he)
  · simpa [hidden] using
      congrArg (fun a => (⟨i, hi⟩ : {i // ¬ visible i}) ∈ a) (congrArg Prod.fst he)

/-- Every unobserved conclusion costs one bit, even for a joint encoding. -/
theorem inspect_lower {M : Type} [Fintype M] {store : Finset I → M}
    (h : (inspect visible).Works store) :
    2 ^ Fintype.card {i // ¬ visible i} ≤ Fintype.card M := by
  let emb := Function.Embedding.subtype (fun i => ¬ visible i)
  have empty (S : Finset {i // ¬ visible i}) : (S.map emb).subtype visible = ∅ := by
    ext i
    simp only [Finset.mem_subtype, Finset.mem_map, Finset.notMem_empty, iff_false]
    rintro ⟨j, _, he⟩
    exact j.property ((show j.val = i.val from he).symm ▸ i.property)
  have hi : Function.Injective (fun S => store (Finset.map emb S)) := by
    intro S T he
    have eq := (inspect_works_iff visible store).mp h
      (show (store (S.map emb), (S.map emb).subtype visible) =
        (store (T.map emb), (T.map emb).subtype visible) from
        Prod.ext he ((empty S).trans (empty T).symm))
    exact Finset.map_injective emb eq
  simpa using Fintype.card_le_of_injective _ hi

/-- A visible bit permits alternative encodings of a hidden bit. The empty
set and the hidden singleton can each share a message with the visible
singleton, but cannot share with each other. -/
theorem inspect_no_coarsest {a b : I} (ha : visible a) (hb : ¬ visible b)
    {M : Type} (store : Finset I → M) : ¬ (inspect visible).Coarsest store := by
  intro h
  have trans := (DecisionTask.coarsest_predict_iff _ (repaired I)).mp
    (show ∃ (B : Type) (f : Finset I → B), (inspect visible).Coarsest f from ⟨M, store, h⟩)
    (x := ∅) (y := {a}) (z := {b})
  have ab : a ≠ b := by rintro rfl; contradiction
  have sep (S : Finset I) (hs : a ∉ S) :
      (inspect visible).Compatible S {a} := by
    apply (DecisionTask.predict_compatible _ _ _ _).mpr
    intro i he
    change S.subtype visible = ({a} : Finset I).subtype visible at he
    have hm : (⟨a, ha⟩ : {i // visible i}) ∈ S.subtype visible :=
      he.symm ▸ (show (⟨a, ha⟩ : {i // visible i}) ∈ ({a} : Finset I).subtype visible by simp)
    exact (hs (Finset.mem_subtype.mp hm)).elim
  have clash := trans (sep ∅ (by simp))
    ((inspect visible).compatible_symm (sep {b} (by simp [ab])))
  have same : (∅ : Finset I).subtype visible = ({b} : Finset I).subtype visible := by
    ext i
    simp only [Finset.mem_subtype, Finset.notMem_empty, Finset.mem_singleton, false_iff]
    exact fun he => hb (he ▸ i.property)
  have eq := (DecisionTask.predict_compatible _ _ _ _).mp clash b same
  have hy : (repaired I).run b {b} = true := (repaired_iff _ _).mpr (by simp)
  exact Finset.notMem_empty b ((repaired_iff _ _).mp (eq.trans hy))

/-! ## Choosing a surviving conclusion -/

/-- One conclusion wire is missing, and the root will be restored.
Any supported conclusion is an acceptable answer. -/
def chooseSurvivor (I : Type) [DecidableEq I] [Fintype I] : DecisionTask Unit I Unit I :=
  ⟨⟨fun _ _ => ()⟩, fun _ missing a => (repaired I).run a (Finset.univ.erase missing) = true⟩

theorem accepts_iff (missing a : I) :
    (chooseSurvivor I).accepts () missing a ↔ a ≠ missing := by
  simp [chooseSurvivor, repaired_iff]

/-- The obstruction bound of one context per answer is sharp. A common
answer exists for every proper subset of the possible missing wires. -/
theorem common_iff (S : Finset I) :
    (∃ a, ∀ i ∈ S, (chooseSurvivor I).accepts () i a) ↔ S ≠ Finset.univ := by
  simp only [accepts_iff]
  constructor
  · rintro ⟨a, h⟩ rfl
    exact h a (Finset.mem_univ a) rfl
  · intro h
    obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (Finset.card_lt_card (show S ⊂ Finset.univ from
        ⟨Finset.subset_univ _, fun hh => h (Finset.Subset.antisymm (Finset.subset_univ _) hh)⟩))
    exact ⟨a, fun i hi he => ha (he.symm ▸ hi)⟩

theorem no_constant {M : Type} (m : M) : ¬ (chooseSurvivor I).Works (fun _ => m) := by
  rw [DecisionTask.works_iff_no_obstruction]
  exact fun h => h ⟨m, (), (), id, fun a => ⟨rfl, rfl, by simp [accepts_iff]⟩⟩

/-- One bit suffices for any number of conclusions greater than one. -/
theorem bit_suffices {a b : I} (h : a ≠ b) :
    (chooseSurvivor I).Works (fun i => decide (i = a)) := by
  refine ⟨fun flag _ _ => if flag then b else a, ?_⟩
  rintro ⟨⟩ i
  apply (accepts_iff _ _).mpr
  by_cases he : i = a
  · simp [he, Ne.symm h]
  · simp [he, Ne.symm he]

/-- With three or more choices, every pair is compatible. -/
theorem pair_survives (hn : 3 ≤ Fintype.card I) (i j : I) :
    (chooseSurvivor I).Compatible i j := by
  have small : ({i, j} : Finset I).card < Fintype.card I := by
    have h := Finset.card_insert_le i ({j} : Finset I)
    rw [Finset.card_singleton] at h
    omega
  have proper : ({i, j} : Finset I) ≠ Finset.univ := by
    intro he
    rw [he, Finset.card_univ] at small
    exact lt_irrefl _ small
  obtain ⟨a, ok⟩ := (common_iff _).mpr proper
  rintro ⟨⟩ _
  exact ⟨a, ok i (by simp), ok j (by simp)⟩

/-- Even a transitive compatibility relation need not yield a coarsest
representation once several answers are acceptable. -/
theorem survivor_no_coarsest (hn : 3 ≤ Fintype.card I) {M : Type} (store : I → M) :
    ¬ (chooseSurvivor I).Coarsest store := by
  intro h
  have feasible : ∀ q i, ∃ a, (chooseSurvivor I).accepts q i a := by
    obtain ⟨read, ok⟩ := h.1
    exact fun q i => ⟨_, ok q i⟩
  have eq := (((chooseSurvivor I).coarsest_iff feasible store).mp h).2
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  have same : store = fun _ => store i :=
    funext fun j => (eq j i).mpr (pair_survives hn j i)
  exact no_constant (I := I) (store i) (same ▸ h.1)

end Rati.Counterfactual.SharedPremise
