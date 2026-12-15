/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Trace
public import Mathlib.Data.Fintype.Powerset

/-!
# Decay and shared causes of failure

Each observation travels through a set of components. An erased component
silences all routes through it. A faulty component permits arbitrary Boolean
reports on those routes. Components can be shared by many routes.
-/

@[expose] public section

namespace Rati.Physics.Trace

variable {R D : Type}

/-- A reader can inspect its own routes from arrival until expiry. -/
def window (sees : R → Bool) (arrive expire : R → ℕ) (t : ℕ) (r : R) : Bool :=
  sees r && decide (arrive r ≤ t ∧ t < expire r)

variable (path : R → Finset D) (live : R → Bool)

/-- Every allowed set of components misses at least one active route. -/
def Survives (n : ℕ) : Prop :=
  ∀ C : Finset D, C.card ≤ n → ∃ r, live r = true ∧ Disjoint (path r) C

/-- Pooling records permits a different surviving reader for each common fault set. -/
theorem pool_iff (other : R → Bool) (n : ℕ) :
    Survives path (fun r => live r || other r) n ↔
      ∀ C : Finset D, C.card ≤ n →
        (∃ r, live r = true ∧ Disjoint (path r) C) ∨
        (∃ r, other r = true ∧ Disjoint (path r) C) := by
  simp only [Survives, Bool.or_eq_true, or_and_right, exists_or]

/-- With one separate component per route, counting live routes is exact. -/
theorem separate_iff [Fintype R] (n : ℕ) :
    Survives (fun r => {r}) live n ↔ n < (Finset.univ.filter fun r => live r).card := by
  let A := Finset.univ.filter fun r => live r
  constructor
  · intro h
    by_contra! small
    obtain ⟨r, hr, ok⟩ := h A small
    exact Finset.disjoint_singleton_left.mp ok (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩)
  · intro h C hc
    obtain ⟨r, hr, safe⟩ := Finset.exists_mem_notMem_of_card_lt_card (hc.trans_lt h)
    exact ⟨r, (Finset.mem_filter.mp hr).2, Finset.disjoint_singleton_left.mpr safe⟩

/-- No number of downstream copies can bypass a vulnerable common component. -/
theorem shared_failure (d : D) (shared : ∀ r, live r = true → d ∈ path r)
    {n : ℕ} (pos : 1 ≤ n) : ¬ Survives path live n := by
  intro h
  obtain ⟨r, on, ok⟩ := h {d} (by simpa)
  exact Finset.disjoint_singleton_right.mp ok (shared r on)

variable [DecidableEq D]

/-- Erasures are observable as absence. A fault can only substitute a bit.
The same two component sets govern the whole observation. -/
def Possible (e f : ℕ) (b : Bool) (o : R → Option Bool) : Prop :=
  ∃ Z F : Finset D, Z.card ≤ e ∧ F.card ≤ f ∧ ∀ r,
    if live r = true ∧ Disjoint (path r) Z then
      ∃ v : Bool, o r = some v ∧ (Disjoint (path r) F → v = b)
    else o r = none

def fanout (e f : ℕ) : Trace Bool (R → Option Bool) where
  possible := Possible path live e f
  total b := by
    refine ⟨fun r => if live r then some b else none, ∅, ∅, by simp, by simp, fun r => ?_⟩
    cases h : live r <;> simp [h]

private theorem split_cover {C : Finset D} {a b : ℕ} (size : C.card ≤ a + b) :
    ∃ A B : Finset D, A.card ≤ a ∧ B.card ≤ b ∧ A ∪ B = C := by
  obtain ⟨A, sub, count⟩ := Finset.exists_subset_card_eq (min_le_right a C.card)
  refine ⟨A, C \ A, by omega, ?_, Finset.union_sdiff_of_subset sub⟩
  rw [Finset.card_sdiff_of_subset sub]
  omega

/-- An ambiguous observation gives a cover. Only one erasure set is
needed since silence cannot be mistaken for a Boolean report. -/
private theorem no_ambiguity {e f : ℕ} (safe : Survives path live (e + 2 * f)) :
    ¬ (fanout path live e f).Confusable false true := by
  rintro ⟨o, ⟨Z, F, hz, hf, left⟩, Z', G, _, hg, right⟩
  have size : (Z ∪ (F ∪ G)).card ≤ e + 2 * f := by
    have := Finset.card_union_le Z (F ∪ G)
    have := Finset.card_union_le F G
    omega
  obtain ⟨r, on, clean⟩ := safe _ size
  rw [Finset.disjoint_union_right, Finset.disjoint_union_right] at clean
  specialize left r
  specialize right r
  rw [ite_eq_left ⟨on, clean.1⟩] at left
  obtain ⟨v, report, hv⟩ := left
  split at right
  · obtain ⟨w, other, hw⟩ := right
    rw [hv clean.2.1] at report
    rw [hw clean.2.2, report] at other
    contradiction
  · rw [report] at right
    contradiction

/-- Conversely split a cover into erasures and two competing explanations
of the same observation. -/
private theorem ambiguity {e f : ℕ} (lost : ¬ Survives path live (e + 2 * f)) :
    (fanout path live e f).Confusable false true := by
  unfold Survives at lost
  push Not at lost
  obtain ⟨C, size, hit⟩ := lost
  obtain ⟨Z, rest, hz, hr, rfl⟩ := split_cover size
  rw [Nat.two_mul] at hr
  obtain ⟨F, G, hf, hg, rfl⟩ := split_cover hr
  let o := fun r => if live r = true ∧ Disjoint (path r) Z then
    some (decide (¬ Disjoint (path r) F)) else none
  refine ⟨o, ⟨Z, F, hz, hf, fun r => ?_⟩, Z, G, hz, hg, fun r => ?_⟩
  · unfold o
    split
    · exact ⟨_, rfl, fun clean => by simp [clean]⟩
    · rfl
  · unfold o
    split
    · rename_i h
      exact ⟨_, rfl, fun clean => decide_eq_true fun other => hit r h.1
        (Finset.disjoint_union_right.mpr ⟨h.2, Finset.disjoint_union_right.mpr ⟨other, clean⟩⟩)⟩
    · rfl

/-- Exact propagation is governed by a cover of the live routes by
components, with one unit per erasure and two per arbitrary fault. -/
theorem fanout_iff (e f : ℕ) :
    (fanout path live e f).Recoverable ↔ Survives path live (e + 2 * f) := by
  rw [recoverable_iff]
  exact ⟨fun h => of_not_not fun bad => h (ambiguity path live bad), no_ambiguity path live⟩

section History
variable {J : Type} (views : J → R → Bool)

/-- One set of erased components and one set of faulty components for all
times or readers. Faulty reports may still vary between observations. -/
def persistent (e f : ℕ) : Trace Bool (J × R → Option Bool) :=
  fanout (fun jr => path jr.2) (fun jr => views jr.1 jr.2) e f

/-- Different samples may rely on different clean routes. -/
theorem persistent_iff (e f : ℕ) :
    (persistent path views e f).Recoverable ↔
      ∀ C : Finset D, C.card ≤ e + 2 * f →
        ∃ j r, views j r = true ∧ Disjoint (path r) C := by
  rw [persistent, fanout_iff]
  simp only [Survives, Prod.exists]

/-- When every sample gets its own fault allowance, some single sample
must already work against every cover. -/
theorem changing_iff (e f : ℕ) :
    (batch fun j => fanout path (views j) e f).Recoverable ↔
      ∃ j, ∀ C : Finset D, C.card ≤ e + 2 * f →
        ∃ r, views j r = true ∧ Disjoint (path r) C := by
  simp only [batch_iff, fanout_iff, Survives]

end History

section Samples
variable [DecidableEq R] (source : R → D)

/-- A sample reads a single component. Different times or ports may read
the same component. Unselected samples leave no report. -/
def samples (A : Finset R) (e f : ℕ) : Trace Bool (R → Option Bool) :=
  fanout (fun r => {source r}) (fun r => decide (r ∈ A)) e f

theorem samples_iff (A : Finset R) (e f : ℕ) :
    (samples source A e f).Recoverable ↔ e + 2 * f < (A.image source).card := by
  rw [samples, fanout_iff]
  constructor
  · intro safe
    by_contra! small
    obtain ⟨r, hr, clean⟩ := safe _ small
    exact Finset.disjoint_singleton_left.mp clean
      (Finset.mem_image_of_mem source (of_decide_eq_true hr))
  · intro big C size
    obtain ⟨d, hd, free⟩ := Finset.exists_mem_notMem_of_card_lt_card (size.trans_lt big)
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hd
    exact ⟨r, decide_eq_true hr, Finset.disjoint_singleton_left.mpr free⟩

/-- A sufficient collection contains a sufficient subcollection with
at most one sample per required component. -/
theorem select_samples {offers : Finset R} {e f : ℕ}
    (enough : e + 2 * f < (offers.image source).card) :
    ∃ A ⊆ offers, A.card ≤ e + 2 * f + 1 ∧ (samples source A e f).Recoverable := by
  obtain ⟨B, sub, size⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt enough)
  have witness (d : ↥B) : ∃ r ∈ offers, source r = d.val :=
    Finset.mem_image.mp (sub d.property)
  let pick (d : ↥B) := Classical.choose (witness d)
  have spec (d : ↥B) : pick d ∈ offers ∧ source (pick d) = d.val :=
    Classical.choose_spec (witness d)
  let A := Finset.univ.image pick
  have covers : B ⊆ A.image source := by
    intro d hd
    exact Finset.mem_image.mpr ⟨pick ⟨d, hd⟩,
      Finset.mem_image_of_mem pick (Finset.mem_univ _), (spec _).2⟩
  refine ⟨A, ?_, ?_, (samples_iff source A e f).mpr ?_⟩
  · intro r hr
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hr
    exact (spec d).1
  · exact Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_coe, size])
  · exact (show e + 2 * f < B.card by omega).trans_le (Finset.card_le_card covers)

end Samples

section Finite
variable [Fintype R] [Fintype D]

instance (e f : ℕ) (b : Bool) (o : R → Option Bool) :
    Decidable (Possible path live e f b o) := by unfold Possible; infer_instance

instance (n : ℕ) : Decidable (Survives path live n) := by unfold Survives; infer_instance

/-- Executable test for a deployment, independent of the transmitted value. -/
def reliable (e f : ℕ) : Bool := decide (Survives path live (e + 2 * f))

theorem reliable_iff (e f : ℕ) :
    reliable path live e f = true ↔ (fanout path live e f).Recoverable := by
  rw [reliable, decide_eq_true_eq, fanout_iff]

/-- Exhaustive decoder for finite examples. Accept true iff it is consistent
with the entire received record and the fault allowances. -/
def decode (e f : ℕ) (o : R → Option Bool) : Bool :=
  decide (Possible path live e f true o)

theorem decode_correct {e f : ℕ} (safe : Survives path live (e + 2 * f))
    {b : Bool} {o : R → Option Bool} (ok : Possible path live e f b o) :
    decode path live e f o = b := by
  cases b
  · exact decide_eq_false fun alt => no_ambiguity path live safe ⟨o, ok, alt⟩
  · exact decide_eq_true ok

end Finite

end Rati.Physics.Trace
