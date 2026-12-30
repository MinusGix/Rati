/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReadsChoice

/-!
# Thinning families of observations

A countable input alphabet and a countable set of coordinates give
countably many finite records. Even an uncountable collection of
tests with finite witnesses has a countable subfamily with exactly
the same positive region.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Reads

variable {C V I : Type*} [Countable C] [Countable V]

/-- Only the positive cases of the tests need finite witnesses. -/
theorem subcover (test : I → (C → V) → Prop)
    (openTest : ∀ i p, test i p →
      ∃ F : Finset C, ∀ q, (∀ c ∈ F, p c = q c) → test i q) :
    ∃ S : Set I, S.Countable ∧ ∀ p, (∃ i, test i p) → ∃ j ∈ S, test j p := by
  classical
  let good (F : Finset (C × V)) (i : I) :=
    ∀ q : C → V, (∀ z ∈ F, q z.1 = z.2) → test i q
  let keys := {F : Finset (C × V) // ∃ i, good F i}
  let select (F : keys) : I := F.property.choose
  refine ⟨Set.range select, Set.countable_range _, ?_⟩
  rintro p ⟨i, hit⟩
  obtain ⟨T, ok⟩ := openTest i p hit
  let F := T.image fun c => (c, p c)
  have use : good F i := by
    intro q agree
    exact ok q fun c hc => (agree (c, p c) (mem_image_of_mem _ hc)).symm
  let x : keys := ⟨F, i, use⟩
  refine ⟨select x, Set.mem_range_self _, x.property.choose_spec p ?_⟩
  intro z hz
  obtain ⟨c, _, rfl⟩ := mem_image.mp (show z ∈ F from hz)
  exact rfl

theorem thin {test : I → (C → V) → Prop} (read : ∀ i, Reads (test i)) :
    ∃ S : Set I, S.Countable ∧ ∀ p, (∃ i, test i p) → ∃ j ∈ S, test j p := by
  apply subcover
  intro i p hit
  obtain ⟨F, agree⟩ := read i p
  exact ⟨F, fun q eq => (agree q eq) ▸ hit⟩

end Reads

end Rati.LogicalInduction.Compact
