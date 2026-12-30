/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceObservable

/-!
# Countable Borel choice

Take the least successful index. Add a fallback on inputs where no
test succeeds so the choice function is total.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits)
variable {α β ι : Type*} {f : Bits → α} {S : Set Bits} {U : ι → Set Bits}

theorem Borel.pick_nat {A : ℕ → Set Bits} (h : ∀ n, Borel (A n)) :
    ∃ f : Bits → ℕ, Observable f ∧ ∀ u, (∃ n, u ∈ A n) → u ∈ A (f u) := by
  classical
  let fail := {u | ∃ n, u ∈ A n}ᶜ
  let V n := A n ∪ fail
  have valid (n) : Borel (V n) := (h n).or (Borel.union h).compl
  have total (u) : ∃ n, u ∈ V n := by
    by_cases hit : ∃ n, u ∈ A n
    · obtain ⟨n, ok⟩ := hit
      exact ⟨n, .inl ok⟩
    exact ⟨0, .inr hit⟩
  refine ⟨fun u => Nat.find (total u), fun n => ?_, fun u hit =>
    (Nat.find_spec (total u)).resolve_right (not_not.mpr hit)⟩
  let earlier (j) := {u | j < n → u ∉ V j}
  have good (j) : Borel (earlier j) := by
    by_cases lt : j < n
    · simpa only [earlier, lt, true_implies] using (show Borel {u | u ∉ V j} from
        (valid j).compl)
    exact .basic fun _ out => (out fun lt' => (lt lt').elim).elim
  have eq : {u | Nat.find (total u) = n} = V n ∩ {u | ∀ j, u ∈ earlier j} :=
    Set.ext fun u => Nat.find_eq_iff (total u)
  rw [eq]
  exact (valid n).and (Borel.all good)

theorem Borel.pick [Countable ι] [Nonempty ι] (h : ∀ i, Borel (U i)) :
    ∃ f : Bits → ι, Observable f ∧ ∀ u, (∃ i, u ∈ U i) → u ∈ U (f u) := by
  obtain ⟨p, onto⟩ := exists_surjective_nat ι
  obtain ⟨f, obs, law⟩ := Borel.pick_nat (A := fun n => U (p n)) fun n => h _
  refine ⟨_, obs.map p, fun u hit => law u ?_⟩
  obtain ⟨i, ok⟩ := hit
  obtain ⟨n, rfl⟩ := onto i
  exact ⟨n, ok⟩

end Existence

end Rati.LogicalInduction.Compact
