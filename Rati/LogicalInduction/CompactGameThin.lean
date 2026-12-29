/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameNeighborhood

/-!
# How many questions matter to one market problem?

On a countable claim language any menu sequence needs only a
countable subfamily of a possibly uncountable language of reports.
It preserves all completed rows, and therefore the answer to the
price game for every possible stream of evidence.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

def restrict (R : Reports Φ I X) (K : Set I) : Reports Φ K X where
  ask i := R.ask i.val
  read i := R.read i.val

theorem determines_restrict (R : Reports Φ I X) (K : Set I) :
    R.Determines (R.restrict K) := by
  intro p i
  let x : Fact Φ I X := .inr (i.val, R.ask i.val p)
  refine ⟨{x}, fun f hf => ?_, fun _ ok => ok x (mem_singleton_self _)⟩
  rw [mem_singleton.mp hf]
  exact rfl

noncomputable def uses (F : Finset (Fact Φ I X)) : Finset I := by
  classical
  exact F.biUnion mentions

theorem remember {K : Set I} (incl : ∀ i ∈ uses S, i ∈ K)
    (lim : (R.restrict K).view.Limit p u) (pass : R.satisfies p S) :
    ∀ᶠ r in u, R.satisfies r S := by
  classical
  apply (eventually_all_finset _).mpr
  rintro (⟨a, b⟩ | ⟨j, y⟩) mem
  · exact lim.2 a b (pass _ mem)
  have inside : j ∈ uses S := mem_biUnion.mpr ⟨_, mem, mem_singleton_self _⟩
  exact (lim.1 ⟨j, incl j inside⟩).mono fun r h => h.trans (pass _ mem)

variable [Countable Φ]

theorem thin_at (R : Reports Φ I X) (A : Set (Φ → ℚ)) :
    ∃ K : Set I, K.Countable ∧ ∀ L ⊇ K, (R.restrict L).closure A = R.closure A := by
  let rejects (F : Finset (Fact Φ I X)) (p) :=
    R.satisfies p F ∧ ¬ ∃ r ∈ A, R.satisfies r F
  have read (F) : Reads (rejects F) :=
    (R.satisfies_reads F).map fun ok => ok ∧ ¬ ∃ r ∈ A, R.satisfies r F
  obtain ⟨T, small, covers⟩ := Reads.thin read
  let K := ⋃ F ∈ T, (uses F : Set I)
  refine ⟨K, small.biUnion (fun F _ => (uses F).countable_toSet),
    fun L larger => Set.Subset.antisymm ?_ ((R.determines_restrict L).subset A)⟩
  intro p inside
  by_contra bad
  have rejected : ∃ F, rejects F p := by
    by_contra no
    exact bad fun F pass => of_not_not fun fail => no ⟨F, pass, fail⟩
  obtain ⟨F, hF, pass, fail⟩ := covers p rejected
  obtain ⟨v, lim, fit⟩ := closure_iff.mp inside
  have incl (i) (hi : i ∈ uses F) : i ∈ L := larger (Set.mem_biUnion hF hi)
  exact fail (fit.and (remember incl lim pass)).exists

theorem thin (R : Reports Φ I X) (D : ℕ → Set (Φ → ℚ)) :
    ∃ K : Set I, K.Countable ∧ ∀ L ⊇ K, (R.restrict L).rows D = R.rows D := by
  choose S small keep using fun n => R.thin_at (D n)
  refine ⟨⋃ n, S n, Set.countable_iUnion small, fun L larger => funext fun n => ?_⟩
  exact keep n L fun _ h => larger (Set.mem_iUnion_of_mem n h)

theorem thin_joint (R : Reports Φ I X) (D : ℕ → Set (Φ → ℚ)) :
    ∃ K : Set I, K.Countable ∧ ∀ L ⊇ K, ∀ (W : WorldStream World) (eval : World → Φ → ℚ),
      (R.restrict L).Joint W eval D ↔ R.Joint W eval D := by
  obtain ⟨K, small, keep⟩ := R.thin D
  refine ⟨K, small, fun L bigger W eval => ?_⟩
  rw [joint_iff, joint_iff, keep L bigger]

end Reports

end Game

end Rati.LogicalInduction.Compact
