/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileTeam
import Rati.LogicalInduction.CompactProfileRows

/-!
# A strict hierarchy for finite teams

Encode each implication by two rows of Fσ tests and apply the team
to its own code. The opposite answer costs at most one extra trader.
The proof also separates one arbitrary trader from any finite number
of traders whose losses are bounded on every path.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {I : Type*} {B C : I → Set Bits}

def universal (i : ℕ) : Set Bits := {u | ∃ j, u ∈ Row i j}

theorem universal_class (i : ℕ) : FSigma (universal i) :=
  ⟨Row i, row_closed i, fun _ => Iff.rfl⟩

theorem universal_law (h : ∀ i, FSigma (A i)) :
    ∃ e, ∀ i, e ∈ A i ↔ e ∈ universal i := by
  unfold FSigma at h
  choose tests closed law using h
  obtain ⟨e, agree⟩ := represent tests closed
  exact ⟨e, fun i => (law i e).trans (exists_congr fun j => agree i j)⟩

theorem universal_strict (i : ℕ) : ¬ FSigma (universal i)ᶜ := by
  intro assumed
  obtain ⟨e, agree⟩ := universal_law (A := fun _ => (universal i)ᶜ) fun _ => assumed
  exact iff_not_self (agree i).symm

theorem empty_class : FSigma ∅ := Closed.fsigma fun _ _ => ⟨0, fun _ _ => id⟩

theorem finite_funded [Finite I] {T : I → Strategy} (read : LocalOrders T)
    (low : ∀ i u, BoundedBelowStream bits bitPayoff (quote u) (T i (quote u))) :
    FSigma {u | Protects bits bitPayoff T (quote u)} := by
  classical
  let := Fintype.ofFinite I
  have h (i : I) : FSigma (Passes (sheet T) i) := funded (sheet_reads read) i (low i)
  have eq : {u | Protects bits bitPayoff T (quote u)} =
      {u | ∀ i ∈ univ, u ∈ Passes (sheet T) i} := by
    ext u
    simp only [Set.mem_ofPred_eq, protects_iff, mem_univ, forall_true_left]
    rfl
  rw [eq]
  exact fsigma_all h _

theorem risk_separation :
    (∃ t, IsCausal t ∧ Local t ∧ Outcome t (universal 0)ᶜ) ∧
    ∀ {I : Type*} [Finite I] (T : I → Strategy), LocalOrders T →
      (∀ i u, BoundedBelowStream bits bitPayoff (quote u) (T i (quote u))) →
        ¬ Joint T (universal 0)ᶜ := by
  constructor
  · exact Single.trader ⟨_, _, empty_class, universal_class 0, fun _ => by simp⟩
  intro I _ T read low ok
  apply universal_strict 0
  have eq : (universal 0)ᶜ = {u | Protects bits bitPayoff T (quote u)} := by
    ext u
    have law := ok (quote u)
    rw [tape_quote] at law
    exact law.symm
  rw [eq]
  exact finite_funded read low

/-- Evaluate n implications stored in the input itself. -/
def trial (n : ℕ) : Set Bits :=
  {u | ∀ i : Fin n, u ∈ universal (Nat.pair 0 i) ∨ u ∉ universal (Nat.pair 1 i)}

theorem trial_class (n : ℕ) : Team n (trial n) :=
  ⟨_, _, fun i => universal_class (Nat.pair 0 i), fun i => universal_class (Nat.pair 1 i),
    fun _ => Iff.rfl⟩

theorem trial_strict (n : ℕ) : ¬ Team n (trial n)ᶜ := by
  rintro ⟨B, C, b, c, law⟩
  let A (k : ℕ) := if h : k.unpair.2 < n then
    if k.unpair.1 = 0 then B ⟨_, h⟩ else C ⟨_, h⟩
    else ∅
  have all (k) : FSigma (A k) := by
    unfold A
    split
    · split
      · exact b _
      exact c _
    exact empty_class
  obtain ⟨e, agree⟩ := universal_law all
  have left (i : Fin n) : e ∈ B i ↔ e ∈ universal (Nat.pair 0 i) := by
    simpa [A, i.isLt] using agree (Nat.pair 0 i)
  have right (i : Fin n) : e ∈ C i ↔ e ∈ universal (Nat.pair 1 i) := by
    simpa [A, i.isLt] using agree (Nat.pair 1 i)
  have same : e ∈ (trial n)ᶜ ↔ e ∈ trial n :=
    (law e).trans (forall_congr' fun i => or_congr (left i) (right i).not)
  exact iff_not_self same.symm

theorem hierarchy (n : ℕ) : Team (n+1) (trial n)ᶜ ∧ ¬ Team n (trial n)ᶜ :=
  ⟨(trial_class n).compl, trial_strict n⟩

end Rati.LogicalInduction.Compact.Profile
