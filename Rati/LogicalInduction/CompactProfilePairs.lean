/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileHierarchy

/-!
# Explicit row tests witnessing every step

Row 2i and row 2i+1 could be interleaved in any order. We index
them by ordered pairs (0,i) and (1,i). Require that whenever the
second row has only finitely many ones, the first does too.
One trader per implication suffices, and every such trader is needed.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {g : Bits → Bits}

theorem Team.pull (h : Team n S) (read : ∀ i, Reads (fun u => g u i)) :
    Team n {u | g u ∈ S} := by
  obtain ⟨B, C, b, c, law⟩ := h
  exact ⟨fun i => {u | g u ∈ B i}, fun i => {u | g u ∈ C i}, fun i => (b i).pull read,
    fun i => (c i).pull read, fun u => law (g u)⟩

def Short (u : Bits) (b i : ℕ) := Quiet fun j => u (Nat.pair (Nat.pair b i) j)

def PairRows (n : ℕ) : Set Bits := {u | ∀ i : Fin n, Short u 0 i ∨ ¬ Short u 1 i}

theorem Team.reduction (h : Team n S) : ∃ g, Past g ∧ ∀ u, u ∈ S ↔ g u ∈ PairRows n := by
  obtain ⟨B, C, b, c, law⟩ := h
  choose f first left using fun i => (b i).schedule
  choose r second right using fun i => (c i).schedule
  let rows (a : ℕ) := if h : a.unpair.2 < n then
    if a.unpair.1 = 0 then f ⟨_, h⟩ else r ⟨_, h⟩
    else fun _ _ => false
  have early (a) : Past (rows a) := by
    unfold rows
    split
    · split
      · exact first _
      exact second _
    exact fun _ _ _ _ => rfl
  let g (u : Bits) (k : ℕ) := rows k.unpair.1 u k.unpair.2
  refine ⟨g, ?_, fun u => ?_⟩
  · intro u v k same
    have le : k.unpair.2 ≤ k := (Nat.right_le_pair ..).trans_eq (Nat.pair_unpair k)
    exact early _ (same.mono le)
  rw [law]
  apply forall_congr'
  intro i
  simpa [Short, g, rows, i.isLt] using or_congr (left i u) (right i u).not

theorem pairs_strict (n : ℕ) : ¬ Team n (PairRows (n+1)) := by
  obtain ⟨g, early, good⟩ := (hierarchy n).1.reduction
  intro h
  have eq : (trial n)ᶜ = {u | g u ∈ PairRows (n+1)} := Set.ext good
  exact (hierarchy n).2 (eq.symm ▸ h.pull early.read)

noncomputable def pairs (n : ℕ) (i : Fin n) : Strategy :=
  Downside.trade (tick (Nat.pair 0 i)) (tick (Nat.pair 1 i))

theorem pairs_read (n : ℕ) : LocalOrders (pairs n) :=
  fun _ => Downside.locality (tick_past _) (tick_past _)

theorem pairs_causal (n : ℕ) : ∀ i, IsCausal (pairs n i) :=
  fun _ => Downside.causal (tick_past _) (tick_past _)

theorem joint_pairs (n : ℕ) : Joint (pairs n) (PairRows n) := by
  intro P
  rw [protects_iff]
  apply forall_congr'
  intro i
  exact (Downside.safe _ _ P).trans (or_congr (tick_iff ..) (tick_iff ..).not)

theorem no_smaller (n : ℕ) (U : Fin n → Strategy) (read : LocalOrders U) :
    ∃ u, ¬ (Protects bits bitPayoff U (quote u) ↔
      Protects bits bitPayoff (pairs (n+1)) (quote u)) := by
  by_contra! same
  have eq : {u | Protects bits bitPayoff U (quote u)} = PairRows (n+1) := by
    ext u
    have law := (same u).trans (joint_pairs _ (quote u))
    rw [tape_quote] at law
    exact law
  exact pairs_strict n (eq ▸ team_chart read)

end Rati.LogicalInduction.Compact.Profile
