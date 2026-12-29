/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBranch

/-!
# A finite record for each date, valid for all future decisions

The record may grow from one date to another. For a given date there
is a single list, chosen before the market starts. When combining
countably many delayed strategies, only the first i+1 strategies
need to record anything on date i.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Announcement

open BooleanFrontier
open Barrier (Solvent Family)
open Game (Funded Defeats Delayed Strategy High)
open Adaptive (Policy)
open Universal (FiniteUpside)

variable {Φ World C V I : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q H : Market Φ ℚ} {s : Set World}
  {p : Φ → ℚ} {a b : Gamble Φ ℚ} {n m i : ℕ} {c d K ε : ℚ}

namespace Branch

open Game (capital)
open Game.Replay (Request)
open Chain (Screen Screenable Move)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {A B : Set (Φ → ℚ)} {x y : (Φ → ℚ) → ℚ}
  {H₀ : ℕ → Set ((Φ → ℚ) → ℚ)} {L M : Request Φ} {z u : Strategy Φ} {f : Family Φ}


variable {V : Market Φ ℚ → Prop} {F G : ℕ → Finset ((Φ → ℚ) → ℚ)}

def Code (z : Strategy Φ) :=
  ∀ t, ∃ d : DayStrategy Φ ℚ, d.rank ≤ t ∧ ∀ P, d.toPortfolio P = z P t

def Valid (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (F : ℕ → Finset ((Φ → ℚ) → ℚ)) :=
  ∀ i, ∀ x ∈ F i, Bit D H₀ i x

def Match (F : ℕ → Finset ((Φ → ℚ) → ℚ)) (P Q : Market Φ ℚ) (t : ℕ) :=
  ∀ i < t, ∀ x ∈ F i, x (P i) = x (Q i)

/-- On histories satisfying V the daily order factors through the current
row and the earlier records. A plan beginning on date n does not need
information from before n. -/
def Reads (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (n : ℕ)
    (V : Market Φ ℚ → Prop) (z : Strategy Φ) :=
  ∃ F, Valid D H₀ F ∧ ∀ P Q, Panel.Fits D P → Panel.Fits D Q → V P → V Q →
    ∀ t, P t = Q t → (∀ i ≥ n, i < t → ∀ x ∈ F i, x (P i) = x (Q i)) → z P t = z Q t

def Stored (D : ℕ → Set (Φ → ℚ)) (H₀ : Library Φ) (z : Strategy Φ) :=
  ∃ F, Valid D H₀ F ∧ ∀ P Q, Panel.Fits D P → Panel.Fits D Q →
    ∀ t, P t = Q t → Match F P Q t → z P t = z Q t

theorem Code.compile (ok : Code z) : ∃ q : ExprStrategy Φ ℚ, q.toTrader = z := by
  choose d rank eq using ok
  exact ⟨⟨d, rank⟩, funext fun P => funext fun t => eq t P⟩

theorem Code.zero : Code (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  fun _ => ⟨.zero, Nat.zero_le _, DayStrategy.toPortfolio_zero⟩

theorem Reads.zero : Reads D H₀ n V (fun _ _ => (0 : Portfolio Φ ℚ)) :=
  ⟨fun _ => ∅, by simp [Valid], fun _ _ _ _ _ _ _ _ _ => rfl⟩

theorem Code.add (l : Code z) (r : Code u) : Code (fun P t => z P t + u P t) := by
  intro t
  obtain ⟨d, rd, eq⟩ := l t
  obtain ⟨e, re, same⟩ := r t
  exact ⟨d.add e, by rw [DayStrategy.rank_add]; exact max_le rd re, fun P => by
    rw [DayStrategy.toPortfolio_add, eq, same]⟩

theorem Code.scale (l : Code z) (c : ℚ) : Code (fun P t => c • z P t) := by
  intro t
  obtain ⟨d, rd, eq⟩ := l t
  exact ⟨_, DayStrategy.rank_scale_le (.const c) d (Nat.zero_le _) rd,
    fun P => by rw [DayStrategy.toPortfolio_scale, eq]; rfl⟩

theorem Reads.scale (ok : Reads D H₀ n V z) (c : ℚ) : Reads D H₀ n V (fun P t => c • z P t) := by
  obtain ⟨F, valid, eq⟩ := ok
  exact ⟨F, valid, fun P Q hp hq vp vq t same h =>
    congrArg (c • ·) (eq P Q hp hq vp vq t same h)⟩

theorem Code.weight (ok : Code z) (idle : Delayed n z) (expr : Scalar Φ x) :
    Code (fun P t => x (P n) • z P t) := by
  intro t
  rcases lt_or_ge t n with early | late
  · simp only [idle _ _ early, smul_zero]
    exact Code.zero t
  obtain ⟨d, rank, eq⟩ := ok t
  obtain ⟨g, le, good⟩ := expr.compile n
  exact ⟨_, DayStrategy.rank_scale_le g d (le.trans late) rank, fun P => by
    rw [DayStrategy.toPortfolio_scale, eq, good]⟩

theorem Code.launch (ok : ∀ i, Code (f i)) : Code (Game.launch f) := by
  have each (S : Finset ℕ) : Code (fun P t => ∑ i ∈ S, f i P t) := by
    induction S using Finset.induction_on with
    | empty => simpa only [sum_empty] using Code.zero (Φ := Φ)
    | @insert i S miss ih =>
      simp only [sum_insert miss]
      exact (ok i).add ih
  exact fun t => each (range (t+1)) t

theorem Reads.launch (ok : ∀ i, Reads D H₀ i (fun _ => True) (f i)) :
    Stored D H₀ (Game.launch f) := by
  classical
  choose F valid eq using ok
  let G j := (range (j+1)).biUnion (fun i => F i j)
  refine ⟨G, ?_, fun P Q hp hq t same h => ?_⟩
  · intro j x hx
    obtain ⟨i, _, good⟩ := mem_biUnion.mp hx
    exact valid i j x good
  exact sum_congr rfl fun i _ => eq i P Q hp hq trivial trivial t same fun j le lt x hx =>
    h j lt x (mem_biUnion.mpr ⟨i, mem_range.mpr (Nat.lt_succ_of_le le), hx⟩)

end Branch

end Announcement

end Rati.LogicalInduction.Compact
