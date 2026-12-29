/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameOrders

/-!
# Combining a finite set of winning replies

An individual reply needs to work only when it is cheap. Insert
the replies one by one, using a continuous gate. Off the permitted
set, a convex combination of funded continuations preserves the
floor. On permitted rows the gate chooses one reply exactly.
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

variable {b : Gamble Φ ℚ} {x : ExpressibleFeature Φ ℚ}
  {z u : ExprStrategy Φ ℚ} {N : ℕ}

/-- Work conditional on a test at the initial row. -/
def Reply (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) (useRow : (Φ → ℚ) → Prop) :=
  ∃ z N, Idle n z ∧
    (∀ P : Market Φ ℚ, useRow (P n) → ∀ t ≥ n, ∀ w ∈ W.atDay t, 0 ≤ gain eval a z P t w) ∧
    (∀ P : Market Φ ℚ, Panel.Fits D P → useRow (P n) → Hits W eval n N a z P)

def Ready (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (n : ℕ) (a : Gamble Φ ℚ) :=
  Solvent W eval n a → Reply W eval D n a (fun _ => True)

theorem continuation (solvent : Solvent W eval n b)
    (good : High W eval n b ∨ Ready W eval D (n + 1) b) :
    ∃ z N, Idle (n + 1) z ∧ (∀ P : Market Φ ℚ, ∀ t ≥ n,
      ∀ w ∈ W.atDay t, 0 ≤ gain eval b z P t w) ∧
      (∀ P : Market Φ ℚ, Panel.Fits D P → Hits W eval n N b z P) := by
  rcases good with ⟨w, hw, high⟩ | next
  · have stay (P : Market Φ ℚ) (t) (v) :
        gain eval b .zero P t v = value b (eval v) := by
      simp [gain, ExprStrategy.zero, ExprStrategy.toTrader, DayStrategy.toPortfolio_zero,
        worldProfit, dayProfit]
    refine ⟨.zero, n+1, fun _ _ => rfl, fun P t late v hv => ?_,
      fun P _ => ⟨n, le_rfl, Nat.lt_succ_self _, w, hw, ?_⟩⟩
    · rw [stay]
      exact solvent.later late v hv
    rwa [stay]
  obtain ⟨z, N, idle, low, high⟩ := next (solvent.later (Nat.le_succ n))
  refine ⟨z, N, idle, fun P t late w hw => ?_, fun P fit => ?_⟩
  · rcases late.eq_or_lt with rfl | later
    · rw [idle.same P (Nat.lt_succ_self _) eval b]
      exact solvent w hw
    exact low P trivial t later w hw
  obtain ⟨t, late, lt, hit⟩ := high P fit trivial
  exact ⟨t, (Nat.le_succ _).trans late, lt, hit⟩

theorem offer (a : Gamble Φ ℚ) (solvent : Solvent W eval n b)
    (good : High W eval n b ∨ Ready W eval D (n + 1) b) :
    Reply W eval D n a (fun p => value b p < value a p) := by
  obtain ⟨z, N, idle, low, high⟩ := continuation solvent good
  obtain ⟨u, quiet, run⟩ := switch n eval a b z idle
  refine ⟨u, N, quiet, fun P cheap t late w hw => ?_, fun P fit cheap => ?_⟩
  · rw [run P t late]
    exact add_nonneg (low P t late w hw) (sub_nonneg.mpr cheap.le)
  obtain ⟨t, late, lt, w, hw, win⟩ := high P fit
  refine ⟨t, late, lt, w, hw, ?_⟩
  rw [run P t late]
  exact win.trans_le (le_add_of_nonneg_right (sub_nonneg.mpr cheap.le))

theorem replies (grid : Panel.Grid (D n)) (solvent : Solvent W eval n a)
    (F : Finset (Gamble Φ ℚ))
    (options : ∀ b ∈ F, Reply W eval D n a (fun p => value b p < value a p)) :
    ∃ z N, Idle n z ∧
      (∀ P : Market Φ ℚ, ∀ t ≥ n, ∀ w ∈ W.atDay t, 0 ≤ gain eval a z P t w) ∧
      (∀ P : Market Φ ℚ, Panel.Fits D P →
        (∃ b ∈ F, value b (P n) < value a (P n)) → Hits W eval n N a z P) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨.zero, 0, fun _ _ => rfl, fun P t late w hw => ?_, fun _ _ => by simp⟩
    simpa [gain, ExprStrategy.zero, ExprStrategy.toTrader, DayStrategy.toPortfolio_zero,
      worldProfit, dayProfit] using solvent.later late w hw
  | @insert b F _ ih =>
    obtain ⟨u, M, rest, floor, win⟩ := ih (fun c hc => options c (mem_insert_of_mem hc))
    obtain ⟨z, N, first, low, high⟩ := options _ (mem_insert_self ..)
    obtain ⟨x, legal, gate⟩ := gate grid n a b
    obtain ⟨y, idle, mix⟩ := blend eval a legal first rest
    refine ⟨y, max N M, idle, fun P t late w hw => ?_, fun P fit pick => ?_⟩
    · obtain ⟨nn, le, zero, _⟩ := gate P
      rw [mix]
      apply add_nonneg _ (mul_nonneg (sub_nonneg.mpr le) (floor P t late w hw))
      rcases lt_or_ge (value b (P n)) (value a (P n)) with cheap | notCheap
      · exact mul_nonneg nn (low P cheap t late w hw)
      rw [zero notCheap, zero_mul]
    rcases lt_or_ge (value b (P n)) (value a (P n)) with cheap | notCheap
    · obtain ⟨t, late, lt, w, hw, gain⟩ := high P fit cheap
      refine ⟨t, late, lt.trans_le (le_max_left ..), w, hw, ?_⟩
      simpa only [mix P t w, (gate P).2.2.2 (fit n) cheap,
        one_mul, sub_self, zero_mul, add_zero] using gain
    obtain ⟨c, hc, good⟩ := pick
    have inside : c ∈ F := (mem_insert.mp hc).resolve_left fun eq =>
      notCheap.not_gt (eq ▸ good)
    obtain ⟨t, late, lt, w, hw, gain⟩ := win P fit ⟨c, inside, good⟩
    refine ⟨t, late, lt.trans_le (le_max_right ..), w, hw, ?_⟩
    simpa only [mix P t w, (gate P).2.2.1 notCheap, zero_mul, sub_zero, one_mul, zero_add]
      using gain

end Game

end Rati.LogicalInduction.Compact
