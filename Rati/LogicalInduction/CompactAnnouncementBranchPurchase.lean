/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBranchSplit

/-!
# Compiling screened purchases in a tree

Pay for the next book and carry its plan. On permitted rows a guard
equals one, so future decisions need no record of how much the trade
cost. Off the menu the same guard scales the whole continuation.
Each tree has a finite deadline and a finite set of witness worlds.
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

theorem Code.prepend (ok : Code z) (off : Delayed (n + 1) z) (expr : Scalar Φ x)
    (bid : Bid Φ L) : Code (Chain.prepend n x L z) := by
  have one : Code (fun P t => if t = n then x (P n) • L (P n) else 0) := by
    intro t
    by_cases eq : t = n
    · subst t
      simp only [ite_true]
      exact (bid.scale expr).compile n
    simp only [ite_eq_right eq]
    exact Code.zero t
  exact one.add (ok.weight (fun P i lt => off P i (Nat.lt_succ_of_lt lt)) expr)

theorem Reads.prepend (ok : Reads D H₀ (n + 1) (With (n + 1) (D (n + 1))) z)
    (off : Delayed (n + 1) z) (on : ∀ p ∈ A, x p = 1) (L : Request Φ) :
    Reads D H₀ n (With n A) (Chain.prepend n x L z) := by
  obtain ⟨F, valid, see⟩ := ok
  refine ⟨F, valid, fun P Q hp hq pa qa t same matchPast => ?_⟩
  rcases lt_trichotomy t n with lt | rfl | gt
  · rw [Chain.quiet off _ _ lt, Chain.quiet off _ _ lt]
  · simp only [Chain.prepend, play, same, off _ _ (Nat.lt_succ_self _)]
  have eq := see P Q hp hq (hp _) (hq _) t same
    (fun i le => matchPast i ((Nat.le_succ _).trans le))
  simp only [Chain.prepend, play, ite_eq_right gt.ne', on _ pa, on _ qa, eq]

theorem Purchase.plan (cheap : Purchase (W.atDay n) eval A a b)
    (start : Solvent W eval n a) (pos : 0 < ε)
    (code : Code z) (seen : Reads D H₀ (n + 1) (With (n + 1) (D (n + 1))) z)
    (off : Delayed (n + 1) z) (low : Chain.Fund W eval n b (ε / 2) z)
    (hit : Target W eval D n A b z) : Plan W eval D H₀ n A a ε := by
  obtain ⟨_, ok, pay⟩ := cheap
  obtain ⟨_, _, expr, bid, _, full, bound, more⟩ := (ok.move pay).supply start pos low
  obtain ⟨N, U, reach⟩ := hit
  refine ⟨_, code.prepend off expr bid, seen.prepend off full _, Chain.quiet off, bound,
    N, U, fun P fit pa => ?_⟩
  obtain ⟨t, le, lt, w, mem, live, high⟩ := reach P fit pa
  exact ⟨_, le, lt, _, mem, live, high.trans_le (more P pa t le w live)⟩

theorem idle_fund (sol : Solvent W eval n a) (pos : 0 < ε) :
    Chain.Fund W eval n a ε (fun _ _ => 0) := by
  intro P t le v hv
  simpa only [capital, worldProfit, dayProfit, portfolioProfit_zero, sum_const_zero, add_zero]
    using (neg_nonpos.mpr pos.le).trans (sol v (W.anti le hv))

theorem Tree.plan (h : Tree W eval D H₀ n A a) (start : Solvent W eval n a) (pos : 0 < ε) :
    Plan W eval D H₀ n A a ε := by
  classical
  induction h generalizing ε with
  | empty miss =>
    exact ⟨_, Code.zero, Reads.zero, fun _ _ _ => rfl, idle_fund start pos,
      0, ∅, fun P _ pa => (miss ⟨_, pa⟩).elim⟩
  | @last i _ _ _ sol cheap hit =>
    obtain ⟨w, hw, high⟩ := hit
    apply cheap.plan start pos Code.zero Reads.zero (fun _ _ _ => rfl)
      (idle_fund sol (half_pos pos))
    exact ⟨i+1, {w}, fun _ _ _ => ⟨i, le_rfl, Nat.lt_succ_self _, w, mem_singleton_self _,
      hw, by simpa [capital, worldProfit, dayProfit] using high⟩⟩
  | buy sol cheap _ ih =>
    obtain ⟨_, run, seen, off, low, N, U, hit⟩ :=
      ih (sol.later (Nat.le_succ _)) (half_pos pos)
    apply cheap.plan start pos run seen off (Chain.extend (half_pos pos) sol off low)
    refine ⟨N, U, fun P fit _ => ?_⟩
    obtain ⟨t, late, good⟩ := hit P fit (fit _)
    exact ⟨t, (Nat.le_succ _).trans late, good⟩
  | fork bit _ _ l r => exact .fork bit (l start pos) (r start pos)

end Branch

end Announcement

end Rati.LogicalInduction.Compact
