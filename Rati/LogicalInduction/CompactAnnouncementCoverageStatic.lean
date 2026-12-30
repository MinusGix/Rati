/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementMixtureSolvency
import Rati.LogicalInduction.CompactPanelEvidence

/-!
# One-day tests against traders without memory

If no positive stake works on every late date separately, one
trader can preselect the dates and combine their attacks. It reads
only the current row. The deadline for each gain is fixed before
any prices are observed.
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

namespace Coverage

open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)

variable {A B : Set (Φ → ℚ)} {z : Strategy Φ} {f : Family Φ}
  {L : Request Φ} {q : Portfolio Φ ℚ} {r : Φ → ℚ}

def Today (z : Strategy Φ) :=
  ∀ n, ∃ L, Bid Φ L ∧ ∀ P, z P n = L (P n)

theorem Today.compile (ok : Today z) :
    ∃ q : ExprStrategy Φ ℚ, q.toTrader = z := by
  have each n : ∃ s : DayStrategy Φ ℚ, s.rank ≤ n ∧ ∀ P, s.toPortfolio P = z P n := by
    obtain ⟨L, bid, rule⟩ := ok n
    obtain ⟨s, rank, eq⟩ := bid.compile n
    exact ⟨s, rank, fun P => (eq P).trans (rule P).symm⟩
  choose s rank rule using each
  exact ⟨⟨s, rank⟩, funext fun P => funext (fun n => rule n P)⟩

theorem Today.pool (ok : ∀ i, Today (f i)) : Today (Game.launch f) := by
  intro n
  choose L bid eq using fun i => ok i n
  exact ⟨_, Bid.sum (u := L) (range (n+1)) (fun i _ => bid i),
    fun P => sum_congr rfl (fun i _ => eq i P)⟩

def OneDay (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ)) :=
  ∃ m c, 0 < c ∧ ∀ n ≥ m, ¬ Within W eval D 1 n (c, 0)

theorem single (le : i ≤ n)
    (win : Within W eval D 1 n (blockRisk i / ((i : ℚ) + 1), 0)) :
    ∃ z, Today z ∧ Delayed i z ∧
      (∀ P t, ∀ w ∈ W.atDay t, 0 ≤ blockRisk i + worldProfit P eval (z P) w t) ∧
      ∀ P, Panel.Fits D P → ∃ w ∈ W.atDay n,
        (i : ℚ) + 1 < blockRisk i + worldProfit P eval (z P) w n := by
  rw [Within] at win
  obtain ⟨L, bid, low, high⟩ := win
  let d := (i : ℚ) + 1
  let c : ℚ := blockRisk i / d
  have pos : 0 < d := by unfold d; positivity
  let y : Strategy Φ := fun P t => if t = n then d • L (P t) else 0
  have quiet P t (lt : t < n) : y P t = 0 := ite_eq_right lt.ne
  have mark P t w (late : n ≤ t) : blockRisk i + worldProfit P eval (y P) w t =
      d * value (next (c, 0) (P n) (L (P n))) (eval w) := by
    unfold worldProfit
    rw [sum_eq_single_of_mem n (mem_range.mpr (Nat.lt_succ_of_le late))]
    · simp only [dayProfit, y, ite_true, Universal.profit_value, Universal.value_smul,
        mark_next, value_cash, c, mul_add, mul_div_cancel₀ _ pos.ne', mul_sub]
    intro t _ ne
    simp [dayProfit, y, ne]
  refine ⟨y, ?_, fun P j lt => quiet _ _ (lt.trans_le le), fun P t w hw => ?_,
    fun P fit => ?_⟩
  · intro t
    by_cases eq : t = n
    · exact ⟨_, bid.scale (.const d), fun _ => ite_eq_left eq⟩
    exact ⟨_, .fixed 0, fun _ => ite_eq_right eq⟩
  · rcases lt_or_ge t n with early | late
    · rw [Universal.quiet (quiet P) early, add_zero]
      exact (blockRisk_pos i).le
    rw [mark P t w late]
    exact mul_nonneg pos.le (low _ w (W.anti late hw))
  rcases high _ (fit n) with ⟨w, hw, big⟩ | impossible
  · refine ⟨w, hw, ?_⟩
    rw [mark P n w le_rfl]
    exact lt_mul_of_one_lt_right pos big
  exact (show False from impossible).elim

theorem attack (bad : ¬ OneDay W eval D) :
    ∃ q : ExprStrategy Φ ℚ, Today q.toTrader ∧ Risk.Backed W eval q ∧ Panel.Forces W eval D q := by
  have each (i : ℕ) : ∃ n ≥ i, Within W eval D 1 n (blockRisk i / ((i : ℚ) + 1), 0) := by
    by_contra! none
    exact bad ⟨i, _, div_pos (blockRisk_pos i) (by positivity), none⟩
  choose n le win using each
  choose f run idle safe gain using fun i => single (le i) (win i)
  obtain ⟨q, eq⟩ := (Today.pool run).compile
  refine ⟨q, eq.symm ▸ Today.pool run, fun P t w hw => ?_, fun B => ?_⟩
  · rw [eq]
    exact neg_le_iff_add_nonneg'.mpr
      ((sum_nonneg fun i _ => safe i P t w hw).trans (Game.launch_total idle eval P t w))
  obtain ⟨i, big⟩ := exists_nat_gt B
  refine ⟨n i + 1, fun P fit => ?_⟩
  obtain ⟨w, hw, high⟩ := gain i P fit
  have h := high.trans_le ((single_le_sum
    (fun j _ => safe j P (n i) w hw) (mem_range.mpr (Nat.lt_succ_of_le (le i)))).trans
      (Game.launch_total idle eval P (n i) w))
  refine ⟨n i, Nat.lt_succ_self _, w, hw, ?_⟩
  rw [eq]
  linarith only [big, h]

theorem necessary (ok : Panel.Individual W eval D) : OneDay W eval D := by
  by_contra bad
  obtain ⟨z, _, low, high⟩ := attack bad
  exact ok.reject low high

end Coverage

end Announcement

end Rati.LogicalInduction.Compact
