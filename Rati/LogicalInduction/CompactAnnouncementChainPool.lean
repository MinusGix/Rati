/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementChainFunding

/-!
# A single trader with predetermined witnesses

Accounts start on progressively later dates. Each one buys
a finite sequence of positions. The date and winning world
for each profit target are independent of the price trajectory.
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

namespace Chain

open Game (capital)
open Game.Replay (Request)
open Universal (blockRisk blockRisk_pos)
open Mixtures (gain)

variable {E : ℕ → Set (Φ → ℚ)} {A B : Set (Φ → ℚ)}
  {x y : (Φ → ℚ) → ℚ} {L M : Request Φ} {z : Strategy Φ} {f : Family Φ}

def Witnesses (W : WorldStream World) (eval : World → Φ → ℚ)
    (D : ℕ → Set (Φ → ℚ)) (z : Strategy Φ) :=
  ∀ K : ℚ, ∃ t, ∃ w ∈ W.atDay t, ∀ P, Panel.Fits D P → K < worldProfit P eval (z P) w t

theorem Witnesses.forces (hit : Witnesses W eval D z) : Forces W eval D z := by
  intro K
  obtain ⟨t, w, hw, high⟩ := hit K
  exact ⟨t+1, fun P fit => ⟨t, Nat.lt_succ_self _, w, hw, high P fit⟩⟩

def Bank (W : WorldStream World) (eval : World → Φ → ℚ) (D : ℕ → Set (Φ → ℚ))
    (i : ℕ) (z : Strategy Φ) :=
  (∀ P t, ∀ w ∈ W.atDay t, 0 ≤ blockRisk i + worldProfit P eval (z P) w t) ∧
  ∃ t ≥ i, ∃ w ∈ W.atDay t, ∀ P, Panel.Fits D P →
    (i : ℚ) + 1 < blockRisk i + worldProfit P eval (z P) w t

theorem account (le : i ≤ n)
    (runs : ∀ c : ℚ, 0 < c → Run W eval D E n (c, 0) c) :
    ∃ z, Scheduled D E z ∧ Delayed i z ∧ Bank W eval D i z := by
  let d : ℚ := (i : ℚ) + 1
  have pos : 0 < d := by unfold d; positivity
  let c := blockRisk i / d / 2
  have cp : 0 < c := half_pos (div_pos (blockRisk_pos i) pos)
  have price : d * (c+c) = blockRisk i := by
    unfold c
    rw [add_halves, mul_div_cancel₀ _ pos.ne']
  obtain ⟨z, ok, idle, low, t, late, w, hw, hit⟩ := runs c cp
  let y : Strategy Φ := fun P j => d • z P j
  have eq (P j v) : blockRisk i + worldProfit P eval (y P) v j =
      d * (c + capital eval (c, 0) z P j v) := by
    unfold y capital
    rw [worldProfit_smul, value_cash, ← add_assoc, mul_add, price]
  refine ⟨y, ok.scale d, fun P j hj => ?_, fun P j v hv => ?_,
    t, le.trans late, w, hw, fun P fit => ?_⟩
  · simp only [y, idle P j (hj.trans_le le), smul_zero]
  · rw [eq]
    apply mul_nonneg pos.le
    rcases lt_or_ge j n with early | after
    · rw [capital, Universal.quiet (idle P) early, value_cash, add_zero]
      exact add_nonneg cp.le cp.le
    exact neg_le_iff_add_nonneg'.mp (low P j after v hv)
  rw [eq]
  exact lt_mul_of_one_lt_right pos ((hit P fit).trans (lt_add_of_pos_left _ cp))

theorem pool (idle : ∀ i, Delayed i (f i)) (good : ∀ i, Bank W eval D i (f i)) :
    Funded W eval (Game.launch f) ∧ Witnesses W eval D (Game.launch f) := by
  constructor
  · exact fun P t w hw => neg_le_iff_add_nonneg'.mpr
      ((sum_nonneg fun i _ => (good i).1 P t w hw).trans (Game.launch_total idle eval P t w))
  intro K
  obtain ⟨i, big⟩ := exists_nat_gt K
  obtain ⟨t, late, w, hw, high⟩ := (good i).2
  refine ⟨t, w, hw, fun P fit => ?_⟩
  have paid := (high P fit).trans_le ((single_le_sum
    (fun j _ => (good j).1 P t w hw) (mem_range.mpr (Nat.lt_succ_of_le late))).trans
      (Game.launch_total idle eval P t w))
  linarith only [paid, big]

def Attack (W : WorldStream World) (eval : World → Φ → ℚ) (D E : ℕ → Set (Φ → ℚ)) :=
  ∃ q : ExprStrategy Φ ℚ, Scheduled D E q.toTrader ∧ Risk.Backed W eval q ∧
    Witnesses W eval D q.toTrader

theorem attack (all : ∀ t ≥ n, ∀ c : ℚ, 0 < c → Run W eval D E t (c, 0) c) :
    Attack W eval D E := by
  have each i := account (le_max_right n i) (all (max n i) (le_max_left ..))
  choose f ready idle good using each
  obtain ⟨q, eq⟩ := (Scheduled.launch ready).compile
  obtain ⟨low, high⟩ := pool idle good
  refine ⟨q, ?_, ?_, ?_⟩
  · rw [eq]; exact Scheduled.launch ready
  · unfold Risk.Backed
    rw [eq]; exact low
  rw [eq]; exact high

theorem Attack.reject (h : Attack W eval D E) : ¬ Panel.Individual W eval D := by
  obtain ⟨q, _, low, high⟩ := h
  exact fun ok => ok.reject low high.forces

end Chain

end Announcement

end Rati.LogicalInduction.Compact
