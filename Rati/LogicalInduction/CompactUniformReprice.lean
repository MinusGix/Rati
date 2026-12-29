/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformScreen

/-!
# Ignoring finitely many rows and repricing known claims

Recovery of the public past uses the same precision choice as the
graded-payoff construction. Although the auxiliary quote is hidden
at each replaced cell, every policy sees the actual public quote in
its order expressions, even on the current date.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Uniform

open Adaptive
open Rati.LogicalInduction.Existence

variable {C V Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {e : (C → V) → ℕ → Policy Φ} {r : (C → V) → Rule Φ}
variable {D : ℕ → Φ → Set ℚ} {A : Set ℚ} {x y ε : ℚ}
open AdaptiveGraded GradedClaims
open Universal Universal.Effective

variable {P Q : Market Φ ℚ} {i k n m : ℕ}

namespace Screen

variable (s : Screen Φ)

def adjust (p : ℕ → Policy Φ) (i : ℕ) : Policy Φ where
  day n h :=
    let H := decode p n (fun j => s.board j.val (h j))
    s.orders H n (slot p H n) ((freeze p H i).day n)
  causal _ _ := (s.orders_rank ..).trans ((freeze p _ i).causal _)

theorem adjust_read (h : Described e) : Described fun u => s.adjust (e u) := by
  intro i n P
  have atPast (H : Market Φ ℚ) :
      Reads fun u => s.orders H n (slot (e u) H n) ((freeze (e u) H i).day n) :=
    ((slot_read h H n).pair (h i n H)).map fun z => s.orders H n z.1 z.2
  exact (decode_read h n (H := fun _ j => s.board j.val (P j.val))
    (fun _ => Reads.const _)).bind
      (u := fun H u => s.orders H n (slot (e u) H n) ((freeze (e u) H i).day n)) atPast

def output (p : ℕ → Policy Φ) (P : Market Φ ℚ) := readout p (s.view P)

theorem output_read (h : Described e) {X : (C → V) → Market Φ ℚ}
    (rows : ∀ d, Reads fun u => X u d) (n : ℕ) :
    Reads fun u => s.output (e u) (X u) n :=
  (decode_read h (n+1) (H := fun u j => s.board j.val (X u j.val))
    fun j => (rows j.val).map (s.board j.val)).map fun q => q n

variable {s}

/-- No estimate on a finite prefix is needed. -/
def Accurate (s : Screen Φ) (W : WorldStream World) (eval : World → Φ → ℚ) (m : ℕ) :=
  ∀ n ≥ m, ∀ j, s.replace n j → ∀ k, ∀ w ∈ W.atDay n,
    |eval w j - s.price n j k| ≤ 1 / ((k : ℚ) + 1)

theorem Accurate.daily (ok : s.Accurate W eval m) (p : ℕ → Policy Φ)
    (prices : ∀ d j, 0 ≤ s.output p P d j ∧ s.output p P d j ≤ 1)
    (late : m ≤ n) (registered : i ≤ n) (w : World) (live : w ∈ W.atDay n) :
    |dayProfit (s.output p P) eval ((p i).toTrader (s.output p P)) w n -
      dayProfit P eval ((s.adjust p i).toTrader P) w n| ≤ (1/2 : ℚ)^n := by
  let H := past p (s.view P) n
  let k := slot p H n
  have seen : ∀ d < n, H d = s.output p P d := past_eq p _ n
  have today (j) : s.output p P n j = s.board n (P n) (k, j) :=
    readout_eq p (s.view P) n j
  have near (j) (replace : s.replace n j) := ok n late j replace k w live
  have cap := error seen today prices (by positivity) near ((freeze p H i).day n)
    ((freeze p H i).causal n)
  have diff : ((freeze p H i).day n).l1Bound * (1 / ((k : ℚ) + 1)) ≤ (1 / 2 : ℚ) ^ (n+1) := by
    rw [← Nat.cast_succ]
    exact resolution (freeze p H) registered
  have small := pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num) (Nat.le_succ n)
  have same := freeze_agree p seen i n le_rfl
  have eq : (p i).toTrader (s.output p P) n = ((freeze p H i).day n).toPortfolio (s.output p P) :=
    by rw [same]; rfl
  rw [dayProfit, eq]
  exact cap.trans (diff.trans small)

theorem Accurate.supply {E : ℕ → Φ → Set ℚ}
    (ok : s.Accurate W eval m)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (fixed : ∀ n j, s.replace n j → ∀ k, s.price n j k ∈ D n j ∧
      0 ≤ s.price n j k ∧ s.price n j k ≤ 1)
    (keep : ∀ n j, ¬ s.replace n j → E n j ⊆ D n j)
    (supply : Supplies C V W eval E) : Supplies C V W eval D := by
  intro e h
  obtain ⟨P, read, prices, member, safe⟩ := supply _ (s.adjust_read h)
  let Q (u) := s.output (e u) (P u)
  have good (u n j) : Q u n j ∈ D n j ∧ 0 ≤ Q u n j ∧ Q u n j ≤ 1 := by
    rw [show Q u = readout (e u) (s.view (P u)) from rfl, readout_eq, view, board]
    split
    · next off => exact fixed n j off _
    next on => exact ⟨keep n j on (member u n j), prices u n j⟩
  have legal (u n j) := (good u n j).2
  refine ⟨Q, s.output_read h read, legal, fun u n j => (good u n j).1,
    fun u => protects_iff.mpr fun i exploit => ?_⟩
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have grace (n) (late : max m i ≤ n) (w) (live : w ∈ W.atDay n) :=
    ok.daily (P := P u) (e u) (legal u) (max_le_iff.mp late).1 (max_le_iff.mp late).2 w live
  obtain ⟨L, _, close⟩ := Reader.close_of_tail bounded Moving.mesh_cost ⟨max m i, grace⟩
  exact protects_iff.mp (safe u) i (Reader.exploits_of_gap (M := L) exploit
    fun n w hw => (le_abs_self _).trans (close n w hw))

end Screen

end Uniform

end Rati.LogicalInduction.Compact
