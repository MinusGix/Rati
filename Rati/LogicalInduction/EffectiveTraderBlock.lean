/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTrader
import Rati.LogicalInduction.UniversalDepth

/-!
# What needs to be recognizable to find a profitable trade?

A finite certificate names a final date and an order list. The orders
outside the tested window are ignored. The risk test allows a strict
positive margin, so the verifier need never detect equality of an
infimum and a proposed floor. The winning payoff must also beat its
target strictly. Both margins are available whenever the tail cap fails.
-/

namespace Rati.LogicalInduction.Universal.Effective

open Finset
open scoped Groups.Program

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P : Market Φ ℚ} {T : Trader Φ ℚ} {allowed : ℕ → Set (Portfolio Φ ℚ)}

/-- Terminal date and orders indexed from day zero. Missing entries are empty. -/
abbrev Window (Φ : Type*) := ℕ × List (Order Φ)

def order (s : ℕ) (u : Window Φ) (n : ℕ) : Order Φ :=
  if s ≤ n ∧ n ≤ u.1 then u.2.getD n [] else []

noncomputable def run (s : ℕ) (u : Window Φ) : Trader Φ ℚ :=
  fun n => shares (order s u n)

/-- A risk test with a uniform margin over the worlds on that date. -/
def Margin (W : WorldStream World) (eval : World → Φ → ℚ)
    (P : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ) (b : ℚ) : Prop :=
  ∃ d > b, ∀ w ∈ W.atDay n, d ≤ worldProfit P eval T w n

/-- The first input sets the risk allocation and the target profit.
The second sets the earliest date for the next order. -/
def Wins (W : WorldStream World) (eval : World → Φ → ℚ)
    (allowed : ℕ → Set (Portfolio Φ ℚ)) (P : Market Φ ℚ) (i s : ℕ) (u : Window Φ) : Prop :=
  s ≤ u.1 ∧ (∀ n ≤ u.1, run s u n ∈ allowed n ∧
    Margin W eval P (run s u) n (-blockRisk i)) ∧
  ∃ w ∈ W.atDay u.1, (i : ℚ) + 1 < worldProfit P eval (run s u) w u.1

/-- Enumerating passing experiments is enough. No stopping guarantee
for a failed experiment is part of this assumption. -/
def Searchable [Primcodable Φ] (W : WorldStream World) (eval : World → Φ → ℚ)
    (allowed : ℕ → Set (Portfolio Φ ℚ)) (P : Market Φ ℚ) : Prop :=
  REPred fun x : (ℕ × ℕ) × Window Φ => Wins W eval allowed P x.1.1 x.1.2 x.2

variable {i s n : ℕ} {u : Window Φ}

theorem outside (h : n < s ∨ u.1 < n) : run s u n = 0 := by
  simp only [run, order, ite_eq_right (by omega : ¬ (s ≤ n ∧ n ≤ u.1)), shares_nil]

theorem Wins.valid (h : Wins W eval allowed P i s u) (zero : ∀ n, 0 ∈ allowed n)
    (n : ℕ) : run s u n ∈ allowed n := by
  rcases le_or_gt n u.1 with le | gt
  · exact (h.2.1 n le).1
  rw [outside (.inr gt)]
  exact zero n

theorem Wins.risk (h : Wins W eval allowed P i s u) (n : ℕ) (w) (hw : w ∈ W.atDay n) :
    -blockRisk i ≤ worldProfit P eval (run s u) w n := by
  obtain ⟨d, gt, low⟩ := (h.2.1 _ (min_le_right n u.1)).2
  have hold : (fun t => if t ≤ u.1 then run s u t else 0) = run s u :=
    funext fun t => by split <;> [rfl; exact (outside (.inr (by omega))).symm]
  have eq := stopped (run s u) u.1 n P eval w
  rw [hold] at eq
  exact (gt.le.trans (low _ (W.anti (min_le_left ..) hw))).trans_eq eq.symm

theorem record {m : ℕ} (off : ∀ n, n < s ∨ m < n → T n = 0) :
    ∃ u : Window Φ, u.1 = m ∧ run s u = T := by
  choose o same using fun i => shares_surjective (T i)
  let xs := List.ofFn fun i : Fin (m + 1) => o i.val
  refine ⟨(m, xs), rfl, funext fun n => ?_⟩
  change shares (if s ≤ n ∧ n ≤ m then xs.getD n [] else []) = T n
  split
  · next le =>
    have lt : n < xs.length := by simpa only [xs, List.length_ofFn] using Nat.lt_succ_of_le le.2
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem lt]
    simpa only [xs, Option.getD_some, List.getElem_ofFn] using same n
  exact (off n (by omega)).symm

theorem exists_window (zero : ∀ n, 0 ∈ allowed n)
    (scale : ∀ n, ∀ q ∈ allowed n, ∀ c : ℚ, 0 ≤ c → c ≤ 1 → c • q ∈ allowed n)
    (failure : ¬ TailBound W eval allowed P) (i s : ℕ) :
    ∃ u, Wins W eval allowed P i s u := by
  obtain ⟨m, T, le, valid, window, floor, w, mem, gain⟩ :=
    exists_block zero scale failure (i + 1) s
  obtain ⟨u, eq, same⟩ := record window
  refine ⟨u, ?_⟩
  unfold Wins
  rw [eq, same]
  have less : blockRisk (R := ℚ) (i + 1) < blockRisk i := by
    have pos := blockRisk_pos (R := ℚ) i
    unfold blockRisk at *
    rw [pow_succ _ (i + 1)]
    linarith
  refine ⟨le, fun n _ => ⟨valid n, _, neg_lt_neg less, floor n⟩, w, mem, ?_⟩
  rw [Nat.cast_succ] at gain
  exact (lt_add_one _).trans gain

theorem order_prim [Primcodable Φ] :
    Primrec (fun x : ℕ × Window Φ × ℕ => order x.1 x.2.1 x.2.2) := by
  open Primrec in
    exact Primrec.ite (PrimrecPred.and (nat_le.comp fst (snd.comp snd))
      (nat_le.comp (snd.comp snd) (fst.comp (fst.comp snd))))
      ((list_getD []).comp (snd.comp (fst.comp snd)) (snd.comp snd)) (const [])

end Rati.LogicalInduction.Universal.Effective
