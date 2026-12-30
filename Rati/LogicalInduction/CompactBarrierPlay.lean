/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactBarrierBound

/-!
# Selecting prices against arbitrary causal traders

Each new price uses only past orders of finitely many traders.
Today's order can be an arbitrary function of the price history
through today. In particular no continuity in the prices is assumed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Barrier

open BooleanFrontier
open Universal (Centered)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}

variable {b : ℕ → (Φ → ℚ) → ℚ} {r : Rule Φ}

theorem pool_congr (same : ∀ t ≤ n, P t = Q t)
    (orders : ∀ i ≤ n, ∀ t ≤ n, f i.unpair.1 P t = g i.unpair.1 Q t) :
    pool W eval f P n = pool W eval g Q n := by
  apply sum_congr rfl
  intro i hi
  have le := Nat.le_of_lt_succ (mem_range.mp hi)
  have eq (t) (ht : t ≤ n) : book f P i t = book g Q i t := by
    unfold book balance Universal.holdings
    have lt (j) (hj : j ∈ range (t+1)) := (Nat.le_of_lt_succ (mem_range.mp hj)).trans ht
    congr 1
    · congr 1
      exact sum_congr rfl fun j hj => by rw [orders i le j (lt j hj), same j (lt j hj)]
    · exact sum_congr rfl fun j hj => orders i le j (lt j hj)
  have active : Active W eval f P i n ↔ Active W eval g Q i n := by
    unfold Active
    exact forall_congr' fun t => forall_congr' fun ht => by rw [eq t ht]
  have scale : share f P i = share g Q i := by rw [share, share, eq i le, same i le]
  by_cases on : Active W eval f P i n
  · simp only [account, ite_eq_left on, ite_eq_left (active.mp on), scale, eq n le_rfl]
  simp only [account, ite_eq_right on, ite_eq_right (mt active.mpr on)]

def Visible (e : (C → V) → Family Φ) :=
  ∀ k (P : Market Φ ℚ) n, Reads fun u => e u k P n

variable {e : (C → V) → Family Φ}

theorem Visible.pool_reads (seen : Visible e) (W : WorldStream World)
    (eval : World → Φ → ℚ) (P : Market Φ ℚ) (n : ℕ) :
    Reads (fun u => pool W eval (e u) P n) := by
  intro x
  obtain ⟨F, good⟩ := Reads.finite (u := fun t : ℕ × ℕ => fun y =>
    e y t.1.unpair.1 P t.2) (fun _ => seen _ _ _)
    ((range (n+1)) ×ˢ (range (n+1))) x
  refine ⟨F, fun y agree => pool_congr (fun _ _ => rfl) fun i hi t ht => ?_⟩
  exact good y agree (i, t) (mem_product.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le hi), mem_range.mpr (Nat.lt_succ_of_le ht)⟩)

noncomputable section

variable (W eval r p f)

def history : ℕ → Market Φ ℚ
  | 0 => fun _ => p
  | n + 1 =>
    let H := history n
    Function.update H (n+1) (r n (H n) (pool W eval f H n))

def path (n : ℕ) := history W eval f p r n n

theorem past (n t) (ht : t ≤ n) :
    history W eval f p r n t = path W eval f p r t := by
  induction n, ht using Nat.le_induction with
  | base => rfl
  | succ i le ih =>
    rw [history, Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_of_le le))]
    exact ih

theorem next_row (causal : ∀ k, IsCausal (f k)) (n) :
    path W eval f p r (n+1) = r n (path W eval f p r n) (pool W eval f (path W eval f p r) n) := by
  rw [path, history, Function.update_self]
  congr 1
  apply pool_congr (past W eval f p r n)
  exact fun i _ t ht => causal i.unpair.1 _ _ t
    (fun j hj => past W eval f p r n j (hj.trans ht))

theorem reads (seen : Visible e) (n) :
    Reads (fun u => history W eval (e u) p r n) := by
  induction n with
  | zero => exact Reads.const _
  | succ n ih =>
    simp only [history]
    exact ih.bind (u := fun H u => Function.update H (n+1)
      (r n (H n) (pool W eval (e u) H n))) fun H =>
        (seen.pool_reads W eval H n).map fun a => Function.update H (n+1) (r n (H n) a)

end

theorem Certificate.protect (c : Certificate W eval D b) (h : Interior W eval D K)
    (causal : ∀ k, IsCausal (f k)) :
    ∃ P, Panel.Fits D P ∧ Protects W eval f P := by
  obtain ⟨p, initial, room⟩ := c.start
  obtain ⟨r, good⟩ := c.rule
  exact ⟨path W eval f p r, safe c h good initial room (next_row W eval f p r causal)⟩

theorem Certificate.choose (c : Certificate W eval D b) (h : Interior W eval D K)
    (causal : ∀ u k, IsCausal (e u k)) (seen : Visible e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u, Panel.Fits D (P u)) ∧ ∀ u, Protects W eval (e u) (P u) := by
  obtain ⟨p, initial, room⟩ := c.start
  obtain ⟨r, good⟩ := c.rule
  have works (u) := safe c h good initial room (next_row W eval (e u) p r (causal u))
  exact ⟨fun u => path W eval (e u) p r, fun n =>
    (reads W eval p r seen n).map (fun H => H n), fun u => (works u).1, fun u => (works u).2⟩

theorem Certificate.select (c : Certificate W eval D b) (h : Interior W eval D K) :
    Panel.Selects C V W eval D := by
  intro e visible
  exact c.choose h (e := fun u k => (e u k).toTrader) (fun u k => (e u k).isCausal)
    fun k P n => (visible k n P).map fun book => book.toPortfolio P

end Barrier

end Rati.LogicalInduction.Compact
