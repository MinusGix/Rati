/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactUniformDense
import Rati.LogicalInduction.AdaptiveGraded

/-!
# Uniform selection for arbitrary graded payoffs

The adaptive transfer to claims at a chosen resolution preserves
finite dependence on the external description. A menu attached
to a public claim is given to every auxiliary copy of that claim,
so the public readout still lies on the required menu.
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

theorem slot_read (h : Described e) (P : Market Φ ℚ) (n : ℕ) :
    Reads fun u => slot (e u) P n := by
  intro u
  obtain ⟨F, replay⟩ := h.replay n P u
  refine ⟨F, fun v eq => ?_⟩
  have same : ∑ i ∈ range (n+1), ((freeze (e u) P i).day n).l1Bound =
      ∑ i ∈ range (n+1), ((freeze (e v) P i).day n).l1Bound := by
    exact sum_congr rfl fun i hi =>
      congrArg DayStrategy.l1Bound (replay v eq i (Nat.le_of_lt_succ (mem_range.mp hi)) n le_rfl)
  simp only [slot, ticks, same]

theorem decode_read (h : Described e) (n : ℕ)
    {H : (C → V) → Fin n → (ℕ × Φ) → ℚ} (rows : ∀ i, Reads fun u => H u i) :
    Reads fun u => decode (e u) n (H u) := by
  induction n with
  | zero => exact Reads.const _
  | succ n ih =>
    let P (u) := decode (e u) n (fun i => H u i.castSucc)
    have prev : Reads P := ih (H := fun u i => H u i.castSucc) (fun i => rows _)
    have j : Reads fun u => slot (e u) (P u) n :=
      prev.bind (u := fun p u => slot (e u) p n) fun _ => slot_read h _ _
    exact ((prev.pair j).pair (rows (Fin.last n))).map fun z =>
      (fun d => if d = n then fun φ => z.2 (z.1.2, φ) else z.1.1 d)

theorem tag_read (x : ExpressibleFeature Φ ℚ) :
    Reads fun f => tagAt f x := by
  induction x with
  | const => exact Reads.const _
  | price d φ => exact (Reads.get d).map fun n => ExpressibleFeature.price d (n, φ)
  | add _ _ a b => exact (a.pair b).map fun z => z.1.add z.2
  | mul _ _ a b => exact (a.pair b).map fun z => z.1.mul z.2
  | max _ _ a b => exact (a.pair b).map fun z => z.1.max z.2
  | safeInv _ a => exact a.map ExpressibleFeature.safeInv

theorem orders_read (n : ℕ) (s : DayStrategy Φ ℚ) :
    Reads fun f => ordersAt f n s := by
  obtain ⟨l⟩ := s
  induction l with
  | nil => exact Reads.const (DayStrategy.mk [] : DayStrategy (ℕ × Φ) ℚ)
  | cons a l ih =>
    exact (((Reads.get n).pair (tag_read a.2)).pair ih).map fun z =>
      DayStrategy.mk (((z.1.1, a.1), z.1.2) :: z.2.orders)

theorem route_read (h : Described e) : Described fun u => route (e u) := by
  intro i n Q
  by_cases le : i ≤ n
  · have visible (P : Market Φ ℚ) : Reads fun u =>
        ordersAt (slot (e u) P) n ((freeze (e u) P i).day n) :=
      (h i n P).bind (u := fun book u => ordersAt (slot (e u) P) n book)
        fun book => (orders_read n book).comp (u := fun u => slot (e u) P) (slot_read h P)
    simp only [Policy.freeze, route, ite_eq_left le]
    exact (decode_read h n (H := fun _ j => Q j.val) (fun _ => Reads.const _)).bind
      (u := fun P u => ordersAt (slot (e u) P) n ((freeze (e u) P i).day n)) visible
  simp only [Policy.freeze, route, ite_eq_right le]
  exact Reads.const _

theorem graded (dense : ∀ n j, Dense (D n j))
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (h : Described e) :
    ∃ P : (C → V) → Market Φ ℚ, (∀ n, Reads fun u => P u n) ∧
      (∀ u n j, 0 ≤ P u n j ∧ P u n j ≤ 1) ∧ (∀ u n j, P u n j ∈ D n j) ∧
      ∀ u, IsLogicalInductorStream W eval
        (Set.range fun k => (e u k).toTrader (P u)) (P u) := by
  let fp : FiniteProjectionStream W (payout eval) := codedProjection W
    (fun x : ℕ × Φ => Fin (x.1 + 1 + 1))
    (fun w x => bin (x.1 + 1) (eval w x.2)) (fun x i => (i.val : ℚ) / ↑(x.1 + 1))
  obtain ⟨Q, see, prices, fit, safe⟩ := dense_market (D := fun n x => D n x.2)
    (fun _ _ => dense _ _) fp (fun w _ => payout_unit eval w) (route_read h)
  refine ⟨fun u => readout (e u) (Q u), fun n => ?_,
    fun u => readout_unit _ _ (prices u), fun u n j => ?_,
    fun u => readout_li _ _ unit (prices u) (safe u)⟩
  · exact (decode_read h (n+1) (H := fun u i => Q u i.val) (fun _ => see _)).map fun p => p n
  change readout _ _ n j ∈ D n j
  rw [readout_eq]
  exact fit u n (_, j)

end Uniform

end Rati.LogicalInduction.Compact
