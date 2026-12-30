/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExistenceOrder
import Rati.LogicalInduction.CompactProfileSingle

/-!
# Two tests for a single trader

The loss override and the regular pulse may depend on the external
parameter and the market independently. Both schedules are read only
up to the current day.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Existence

open Profile (Bits Path Strategy quote tape)
open OpenFrontier Universal.Effective

variable {I : Type*} {T : Family I} {D : Prices}
  {u v : Bits} {P Q : Path} {i n j k : ℕ} {L : Bits → List ℕ → Prop}
variable {S : Set Bits} {a : ℕ → ℕ}

open Profile.Downside (trade safe)
variable {s t : Bits} {F G : Bits → I → Path → Bits}

noncomputable def wager (F G : Bits → I → Path → Bits) : Family I :=
  fun u i P => trade (fun _ => F u i P) (fun _ => G u i P) P

private theorem size_same (P : Path) (fire : ∀ j ≤ n, s j = t j) :
    Pulse.quantity s P n = Pulse.quantity t P n := by
  have same := congrArg (fun h : ℕ →₀ ℚ => h n)
    (Pulse.congr (P := P) (Q := P) fire (fun _ _ => rfl))
  simpa only [Pulse.trade_eq, Diagonal.orders, Finsupp.single_eq_same] using same

open Profile in
private theorem cash_same (P : Path) (fire : ∀ j < n, s j = t j) (risk : ∀ j < n, u j = v j) :
    Downside.cash (fun _ => s) (fun _ => u) P n =
      Downside.cash (fun _ => t) (fun _ => v) P n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Downside.cash, Downside.cash, ih (fun j lt => fire j (Nat.lt_succ_of_lt lt))
      (fun j lt => risk j (Nat.lt_succ_of_lt lt))]
    simp only [Downside.order, risk n (Nat.lt_succ_self _),
      size_same P (n := n) (fun j le => fire j (Nat.lt_succ_of_le le))]

open Profile in
theorem wager_eq (fire : ∀ j ≤ n, s j = t j) (risk : ∀ j ≤ n, u j = v j)
    (eq : ∀ j ≤ n, P j j = Q j j) :
    trade (fun _ => s) (fun _ => u) P n = trade (fun _ => t) (fun _ => v) Q n := by
  have const (w : Bits) : Profile.Past (fun _ => w) := fun _ _ _ _ => rfl
  rw [Downside.agree (const s) (const u) eq]
  have cash := cash_same (n := n) Q (fun j lt => fire j lt.le) (fun j lt => risk j lt.le)
  simp only [trade, Diagonal.orders, Downside.size, cash, Downside.order, risk n le_rfl,
    size_same Q fire]

theorem Early.wager (a : Early F) (b : Early G) : Timely (wager F G) := by
  intro u i P Q n eq
  exact wager_eq (fun j le => a u i j P Q fun k lt => congrFun (eq k (lt.le.trans le)) k)
    (fun j le => b u i j P Q fun k lt => congrFun (eq k (lt.le.trans le)) k)
    (fun j le => congrFun (eq j le) j)

theorem Read.wager (a : Read F) (b : Read G) : Local (wager F G) := by
  intro i n x
  obtain ⟨A, seen⟩ := Reads.finite
    (u := fun j x => (F (parameter x) i (market x) j, G (parameter x) i (market x) j))
    (fun j => (a i j).pair (b i j)) (range (n+1)) x
  obtain ⟨B, prices⟩ := diag_read (n+1) x
  refine ⟨A ∪ B, fun y eq => ?_⟩
  have same (j) (le : j ≤ n) := seen y (fun _ ht => eq _ (mem_union_left _ ht)) j
    (mem_range.mpr (Nat.lt_succ_of_le le))
  exact wager_eq (fun j le => (Prod.mk.inj (same j le)).1)
    (fun j le => (Prod.mk.inj (same j le)).2)
    (fun j le => prices y (fun _ ht => eq _ (mem_union_right _ ht)) j (Nat.lt_succ_of_le le))

theorem wager_iff :
    Protects bits bitPayoff (wager F G u) P ↔
      ∀ i, Profile.Quiet (F u i P) ∨ ¬ Profile.Quiet (G u i P) := by
  rw [protects_iff]
  exact forall_congr' fun _ => safe ..

end Existence

end Rati.LogicalInduction.Compact
