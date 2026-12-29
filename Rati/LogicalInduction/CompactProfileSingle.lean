/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfileDownside

/-!
# Exact expressive power of a single trader

The two independent schedules correspond to the two bounds in the
definition of exploitation. Both operations require just the diagonal
quotes available at the time of each trade.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

open OpenFrontier Universal.Effective
variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}
variable {f g : Bits → Bits} {P Q : Path}

namespace Downside

theorem order_eq (a : Past f) (b : Past g) (eq : ∀ i ≤ n, P i i = Q i i) (c : ℚ) :
    order f g P n c = order f g Q n c := by
  have same : Same n (tape P) (tape Q) := fun i lt => congrArg bit (eq i lt.le)
  have ordinary := congrArg (fun t : ℕ →₀ ℚ => t n) (a.agree eq)
  simp only [run, Pulse.trade_eq, Diagonal.orders, Finsupp.single_eq_same] at ordinary
  simp only [order, b same, eq n le_rfl, ordinary]

theorem cash_same (a : Past f) (b : Past g) (eq : ∀ i < n, P i i = Q i i) :
    cash f g P n = cash f g Q n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cash, cash, ih (fun i lt => eq i (Nat.lt_succ_of_lt lt)),
      order_eq a b (fun i le => eq i (Nat.lt_succ_of_le le))]
    simp only [Diagonal.discount, eq n (Nat.lt_succ_self n)]

theorem agree (a : Past f) (b : Past g) (eq : ∀ i ≤ n, P i i = Q i i) :
    trade f g P n = trade f g Q n := by
  have balance := cash_same (n := n) a b (fun i lt => eq i lt.le)
  simp only [trade, Diagonal.orders, size, balance, order_eq a b eq]

theorem causal (a : Past f) (b : Past g) : IsCausal (trade f g) :=
  fun _ _ _ earlier => agree a b fun _ le => congrFun (earlier _ le) _

theorem locality (a : Past f) (b : Past g) : Local (trade f g) := by
  intro n x
  refine ⟨(range (n+1)).image (fun j => (j, j)), fun y eq => ?_⟩
  exact agree (P := Function.curry x) (Q := Function.curry y) a b fun j le =>
    eq _ (mem_image_of_mem _ (mem_range.mpr (Nat.lt_succ_of_le le)))

end Downside

theorem Single.trader (h : Single S) :
    ∃ t, IsCausal t ∧ Local t ∧ Outcome t S := by
  obtain ⟨B, C, hB, hC, law⟩ := h
  obtain ⟨f, pf, af⟩ := hB.schedule
  obtain ⟨g, pg, ag⟩ := hC.schedule
  refine ⟨Downside.trade f g, Downside.causal pf pg, Downside.locality pf pg, fun P => ?_⟩
  rw [Downside.safe, law, af, ag]

theorem single_iff : Single S ↔ ∃ t, IsCausal t ∧ Local t ∧ Outcome t S :=
  ⟨Single.trader, fun ⟨_, _, read, ok⟩ => ok.single read⟩

end Rati.LogicalInduction.Compact.Profile
