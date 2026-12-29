/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactDeadlines
import Rati.LogicalInduction.Market

/-!
# Evaluating a shared rule in a family of markets

On case i the assignment x supplies both the price history and
the trades to be checked. The worlds may respond to x as well.
An arbitrary number of worlds can be tested at once because a
portfolio has finite support.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V Φ R World I : Type*} [CommRing R]
  {W : I → (C → V) → WorldStream World} {eval : I → World → Φ → R}
  {post : I → (C → V) → Market Φ R} {run : I → (C → V) → Trader Φ R}
  {menu : C → Finset V}

def records (W : I → (C → V) → WorldStream World) (eval : I → World → Φ → R)
    (post : I → (C → V) → Market Φ R) (run : I → (C → V) → Trader Φ R) :
    Table C V I World R :=
  fun i n x => ⟨(W i x).atDay n, fun w => worldProfit (post i x) (eval i) (run i x) w n⟩

theorem one_day {P : (C → V) → Market Φ R} {r : (C → V) → Trader Φ R}
    (see : ∀ n j, Reads (fun x => P x n j)) (orders : ∀ n, Reads (fun x => r x n))
    (pay : World → Φ → R) (n : ℕ) :
    Reads (fun x w => dayProfit (P x) pay (r x) w n) := by
  apply (orders n).bind (u := fun q x w => portfolioProfit (P x) pay q w n)
  intro q x
  obtain ⟨F, good⟩ := Reads.finite (see n) q.support x
  refine ⟨F, fun y agree => funext fun w => ?_⟩
  refine sum_congr rfl fun j hj => ?_
  exact congrArg (fun v => q j * (pay w j - v)) (good y agree j hj)

theorem through_day {P : (C → V) → Market Φ R} {r : (C → V) → Trader Φ R}
    (see : ∀ n j, Reads (fun x => P x n j)) (orders : ∀ n, Reads (fun x => r x n))
    (pay : World → Φ → R) (n : ℕ) :
    Reads (fun x w => worldProfit (P x) pay (r x) w n) := by
  intro x
  obtain ⟨F, good⟩ := Reads.finite (one_day see orders pay) (range (n+1)) x
  exact ⟨F, fun y agree => funext fun w => sum_congr rfl fun j hj =>
    congrFun (good y agree j hj) w⟩

theorem records_daily (see : ∀ i n j, Reads (fun x => post i x n j))
    (orders : ∀ i n, Reads (fun x => run i x n))
    (live : ∀ i n, Reads (fun x => (W i x).atDay n)) :
    Daily (records W eval post run) := by
  intro i n
  exact ((live i n).pair (through_day (see i) (orders i) (eval i) n)).map
    (fun d => Day.mk d.1 d.2)

theorem records_pointwise (see : ∀ i n j, Reads (fun x => post i x n j))
    (orders : ∀ i n, Reads (fun x => run i x n))
    (live : ∀ i n w, Reads (fun x => w ∈ (W i x).atDay n)) :
    Pointwise (records W eval post run) := by
  intro i z
  exact (live i z.1 z.2).pair
    ((through_day (see i) (orders i) (eval i) z.1).map (fun f => f z.2))

variable [LinearOrder R]

theorem shared_iff (see : ∀ i n j, Reads (fun x => post i x n j))
    (orders : ∀ i n, Reads (fun x => run i x n))
    (live : ∀ i n, Reads (fun x => (W i x).atDay n)) :
    (∃ x, Allowed menu x ∧ ∀ i,
      ¬ ExploitsStream (W i x) (eval i) (post i x) (run i x)) ↔
    ∃ (b : I → R) (d : I → R → ℕ), Trials menu (records W eval post run) b (byDate d) :=
  deadlines_iff (records_daily see orders live)

theorem shared_samples_iff (see : ∀ i n j, Reads (fun x => post i x n j))
    (orders : ∀ i n, Reads (fun x => run i x n))
    (live : ∀ i n w, Reads (fun x => w ∈ (W i x).atDay n)) :
    (∃ x, Allowed menu x ∧ ∀ i,
      ¬ ExploitsStream (W i x) (eval i) (post i x) (run i x)) ↔
    ∃ (b : I → R) (F : I → R → Finset (ℕ × World)),
      (∀ i a, (F i a).card ≤ 1) ∧ Trials menu (records W eval post run) b (fun i a => F i a) :=
  samples_iff (records_pointwise see orders live)

end Rati.LogicalInduction.Compact
