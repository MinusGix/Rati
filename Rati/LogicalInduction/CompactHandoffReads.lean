/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactReads
import Rati.LogicalInduction.EffectiveHandoffTheorem

/-!
# Finite observations for the handoff attack

The next opening block is determined by finitely many orders and
receipts from the current block. To decide whether to trade on date
`n`, it suffices to know the first `n + 1` blocks and their stops.
-/

namespace Rati.LogicalInduction.Compact

open Finset Function Universal.Effective.Corner

namespace Reads

variable {Φ R : Type*} [Field R] [LinearOrder R]

theorem feature (u : ExpressibleFeature Φ R) :
    Reads (fun x : (ℕ × Φ) → R => u.eval (curry x)) := by
  induction u with
  | const c => exact const c
  | price i j => exact get (i, j)
  | add _ _ a b => exact (a.pair b).map fun p => p.1 + p.2
  | mul _ _ a b => exact (a.pair b).map fun p => p.1 * p.2
  | max _ _ a b => exact (a.pair b).map fun p => max p.1 p.2
  | safeInv _ a => exact a.map fun y => 1 / max 1 y

theorem portfolio (d : DayStrategy Φ R) :
    Reads (fun x : (ℕ × Φ) → R => d.toPortfolio (curry x)) := by
  obtain ⟨orders⟩ := d
  unfold DayStrategy.toPortfolio
  induction orders with
  | nil => exact const 0
  | cons p _ ih => exact ((feature p.2).pair ih).map fun v => Finsupp.single p.1 v.1 + v.2

end Reads

namespace HandoffRead

open Handoff

private abbrev Path := (ℕ × Claim) → ℚ

variable {h : ℕ → ℕ} (many : Long h)

private theorem both {f : Path → Bool → ℚ} (read : ∀ s, Reads (fun x => f x s)) :
    Reads f := by
  intro x
  obtain ⟨F, ok⟩ := Reads.finite (u := fun s x => f x s) read univ x
  exact ⟨F, fun y same => funext fun s => ok y same s (mem_univ _)⟩

private theorem gap (n j : ℕ) : Reads (fun x : Path => Relay.gap (curry x) n j) :=
  ((Reads.get (n, none)).pair (Reads.get (n, some j))).map fun v => v.1 - v.2

private theorem record (q : Block h) (i : ℕ) :
    Reads (fun x : Path => q.tape (curry x) i) := by
  have orders : Reads (fun x : Path => (q.tape (curry x) i).quantity) := by
    apply both
    intro s
    have bit : Reads (fun x : Path => q.observe (curry x) i s) :=
      (Reads.get (q.date i, leg s (q.date i))).map (Universal.Effective.Reader.digit (q.date i))
    exact bit.bind (u := fun z x => (q.orderAt i s z).eval (curry x))
      fun z => Reads.feature _
  have discounts : Reads (fun x : Path => (q.tape (curry x) i).discount) := by
    apply both
    intro s
    cases s
    · exact (gap (q.date i) q.target).map fun x => factor q.stage i * x
    exact gap (q.date i) (q.date i)
  exact (orders.pair discounts).map fun v => Relay.Record.mk v.1 v.2

/-- The realised block length can depend on prices. Its maximum length
is known as soon as the opening account is fixed. -/
private theorem outcome (q : Block h) :
    Reads (fun x : Path => (q.last (curry x), q.next many (curry x))) := by
  intro x
  obtain ⟨F, ok⟩ := Reads.finite (record q) (range (length q.stage)) x
  refine ⟨F, fun y eq => ?_⟩
  have same := fun i lt => ok y eq i (mem_range.mpr lt)
  obtain ⟨up, net⟩ := Tape.close_congr same
  refine Prod.ext (Tape.stop_congr same) ?_
  change q.next many (curry x) = q.next many (curry y)
  unfold Block.next Block.net Block.advance
  rw [net, propext up]

private theorem block (r : ℕ) :
    Reads (fun x : Path => play many (curry x) r) := by
  induction r with
  | zero => exact Reads.const (Block.make many Account.initial 0)
  | succ r ih =>
    exact ih.bind (u := fun q x => q.next many (curry x))
      fun q => (outcome many q).map Prod.snd

private theorem schedule (r : ℕ) :
    Reads (fun x : Path =>
      (play many (curry x) r, (play many (curry x) r).last (curry x))) :=
  (block many r).bind (u := fun q x => (q, q.last (curry x)))
    fun q => (outcome many q).map fun v => (q, v.1)

private theorem active {P Q : Prices} {n : ℕ} {v : ℕ × ℕ}
    (same : ∀ r ∈ range (n + 1),
      (play many P r, (play many P r).last P) = (play many Q r, (play many Q r).last Q))
    (yes : Active many P n v) :
    Active many Q n v ∧ play many P v.1 = play many Q v.1 := by
  have early : v.1 ≤ n := ((growing many P).id_le v.1).trans
    (((play many P v.1).later v.2).trans_eq yes.2)
  obtain ⟨eq, stop⟩ := Prod.mk.inj (same v.1 (mem_range.mpr (Nat.lt_succ_of_le early)))
  exact ⟨⟨yes.1.trans_eq stop, by rw [← eq]; exact yes.2⟩, eq⟩

private theorem output_reads (p : Person) (n : ℕ) (z : Bool) :
    Reads (fun x : Path => output many p (curry x) n z) := by
  intro x
  obtain ⟨F, good⟩ := Reads.finite (schedule many) (range (n + 1)) x
  refine ⟨F, fun y eq => ?_⟩
  dsimp only
  by_cases works : ∃ v, Active many (curry x) n v
  · obtain ⟨v, yes⟩ := works
    obtain ⟨also, same⟩ := active many (good y eq) yes
    rw [output_on _ _ yes, output_on _ _ also, same]
  have idle : ¬ ∃ v, Active many (curry y) n v := by
    rintro ⟨v, yes⟩
    exact works ⟨v, (active many (fun r hr => (good y eq r hr).symm) yes).1⟩
  rw [output_off _ _ works, output_off _ _ idle]

end HandoffRead

/-- Each member of the handoff family needs only finitely many prices
for a fixed day's portfolio, including on days with no active block. -/
theorem handoff_reads {h : ℕ → ℕ} (many : Handoff.Long h) (p : Handoff.Person) (n : ℕ) :
    Reads (fun x : (ℕ × Claim) → ℚ => Handoff.run many p (curry x) n) := by
  simp only [Handoff.run_eq]
  have bit := (Reads.get (V := ℚ) (n, leg p.side n)).map (Universal.Effective.Reader.digit n)
  have select := bit.bind (u := fun z x => Handoff.output many p (curry x) n z)
    (HandoffRead.output_reads many p n)
  exact select.bind (u := fun d x => d.toPortfolio (curry x)) Reads.portfolio

end Rati.LogicalInduction.Compact
