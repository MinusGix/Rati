import Rati.Bridge.OneSlot

/-! Run with `lake env lean examples/Investment.lean` after building. -/

open Rati.Bridge.ProgramChoice.Preparation

namespace InvestmentExamples

def prices : Prices := { premium := 4, reference := 12, build := 6 }

def rent : Plan := ⟨{}, {}, false⟩
def engine : Plan := ⟨{}, {}, true⟩
def save : Plan := ⟨{source := .observe}, {answer := true}, false⟩
def calibrate : Plan := ⟨{source := .observe, time := true}, {layout := true}, false⟩
def both : Plan := {calibrate with cache := {answer := true, layout := true}}

/-- The workload repeats two regular matches and one stranger. -/
def batch (n : ℕ) : Workload := ⟨2 * n, n⟩

#guard plans.length = 96
#guard prices.answer = 7
#guard prices.layout = 9
#guard winners prices (batch 1) 0 = [rent]
#guard winners prices (batch 1) 1 = [save]
#guard (winners prices (batch 2) 1).length = 2
#guard save ∈ winners prices (batch 2) 1
#guard calibrate ∈ winners prices (batch 2) 1
#guard winners prices (batch 3) 1 = [calibrate]
#guard winners prices (batch 3) 2 = [both]

-- Both worlds have a cooperator as the regular opponent. On the first
-- machine it is slow, and on the second machine it is fast. The setup
-- observation is discarded once the timeout branch has been compiled.
#guard calibrate.store (true, false) = (false, false)
#guard calibrate.store (true, true) = (false, true)
#guard calibrate.store (true, false) = calibrate.store (false, false)
#guard calibrate.play false (true, false) true = .D
#guard calibrate.play false (true, true) false = .C

-- Strangers only. First rent a probe, then retain the proof engine,
-- then prefer a reusable timing rule.
#guard winners prices ⟨0, 1⟩ 1 = [rent]
#guard winners prices ⟨0, 2⟩ 1 = [engine]
#guard (winners prices ⟨0, 3⟩ 1).length = 2
#guard winners prices ⟨0, 4⟩ 1 = [calibrate]

-- An inexpensive build makes a one-time proof the cheapest regular
-- observation. Its conclusion survives after the engine is released.
def compiled : Plan := ⟨{source := .search}, {answer := true}, false⟩
#guard winners {prices with build := 1} ⟨5, 0⟩ 1 = [compiled]
#guard compiled.play true (false, true) true = .C
#guard compiled.play true (true, false) false = .D

-- Prove the crossover for the whole family, including ties.
theorem save_wins (n : ℕ) :
    save ∈ winners prices (batch n) 1 ↔ 1 ≤ n ∧ n ≤ 2 := by
  rw [prices.wins_iff _ (by decide)]
  norm_num [prices, batch, save, Plan.total, bill, Kit.price, Mode.price, Plan.regular,
    Plan.fresh, Prices.oneSlot, Prices.answer, Prices.layout, Prices.direct]
  omega

theorem calibration_wins (n : ℕ) :
    calibrate ∈ winners prices (batch n) 1 ↔ 2 ≤ n := by
  rw [prices.wins_iff _ (by decide)]
  norm_num [prices, batch, calibrate, Plan.total, bill, Kit.price, Mode.price, Plan.regular,
    Plan.fresh, Prices.oneSlot, Prices.answer, Prices.layout, Prices.direct]
  omega

def label : Mode → String
  | .lookup => "lookup"
  | .simulate => "simulate"
  | .prove => "prove"
  | .probe => "probe"

-- (regular count, fresh count, [(regular method, fresh method, setup, total)])
def report (w : Workload) (n : ℕ) :=
  (w.regular, w.fresh, (winners prices w n).map fun a =>
    (label a.regular, label a.fresh, a.kit.price prices a.retain, a.total prices w))

#eval [1, 2, 3, 4].map fun n => report (batch n) 1
#eval [1, 2, 3, 4].map fun n => report ⟨0, n⟩ 1
#eval [0, 1, 2].map fun capacity => report (batch 3) capacity

end InvestmentExamples
