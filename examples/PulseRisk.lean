import Rati.Physics.SharedCoins
import Mathlib.Tactic.NormNum

/-! Run with `lake env lean examples/PulseRisk.lean` after building the library. -/

open Rati.Physics.Stream.Triple

namespace PulseRiskExamples

def rules : List Rule :=
  [.concede false, .concede true, .invert, .commit false false, .commit false true,
   .commit true false, .commit true true]

def optimal (w : Word → ℚ) := rules.filter fun plan => loss w plan.reader == best w

-- Eight equally likely streams. A more costly false positive breaks the tie.
def uniform (_ : Word) : ℚ := 1 / 8
def asymmetric (x : Word) : ℚ := if truth x then 1 / 8 else 3 / 8

#eval (best uniform, optimal uniform)
#guard best uniform = 1 / 8
#guard optimal uniform = [.concede false, .concede true]
#guard optimal asymmetric = [.concede true]

-- Expensive agreement errors. The optimal rule simply keeps the second report.
def prices (x : Word) : ℚ :=
  if x.1 = x.2.1 then 4 else if x.1 = x.2.2 then 1 else 3

#eval (best prices, optimal prices)
#guard best prices = 2
#guard optimal prices = [.commit false true]
#guard ∀ x : Word, answer (Rule.commit false true).reader x = x.2.1

def unknown : Band := ⟨0, 1, by norm_num, by norm_num, by norm_num⟩
def rare : Band := ⟨0, 3/10, by norm_num, by norm_num, by norm_num⟩
def uncertain : Band := ⟨3/5, 9/10, by norm_num, by norm_num, by norm_num⟩
def frequent : Band := ⟨9/10, 1, by norm_num, by norm_num, by norm_num⟩

def risks (B : Band) := (B.deterministic, B.fresh, B.lottery)

#eval [unknown, rare, uncertain, frequent].map risks
#guard risks unknown = (1, 1/3, 1/5)
#guard risks rare = (3/10, 1/10, 3/40)
#guard risks uncertain = (2/5, 3/10, 1/5)
#guard risks frequent = (1/10, 1/10, 1/10)

-- Verify the two implementations of each lottery on all eight inputs.
#guard ∀ x : Word, Lottery.four.risk x = Modes.two.risk x
#guard ∀ x : Word, Lottery.five.risk x = Modes.three.risk x

example : ¬ ∃ R : Fresh, unknown.Within R.risk (1/5) := by
  rw [Band.fresh_iff]
  norm_num [Band.fresh, unknown]

example : ∃ P : Modes, unknown.Within P.risk (1/5) := by
  rw [Band.modes_iff]
  norm_num [Band.lottery, unknown]

end PulseRiskExamples
