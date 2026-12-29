/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPublicRecovery

/-!
# A five-action decision that detects extra information

A pass is worth 1-c on agreement, with c the agreement crossover.
Alternatively name a diagonal or an off-diagonal cell. Their gains
test the positivity of a reconstructed channel and its residuals.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Public.Audit
open Set TwoReader Masks Rati.Learning
open Channel Rati.Math

variable (n : Noise)

abbrev State := Bool × Bool

/-- A diagonal choice bets against that agreement. An off-diagonal
choice keeps a reduced agreement payment and bets on that disagreement. -/
def test (x : State) : Option State → ℝ
  | none => if x.1 = x.2 then 1 - agreementFlip n.p else 0
  | some a => if a.1 = a.2 then
      if x.1 = x.2 ∧ x.1 ≠ a.1 then 1 else 0
    else if x.1 = x.2 then 1 - 2 * agreementFlip n.p else if x = a then 1 else 0

theorem bounded : UnitPayoff (test n) := by
  intro x a
  have h := flip_range n
  cases a <;> simp only [test] <;> split_ifs <;> constructor <;> linarith only [h.1,h.2]

/-- Twice the agreement crossover, also the odds of disagreement. -/
def ratio := 2 * agreementFlip n.p

theorem ratio_mem : ratio n ∈ Ioo (0 : ℝ) 1 := by
  have a := flip_mem ⟨n.pos, n.small⟩
  unfold ratio
  constructor <;> linarith only [a.1, a.2]

theorem odds : (1 - n.p) * ratio n = n.p := by
  unfold ratio
  linarith only [half_flip n]

def center (f : State → ℝ) := (f (false, false) + f (true, true)) / 2

/-- Value of always passing, in the original prior. -/
def base := 1 - 3 * n.p / 2

theorem baseline : (∑ x, weighted (prior n) (test n) x none) = base n := by
  simp [weighted,prior,square,cell,Fintype.sum_prod_type,test,base]
  linarith only [half_flip n]

def gain (f : State → ℝ) (a : State) :=
  ∑ x, f x * (weighted (prior n) (test n) x (some a) - weighted (prior n) (test n) x none)

theorem gain_agreement (f : State → ℝ) (b : Bool) :
    gain n f (b, b) = (1 - n.p) / 2 * (ratio n * center f - f (b, b)) := by
  cases b <;>
    simp [gain, weighted, prior, square, cell, Fintype.sum_prod_type, test, ratio, center] <;>
    ring

theorem gain_disagreement (f : State → ℝ) (b : Bool) :
    gain n f (b,!b) = n.p / 2 * (f (b,!b) - center f) := by
  have e := congrArg (fun v => f (false,false) * v) (half_flip n)
  have d := congrArg (fun v => f (true,true) * v) (half_flip n)
  cases b <;> simp [gain,weighted,prior,square,cell,Fintype.sum_prod_type,test,center] <;>
    linarith only [e,d]

end Rati.Condensation.NoisyParity.Words.Public.Audit
