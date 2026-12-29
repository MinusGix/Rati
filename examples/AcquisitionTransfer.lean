import Rati.Bridge.AcquisitionTransfer

/-!
# An optimal purchase that reverses under demand shift

A helper adds one checked proof on a hit and none on a miss. Give the
proof a prize of `4k`. Both the setup and a single retrieval cost `k`.
All three laws see both workloads. The signal cannot tell them apart.
-/

namespace AcquisitionTransferExamples

open Rati.Learning Rati.Math Rati.Bridge.DemandSignal Rati.Bridge.AcquisitionTransfer
open Rati.Bridge.LemmaReuse (Ledger)

def offer (k : ℚ) :=
  purchase (fun hit : Bool => ⟨if hit then 1 else 0, 0, 1⟩) (4 * k) k k

def high : ProbDist Bool ℚ :=
  .mix (1 / 4) (by norm_num) (by norm_num) (.dirac true) (.dirac false)

def low : ProbDist Bool ℚ :=
  .mix (1 / 4) (by norm_num) (by norm_num) (.dirac false) (.dirac true)

def fair : ProbDist Bool ℚ :=
  .mix (1 / 2) (by norm_num) (by norm_num) (.dirac false) (.dirac true)

def label (_ : Bool) := ()

theorem support (x : Bool) : 0 < high x ∧ 0 < low x ∧ 0 < fair x := by
  cases x <;> norm_num [high, low, fair, ProbDist.dirac]

theorem gains (k : ℚ) :
    (high.expect fun x => offer k x true) = k ∧
    (low.expect fun x => offer k x true) = -k ∧
    (fair.expect fun x => offer k x true) = 0 := by
  norm_num [high, low, fair, ProbDist.expect_mix, offer, purchase, Ledger.net, Ledger.gross]
  constructor
  · ring
  · constructor <;> ring

private theorem best (law : ProbDist Bool ℚ) (k : ℚ) :
    value law (offer k) label = max (law.expect fun x => offer k x true) 0 := by
  have pass : (law.expect fun x => offer k x false) = 0 := law.expect_const _
  rw [show value law (offer k) label = blind law (offer k) from (blind_eq _ _).symm,
    blind, finMax_bool, pass]

/-- Changing just the hit frequency from three quarters to one quarter
turns a training gain of k into a deployment loss of k. The size of the
loss is arbitrary even though the training policy is optimal. -/
theorem reversal (k : ℚ) (hk : 0 < k) :
    payoff high (offer k) label (fun _ => true) = value high (offer k) label ∧
    value high (offer k) label = k ∧
    payoff low (offer k) label (fun _ => true) = -k ∧
    value low (offer k) label = 0 := by
  simp only [payoff, best, (gains k).1, (gains k).2.1, max_eq_left hk.le,
    max_eq_right (neg_nonpos.mpr hk.le), and_self]

/-- Passing at a training tie attains the transfer bound when demand
rises. The coefficient one on the error range cannot be reduced. -/
theorem tight (k : ℚ) (hk : 0 < k) :
    payoff fair (offer k) label (fun _ => false) = value fair (offer k) label ∧
    value high (offer k) label - payoff high (offer k) label (fun _ => false) = k ∧
    (∑ s, mass high label s * oscillation (error high (offer k) label
      (mean fair (offer k) label) s)) = k := by
  have pass (law : ProbDist Bool ℚ) : (law.expect fun x => offer k x false) = 0 :=
    law.expect_const _
  have mass_one (law : ProbDist Bool ℚ) (s : Unit) : mass law label s = 1 := by
    simpa [mass, label] using law.sum_eq_one
  have avg (law : ProbDist Bool ℚ) (s : Unit) (b : Bool) :
      mean law (offer k) label s b = law.expect fun x => offer k x b := by
    rw [mean, mass_one, div_one]
    simp [score, label, ProbDist.expect]
  simp only [payoff, pass, best, (gains k).1, (gains k).2.2, Fintype.sum_unique,
    mass_one, one_mul, oscillation, finMax_bool, finMin_bool, error, avg, sub_zero,
    max_eq_left hk.le, min_eq_right hk.le, max_self, and_self]

end AcquisitionTransferExamples
