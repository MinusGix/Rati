import Rati.Bridge.ActivationDecision

/-!
# A fresh surprise outside the registered comparison

Every workload has one block containing both signals. Using the paid
route on true adds 1/3, using it on false adds nothing, and setup costs
1/6. Each day the two monitored triggers tie at the optimum. An unmonitored
third trigger temporarily leads the price ranking for today's workload.
-/

namespace ActivationDecisionExamples

open Rati.LogicalInduction Adaptive AdaptiveTests MovingClaims Rati.Math
open Rati.Bridge.ActivationDecision
open Rati.Bridge.Activation (check_sound)

def seen (_ : ℕ) (_ : Unit) : Finset Bool := Finset.univ

def sheet : Rati.Bridge.ActivationMarket.Sheet Unit Bool :=
  ⟨fun _ => Finset.univ, fun s => if s then 1/3 else 0, fun _ => 1/6,
    by intro; norm_num, 1, zero_le_one, 1/2⟩

theorem affordable : sheet.Affordable := by
  norm_num [Rati.Bridge.ActivationMarket.Sheet.Affordable, sheet, Fintype.sum_bool]

abbrev Ticket := Claim ℕ Bool Unit

def truth := payout (fun _ : Unit => fun _ : ℕ => sheet)
def worlds : WorldStream Unit := WorldStream.const Set.univ

def surprise (T : Finset Bool) : ℚ := if T = {false} then 1 else sheet.value T

def price : Market Ticket ℚ := fun n q =>
  match q with
  | .trigger i T => if n = i then surprise T else sheet.value T
  | other => truth () other

theorem consistent (w : Unit) : Consistent seen (truth w) :=
  payout_consistent seen (fun _ _ => sheet) w (fun _ => rfl)

theorem unit (n : ℕ) (q : Ticket) : 0 ≤ price n q ∧ price n q ≤ 1 := by
  have good := payout_unit (fun _ : Unit => fun _ : ℕ => sheet) () (fun _ => affordable) q
  cases q with
  | trigger i T =>
    simp only [price, surprise]
    split_ifs <;> first | exact good | norm_num
  | _ => exact good

private theorem primitives (n : ℕ) :
    gross (price n) n = sheet.gross ∧ fees (price n) n = sheet.fee ∧ seen n = sheet.seen := by
  refine ⟨?_, ?_, rfl⟩
  · funext s
    cases s <;> norm_num [gross, price, truth, payout, sheet]
  · funext b
    norm_num [fees, price, truth, payout, sheet]

theorem prior (n d : ℕ) (hd : d < n) (T : Finset Bool) :
    price d (.trigger n T) = truth () (.trigger n T) := by
  simp [price, hd.ne, truth, payout]

def watched : Pick ℕ Bool Unit := fun n _ => ⟨n, Finset.univ, {true}⟩
def allocation (_ : Unit) (s : Bool) : ℚ := if s then 1/6 else 0
def signals : Listing Bool := ⟨[true, false], by decide, by decide +kernel⟩
def blocks : Listing Unit := ⟨[()], by decide, by decide +kernel⟩
def monitor := audit seen signals blocks watched

theorem passes (n : ℕ) :
    (chosen watched price n).checked seen (price n) allocation = true ∧
    (selected monitor price n).quote (price n) = 0 := by
  simp only [monitor, selected, audit, chosen, watched, Comparison.test_quote,
    Comparison.checked, Comparison.excessQuote, Comparison.advantage, value, price,
    ↓reduceIte, (primitives n).1, (primitives n).2.1, (primitives n).2.2]
  decide +kernel

/-- The one comparison is protected. The base repeats that critic, so
there is no hidden assumption of protection against other comparisons. -/
theorem protected_path :
    Protected (fun _ => critic monitor) (fun _ => monitor) worlds truth price := by
  rintro T ⟨k, rfl⟩ ⟨_, high⟩
  obtain ⟨N, w, _, h⟩ := high 0
  apply h.not_ge
  have only : bank (fun _ => critic monitor) (fun _ => monitor) k = critic monitor :=
    by simp [bank]
  dsimp only
  rw [only]
  change worldProfit price truth ((Test.strategy (selected monitor price)).toTrader price) w N ≤ 0
  unfold worldProfit
  refine le_of_eq (Finset.sum_eq_zero fun n _ => ?_)
  have no : (selected monitor price n).excess (price n) = 0 := by
    rw [Test.excess, (passes n).2]
    change max (0 : ℚ) (0-0) = 0
    norm_num
  rw [Test.profit, no, mul_zero, zero_mul]

def unmonitored (n : ℕ) : Comparison ℕ Bool := ⟨n, {false}, {true}⟩

theorem surprise_wins (n : ℕ) :
    (∀ T, T ≠ {false} → price n (.trigger n T) < price n (.trigger n {false})) ∧
    (unmonitored n).checked seen (price n) allocation = true ∧
    (unmonitored n).regret seen (price n) = 1/3 := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [price, ↓reduceIte]
    decide +kernel
  · simp only [unmonitored, Comparison.checked, Comparison.advantage, price, ↓reduceIte,
      (primitives n).1, (primitives n).2.1, (primitives n).2.2]
    decide +kernel
  · have best : finMax (value seen (price n) n) = value seen (price n) n {true} := by
      refine le_antisymm (finMax_le_iff.mpr ?_) (le_finMax _ _)
      exact check_sound _ _ _ _ allocation (Bool.and_eq_true_iff.mp (passes n).1).2
    rw [Comparison.regret, unmonitored]
    change finMax (value seen (price n) n) - value seen (price n) n {false} = _
    rw [best]
    simp only [value, (primitives n).1, (primitives n).2.1, (primitives n).2.2]
    decide +kernel

end ActivationDecisionExamples
