import examples.ActivationQuotes
import Rati.LogicalInduction.AdaptiveHull

/-!
# A balanced set of acquisition prices with a sure loss

Keep the train prices for signal 6 and the shared setup credit, take
the validation price for signals 7 and 15, and derive the union price
by accounting. Each price lies in the range seen on those two ledgers.
No single mixture of the ledgers gives these prices.
-/

namespace QuoteAudit

open Rati.LogicalInduction AdaptiveQuote
open Rati.LogicalInduction.MovingClaims (Test)
open ActivationQuotes Claim

def hybrid : Claim → ℚ
  | .right => prices validation right
  | .union => prices train left + prices validation right + prices train shared - prices train skip
  | c => prices train c

theorem ranges (c : Claim) :
    min (payoff false c) (payoff true c) ≤ hybrid c ∧
    hybrid c ≤ max (payoff false c) (payoff true c) := by
  cases c <;> decide +kernel

theorem balanced : gap hybrid = 0 := by decide +kernel

theorem missed (s : Bool) : (test s).loss hybrid = 0 := by
  cases s <;> decide +kernel

def panel : Panel Claim where
  width := 4
  count := 1
  claims := ![skip, left, right, union, shared]
  pay i j := payoff (i == 1) (![skip, left, right, union, shared] j)
  tolerance := 0
  nonneg := le_rfl

theorem covered (w : Bool) : panel.distance (payoff w) ≤ panel.tolerance := by
  cases w
  · exact panel.listed 0 (fun _ => rfl)
  · exact panel.listed 1 (fun _ => rfl)

def radius : ℚ := 4835048234943441 / 131473346471000000
def p : ℚ := 46753341 / 150169442

/-- A pair of matching certificates. The mixture uses mass p on train.
Sell 1 - p units of the left claim and buy p units of the right one. -/
def solution : QuoteDistance.Witness panel.pay (panel.read hybrid) where
  δ := radius
  nonneg := by decide +kernel
  w := ![p, 1 - p]
  w_nonneg := by change ∀ i : Fin 2, _; intro i; fin_cases i <;> decide +kernel
  w_sum := by decide +kernel
  error := by change ∀ i : Fin 5, _; intro i; fin_cases i <;> decide +kernel
  h := ![0, 1 - p, -p, 0, 0]
  norm := by decide +kernel
  profit := by change ∀ i : Fin 2, _; intro i; fin_cases i <;> decide +kernel

theorem exact_distance : panel.distance hybrid = radius := by
  let c := QuoteDistance.optimal panel.pay (panel.read hybrid)
  exact le_antisymm ((c.fits_iff radius).mpr
    ⟨solution.w, solution.w_nonneg, solution.w_sum, solution.error⟩)
    ((c.guarantees_iff radius).mpr ⟨solution.h, solution.norm, solution.profit⟩)

def mix (t : ℚ) (c : Claim) := t * payoff false c + (1 - t) * payoff true c

def corrected := mix p

/-- The switch does not depend on how an optimizer breaks ties. Left
forces at least p mass on train, right forces at most p. -/
theorem unique (t : ℚ) (fits : ∀ c, |hybrid c - mix t c| ≤ radius) : t = p := by
  have hi := (abs_le.mp (fits left)).2
  have lo := (abs_le.mp (fits right)).1
  have left_tight : hybrid left - mix p left = radius := by decide +kernel
  have right_tight : hybrid right - mix p right = -radius := by decide +kernel
  unfold mix at hi lo left_tight right_tight
  apply le_antisymm
  · apply (mul_le_mul_iff_left₀
      (show 0 < payoff false right - payoff true right by decide +kernel)).mp
    linarith only [lo, right_tight]
  · apply (mul_le_mul_iff_left₀
      (show 0 < payoff false left - payoff true left by decide +kernel)).mp
    linarith only [hi, left_tight]

theorem switch :
    hybrid right < hybrid union ∧ corrected union < corrected right := by decide +kernel

def forecast : Forecast Claim := ⟨panel, panel.read hybrid, solution⟩

theorem charge :
    AdaptiveBatch.charge [forecast.test] hybrid = radius ^ 2 := by
  have eq : forecast.test.quote hybrid - forecast.test.upper = radius := by
    rw [Forecast.test, Panel.quote]
    change (∑ j, solution.h j * panel.read hybrid j) - (solution.upper + 0) = _
    rw [add_zero]
    exact solution.tight
  simp [AdaptiveBatch.charge, Test.loss, Test.excess, eq,
    max_eq_right (show 0 ≤ radius from solution.nonneg),
    show forecast.test.weight = 1 from rfl]

def market : Market Claim ℚ := fun _ => hybrid

/-- The same precommitted test works every day. -/
theorem exploited :
    ExploitsStream worlds payoff market
      ((AdaptiveBatch.policy (one (fun _ _ => forecast))).toTrader market) := by
  have pos : 0 < radius^2 := by decide +kernel
  have gain (n : ℕ) (w : Bool) :
      radius^2 ≤ dayProfit market payoff
        ((AdaptiveBatch.policy (one (fun _ _ => forecast))).toTrader market) w n := by
    rw [← charge]
    exact AdaptiveBatch.charge_le market payoff w n [forecast.test] fun t ht => by
      obtain rfl := List.mem_singleton.mp ht
      exact forecast.valid (payoff w) (covered w)
  exact exploitsStream_of_nonneg_and_inf_gain (w := false) (by simp [worlds]) pos
    (fun n w _ => pos.le.trans (gain n w)) (fun n => ⟨n, le_rfl, gain n false⟩)

/- Execute one criticism, then compare the two decisions. -/
#guard gap hybrid == 0 && forecast.test.excess hybrid == radius
#guard decide (hybrid right < hybrid union) && decide (corrected union < corrected right)

namespace Sharp

/-- The only possible payoff is (0,1). Both coordinates tie at the
estimate, and both are zero at publication. The first coordinate is a
valid maximizing test at the estimate and is useless at publication. -/
def truth (_ : Fin 1) : Fin 2 → ℚ := ![0,1]
def estimate (_ : Fin 2) : ℚ := 1/2
def publicPrice (_ : Fin 2) : ℚ := 0

def old : QuoteDistance.Witness truth estimate where
  δ := 1/2
  nonneg := by decide +kernel
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by decide +kernel
  error := by intro i; fin_cases i <;> decide +kernel
  h := ![1,0]
  norm := by decide +kernel
  profit := by intro i; fin_cases i; decide +kernel

def actual : QuoteDistance.Witness truth publicPrice where
  δ := 1
  nonneg := zero_le_one
  w := fun _ => 1
  w_nonneg := fun _ => zero_le_one
  w_sum := by decide +kernel
  error := by intro i; fin_cases i <;> decide +kernel
  h := ![0,-1]
  norm := by decide +kernel
  profit := by intro i; fin_cases i; decide +kernel

theorem forecast_charge :
    (∀ j, |estimate j - publicPrice j| = 1/2) ∧
    max 0 ((∑ j, old.h j * publicPrice j) - old.upper) = 0 ∧
    actual.δ = 2 * (1/2) := by
  exact ⟨fun _ => by unfold estimate publicPrice; decide +kernel, by decide +kernel,
    by decide +kernel⟩

/-- At the estimate, following the first coordinate at a tie costs
twice the distance when the payoff is corrected. -/
theorem decision_charge :
    estimate 0 = estimate 1 ∧ truth 0 1 - truth 0 0 = 2 * old.δ := by
  decide +kernel

end Sharp

end QuoteAudit
