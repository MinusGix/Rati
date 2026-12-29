import Rati.LogicalInduction.AdaptiveSeparation

/-!
The published day-zero quote selects a new claim. A switch of claim leaves a
breached account inactive. A fresh account placing the same order can trade.
-/

namespace AdaptiveExamples

open Rati.LogicalInduction Rati.LogicalInduction.Adaptive

def worlds : WorldStream (Bool × Bool) := .const Set.univ

def payoff (w : Bool × Bool) (φ : ℕ) : ℚ :=
  if (if φ = 0 then w.1 else w.2) then 1 else 0

def table := Proposer.finiteTable worlds payoff (dec := fun _ _ => isTrue (Set.mem_univ _))

theorem unit : ∀ w ∈ worlds.atDay 0, ∀ φ, 0 ≤ payoff w φ ∧ payoff w φ ≤ 1 := by
  intro w _ φ
  unfold payoff
  split_ifs <;> norm_num

/-- Buy two shares. On positive dates use the denominator of yesterday's
published quote for claim zero as the next claim identifier. -/
def orders : (n : ℕ) → Transcript ℕ n
  | 0 => .emit ⟨[(0, .const 2)]⟩ le_rfl
  | n + 1 => .read ⟨n, Nat.lt_succ_self n⟩ 0 fun q =>
      .emit ⟨[(q.den, .const 2)]⟩ (Nat.zero_le _)

def buyer : Policy ℕ := .ofTranscript orders

def proposal (_ : ℕ) (_ : Market ℕ ℚ) (_ : ℕ) : ℚ := 1/4

def published := market table unit (fun _ => buyer) proposal

def target (P : Market ℕ ℚ) : List ℕ := ((buyer.freeze P).day 1).orders.map Prod.fst

-- Correction changes tomorrow's order from claim 4 to claim 2.
#guard target (fun n => proposal n (fun _ _ => 0)) = [4]
#guard published 0 0 = 1/2
#guard target published = [2]
#guard published 1 2 = 1
#guard published 1 4 = 1/4

-- In world (false,false), the first purchase used the entire unit budget.
-- Compare the old account to a fresh account activated on day one.
def scale (activation : ℕ) : ℚ :=
  Proposer.damping table (buyer.freeze published) activation 1 published 1 (fun _ => 1/2)

#guard Proposer.earnings (buyer.freeze published) 0 published (payoff (false,false)) 0 = -1
#guard scale 0 = 0
#guard scale 1 = 1
#eval (published 0 0, target published, published 1 2, scale 0, scale 1)

/-- On each run the buyer freezes to a strategy. No single fixed expression
strategy makes the same trades on every unit-interval history. -/
theorem no_static_buyer :
    ¬ ∃ s : ExprStrategy ℕ ℚ, ∀ P : Market ℕ ℚ, (∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1) →
      s.toTrader P 1 = buyer.toTrader P 1 := by
  rintro ⟨s, simulates⟩
  let S := (s.day 1).tradedClaims
  let k := S.sup id + 1
  let q : ℚ := ⟨1, k, Nat.succ_ne_zero _, by simp⟩
  let P : Market ℕ ℚ := fun _ _ => q
  have bounded : ∀ d φ, 0 ≤ P d φ ∧ P d φ ≤ 1 := by
    intro d φ
    simp [P, Rat.le_iff, q, k]
  have mem : k ∈ (s.toTrader P 1).support := by
    rw [simulates P bounded, Finsupp.mem_support_iff]
    change (DayStrategy.toPortfolio (Φ := ℕ) (R := ℚ) ⟨[(k, .const 2)]⟩ P) k ≠ 0
    simp [DayStrategy.toPortfolio, ExpressibleFeature.eval]
  have h : k ∈ S := (s.day 1).toPortfolio_support_subset P mem
  exact (Nat.not_succ_le_self (S.sup id)) (Finset.le_sup (f := id) h)

section Precision

open AdaptiveSeparation

/-- The static strategy carries one order per possible response. -/
def staticBuyer := AdaptiveGrid.compile (grid 7) AdaptiveSeparation.orders

def selectedStake (k : ℕ) : ℚ :=
  let P : Market ℕ ℚ := fun _ _ => 1 / (k : ℚ)
  (((staticBuyer.day 1).orders.filter (fun p => p.1 == k)).map (fun p => p.2.eval P)).sum

-- Three bits for a positive denominator allow seven different branches.
#guard (staticBuyer.day 1).orders.length = 7
#guard (List.range 7).all (fun i => selectedStake (i + 1) = 1)
#guard selectedStake 8 = 0

-- The separating market against this particular static enumeration.
def challenge := prices (fun _ => staticBuyer)

def chosen (n : ℕ) : ℕ := (challenge n 0).den

#guard (List.range 4).all fun n =>
  chosen n > 7 && challenge (n+1) (chosen n) == 0 &&
    (((AdaptiveSeparation.buyer.freeze challenge).day (n+1)).orders.map Prod.fst == [chosen n])

#eval (List.range 4).map fun n => (challenge n 0, chosen n, challenge (n+1) (chosen n))

end Precision

end AdaptiveExamples
