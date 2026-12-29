/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.LateReversal

/-!
# A proof-search critic that follows yesterday's published prices

Two runs, each with three possible outcomes. Each outcome records acceptance
by 25, acceptance by 100 only, or no receipt. The critic initially checks the
first run. When its two prices are ordered it moves to the second. Only the
two selected claims are repaired.
-/

namespace SearchDeadlineExamples

open Rati.LogicalInduction Adaptive AdaptiveTests SearchDeadline

abbrev Ω := Bool → Fin 3

def W : WorldStream Ω := .const Set.univ

def cost (w : Ω) (r : Bool) : Option ℕ :=
  match (w r).val with
  | 0 => some 20
  | 1 => some 60
  | _ => none

def table := Proposer.finiteTable W (paid cost) (dec := fun _ _ => isTrue (Set.mem_univ _))

theorem bounds : ∀ w ∈ W.atDay 0, ∀ q, 0 ≤ paid cost w q ∧ paid cost w q ≤ 1 := by
  intro w _ q
  unfold paid
  cases cost w q.1 <;> simp
  split_ifs <;> norm_num

def choose : Selector Bool
  | 0, _ => ⟨false, 25, 75⟩
  | n+1, h =>
    let last := h ⟨n, Nat.lt_succ_self n⟩
    ⟨decide (last (false,25) ≤ last (false,100)), 25, 75⟩

def idle (_ : ℕ) : Policy (Claim Bool) :=
  ⟨fun _ _ => ⟨[]⟩, fun n _ => Nat.zero_le n⟩

def checks (_ : ℕ) := audit choose

def raw (_ : ℕ) (_ : Market (Claim Bool) ℚ) (q : Claim Bool) : ℚ :=
  if q.2 = 25 then 1 else 0

def published := market table bounds (bank idle checks) raw

/-- A property of the full stream, separately from the two-day run below. -/
theorem ordered {ε : ℚ} (he : 0 < ε) :
    ∃ N, ∀ n ≥ N, violation choose published n ≤ ε :=
  eventually_ordered idle (fun _ => choose) (W := W) (cost := cost)
    (fun _ => ⟨fun _ => 0, Set.mem_univ _⟩)
    (market_li table bounds (bank idle checks) raw) 0 he

/-- Unlike eventual ordering, this uses the concrete check through N.
For the first registered critic there are fewer than 48 reversals of
size at least one half across any finite run. -/
theorem few_large (N : ℕ) :
    mistakes choose published 0 N (1/2) < 48 := by
  have h := count_bound idle (fun _ => choose) (W := W) (cost := cost)
    ⟨fun _ => 0, Set.mem_univ _⟩
    (market_checked table bounds (bank idle checks) raw N) 0
    (ε := 1/2) (by norm_num)
  change (mistakes choose published 0 N (1/2) : ℚ) * (1/2)^2 < 12 * 4^0 at h
  have : (mistakes choose published 0 N (1/2) : ℚ) < 48 := by linarith
  exact_mod_cast this

/-- Other than immediately valid deadline tests, this firm has only idle
policies. No one pays another account's gains. The stronger daily rate
therefore rules out a reversal of size ½ from day three onward. -/
theorem rate (N : ℕ) : violation choose published N ^ 2 ≤ (1/2 : ℚ)^N := by
  have h := daily_reversal idle (fun _ => choose) (W := W) (cost := cost)
    (market_checked table bounds (bank idle checks) raw N) ⟨fun _ => 0, Set.mem_univ _⟩
    (by
      intro m _ j _ w _
      simp [dayProfit, idle, Policy.toTrader, DayStrategy.toPortfolio]) 0 (Nat.zero_le _)
  exact h

theorem small (N : ℕ) (hN : 3 ≤ N) : violation choose published N < 1/2 := by
  have h := (rate N).trans
    (pow_le_pow_of_le_one (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num) hN)
  by_contra! large
  linarith [pow_le_pow_left₀ (by norm_num : (0 : ℚ) ≤ 1/2) large 2]

-- Specializing the rule to these policies keeps the price search fast
-- in Lean's interpreter. The rule is definitionally the one used above.
def rule : Rule (Claim Bool) := fun n h => checked table bounds (bank idle checks) raw n h

example : Rule.market rule = published := rfl

-- Compute the history only once, sharing it across the four lookups per date.
def replay : List ((ℚ × ℚ) × (ℚ × ℚ)) :=
  let h := (Rule.history rule 2).val
  let pair := fun n run => (h n (run,25), h n (run,100))
  (List.range 2).map fun n => (pair n false, pair n true)

#guard replay = [((1/2, 1/2), (1, 0)), ((1, 0), (1/2, 1/2))]
#eval replay

-- The same aggregate check can accept a large reversal when another trader loses.
-- Here the bad date is day 3. The proof works for any positive date.
#guard (List.range 5).map (violation (LateReversal.select 0) (LateReversal.prices 2)) =
  [0, 0, 0, 1/2, 0]
#guard Proposer.passes LateReversal.table (freeze LateReversal.policies (LateReversal.prices 2))
  (LateReversal.prices 2) 3 (LateReversal.prices 2 3)

end SearchDeadlineExamples
