/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderHidden

/-!
# Finding gains and certifying losses

All claims are free. A world names one claim `(k, x)`, a simulation
budget and a win bit. Only that claim pays. Buy `k + 2` shares of one
claim on date `k`. Winning pays `k + 2`. Losing costs one unit unless
the simulation discovers that `x` lies below the barrier for `k`, in
which case the whole stake is lost.

The barrier is the eventual value of the finite simulations. It
outgrows every computable choice of names. For each computable choice
we can still find a winning date and world for any target. The obstacle
is keeping losses bounded across all worlds.
-/

namespace LogicalEffectiveExamples

open Rati.LogicalInduction Universal Effective Hidden
open scoped Rati.LogicalInduction.Universal.Groups.Program

def ticket (j : Claim) : Order Claim := [(j, (j.1 : ℚ) + 2)]

/-- Payoff of the ticket matching the world's claim. -/
def receipt (w : Outcome) : ℚ := ((w.1.1 : ℚ) + 2) * factor w

-- The date-zero barrier is one. The final bit selects loss or gain.
#guard receipt ((0, 0), 0, false) == -2
#guard receipt ((0, 1), 0, false) == -1
#guard receipt ((0, 1), 0, true) == 2

private theorem ticket_value (p : Claim → ℚ) (j : Claim) :
    value p (shares (ticket j)) = ((j.1 : ℚ) + 2) * p j := by
  simp only [ticket, shares_cons, shares_nil, add_zero, value_single]

private theorem limited (w : Outcome) (high : barrier w.1.1 ≤ w.1.2) : -1 ≤ receipt w := by
  unfold receipt factor
  split
  · rw [mul_one]
    linarith [Nat.cast_nonneg (α := ℚ) w.1.1]
  rw [ite_eq_right (not_lt.mpr ((approx_le ..).trans high)), ← mul_div_assoc,
    mul_div_cancel_left₀ _ (by positivity)]

/-- A strict floor of `-3/2` distinguishes the unit loss from every
full loss. Already a single ticket at date zero encodes a barrier test. -/
theorem clears_iff (j : Claim) :
    StrictFloor worlds payoff 0 (ticket j) (-3 / 2) ↔ barrier j.1 ≤ j.2 := by
  constructor
  · rintro ⟨d, gt, floor⟩
    by_contra! low
    obtain ⟨s, seen⟩ := (lt_barrier_iff ..).mp low
    have loss := floor (j, s, false) trivial
    simp [ticket_value, payoff, factor, seen] at loss
    linarith [Nat.cast_nonneg (α := ℚ) j.1]
  intro high
  refine ⟨-1, by norm_num, fun w _ => ?_⟩
  by_cases eq : j = w.1
  · subst j
    simpa [ticket_value, payoff, receipt] using limited w high
  simp [ticket_value, payoff, eq]

/-- No program can halt exactly on the tickets that pass this floor test. -/
theorem no_risk_recognizer :
    ¬ REPred (fun j => StrictFloor worlds payoff 0 (ticket j) (-3 / 2)) :=
  fun test => barrier_not_re (test.of_eq clears_iff)

noncomputable def buy (g : ℕ → ℕ) : Trader Claim ℚ :=
  fun k => shares (ticket (k, g k))

/-- At most one purchase contributes to the cumulative profit in a world. -/
theorem profit (g : ℕ → ℕ) (k x s : ℕ) (b : Bool) (n : ℕ) :
    worldProfit 0 payoff (buy g) ((k, x), s, b) n =
      if k ≤ n ∧ g k = x then receipt ((k, x), s, b) else 0 := by
  have step (i : ℕ) : dayProfit 0 payoff (buy g) ((k, x), s, b) i =
      if i = k then (if g k = x then receipt ((k, x), s, b) else 0) else 0 := by
    by_cases eq : i = k <;>
      simp [dayProfit, buy, profit_value, ticket_value, payoff, eq, receipt, mul_ite]
  simp [worldProfit, step, Finset.sum_ite_eq', ite_and]

theorem gains (g : ℕ → ℕ) : UnboundedAboveStream worlds payoff 0 (buy g) := by
  intro B
  obtain ⟨k, high⟩ := exists_nat_gt B
  refine ⟨k, ((k, g k), 0, true), trivial, ?_⟩
  simp [profit, receipt, factor]
  linarith

theorem scheduled {g : ℕ → ℕ} (comp : Computable g) : buy g ∈ schedules Claim := by
  refine ⟨fun k => ticket (k, g k), ?_, fun _ => rfl⟩
  exact Computable.list_cons.comp ((Computable.id.pair comp).pair
    (Groups.Program.add_prim.to_comp.comp natCast_prim.to_comp (Computable.const 2)))
    (Computable.const [])

/-- The witness search returns a date and a world beating each target. -/
theorem find_wins {g : ℕ → ℕ} (comp : Computable g) :
    ∃ f : ℚ → ℕ × Outcome, Computable f ∧
      ∀ B, B < worldProfit 0 payoff (buy g) (f B).2 (f B).1 := by
  have quote : Computable₂ (0 : Market Claim ℚ) := Computable.const (0 : ℚ)
  obtain ⟨f, search, hit⟩ := witnesses payoff_prim.to_comp quote (true_re _)
    (scheduled comp) (gains g)
  exact ⟨f, search, fun B => (hit B).2⟩

/-- On every sufficiently late date some world realizes the full loss. -/
theorem full_losses {g : ℕ → ℕ} (comp : Computable g) :
    ∃ N, ∀ k ≥ N, ∃ s, worldProfit 0 payoff (buy g) ((k, g k), s, false) k = -(k + 2 : ℚ) := by
  obtain ⟨N, low⟩ := barrier_dominates g comp
  refine ⟨N, fun k hk => ?_⟩
  obtain ⟨s, seen⟩ := (lt_barrier_iff ..).mp (low k hk)
  exact ⟨s, by simp [profit, receipt, factor, seen]⟩

/-- The unrestricted choice `g = barrier` risks just one unit across
the entire run. The market resists every computable schedule. -/
theorem separation :
    IsLogicalInductorStream worlds payoff (schedules Claim) 0 ∧
    ExploitsStream worlds payoff 0 (buy barrier) ∧ buy barrier ∉ schedules Claim := by
  have risk (n : ℕ) (w : Outcome) : -1 ≤ worldProfit 0 payoff (buy barrier) w n := by
    obtain ⟨⟨k, x⟩, s, b⟩ := w
    rw [profit]
    split
    · next hit => exact limited _ hit.2.le
    norm_num
  have exploit : ExploitsStream worlds payoff 0 (buy barrier) :=
    ⟨⟨1, fun n w _ => risk n w⟩, gains barrier⟩
  exact ⟨Hidden.safe, exploit, fun comp => Hidden.safe _ comp exploit⟩

end LogicalEffectiveExamples
