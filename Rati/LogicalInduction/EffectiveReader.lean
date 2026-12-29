/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderExistence

/-!
# Boolean observations of the current discount

At any history a reader may choose finitely many predicates of the
discount on a designated claim. The answers may redirect today's
entire portfolio. Conditional on the answers, the same continuous
expression language as in adaptive policies is available.
-/

namespace Rati.LogicalInduction.Universal.Effective

/-- The set of tests and the order functions may vary arbitrarily with
the day and the preceding price vectors. -/
structure Reader (ι Φ : Type*) where
  ask : (n : ℕ) → (Fin n → Φ → ℚ) → Finset ι
  orders : (n : ℕ) → (Fin n → Φ → ℚ) → Finset ι → DayStrategy Φ ℚ
  rank : ∀ n h b, (orders n h b).rank ≤ n

end Rati.LogicalInduction.Universal.Effective

namespace Rati.LogicalInduction.Universal.Effective.Reader

variable {ι Φ World : Type*} {test : ι → ℚ → Bool} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

/-- Record which of the selected tests returned true. -/
def pattern (test : ι → ℚ → Bool) (S : Finset ι) (d : ℚ) : Finset ι :=
  S.filter fun i => test i d

/-- Every finite set of questions has an answer pattern attained
densely throughout the open interval of discounts from zero to `c`. -/
def Thick (test : ι → ℚ → Bool) (c : ℚ) : Prop :=
  ∀ S : Finset ι, ∃ b : Finset ι, ∀ l u : ℚ, 0 < l → l < u → u < c →
    ∃ d : ℚ, l < d ∧ d < u ∧ pattern test S d = b

/-- One positive interval must work for every finite selection, while
the dense pattern may depend on the selection. -/
def Room (test : ι → ℚ → Bool) : Prop := ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ Thick test c

def choose (r : Reader ι Φ) (test : ι → ℚ → Bool) (claim : ℕ → Φ)
    (P : Market Φ ℚ) (n : ℕ) : DayStrategy Φ ℚ :=
  let h := fun i : Fin n => P i.val
  r.orders n h (pattern test (r.ask n h) (1 - P n (claim n)))

noncomputable def trade (r : Reader ι Φ) (test : ι → ℚ → Bool) (claim : ℕ → Φ)
    (P : Market Φ ℚ) : Trader Φ ℚ := fun n => (r.choose test claim P n).toPortfolio P

theorem trade_causal (r : Reader ι Φ) (test : ι → ℚ → Bool) (claim : ℕ → Φ) :
    IsCausal (r.trade test claim) := by
  intro P Q n pre
  have h : (fun i : Fin n => P i.val) = (fun i : Fin n => Q i.val) :=
    funext fun i => pre _ i.isLt.le
  have eq : r.choose test claim P n = r.choose test claim Q n := by
    simp only [choose, h, pre n le_rfl]
  unfold trade
  rw [eq]
  exact DayStrategy.toPortfolio_causal _ (fun i hi => pre i (hi.trans (r.rank n _ _)))

def ofPolicy (ι : Type*) (a : Adaptive.Policy Φ) : Reader ι Φ where
  ask _ _ := ∅
  orders n h _ := a.day n h
  rank n h _ := a.causal n h

@[simp] theorem ofPolicy_trade (a : Adaptive.Policy Φ) (test : ι → ℚ → Bool)
    (claim : ℕ → Φ) (P : Market Φ ℚ) :
    (ofPolicy ι a).trade test claim P = a.toTrader P := rfl

end Rati.LogicalInduction.Universal.Effective.Reader
