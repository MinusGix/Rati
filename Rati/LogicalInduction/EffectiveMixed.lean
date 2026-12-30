/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCalendar

/-!
# Two kinds of trading date

On some dates both readers may have fine information. Count the
overlap of just those dates. On each remaining date one may pin one
price so both firms' orders vary continuously across the permitted row.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Mixed

open Calendar Existence Adaptive Reader Finset

abbrev Team (h : ℕ → ℕ) := ℕ → Calendar.Menu h

noncomputable def book {h : ℕ → ℕ} (s : Bool) (m : Team h) (P : Prices) :=
  (Calendar.Menu.desk s m).trade P

noncomputable def total {h : ℕ → ℕ} (l r : Team h) (P : Prices) (n : ℕ) :=
  book false l P n + book true r P n

noncomputable def mean {h : ℕ → ℕ} (l r : Team h) (P : Prices) (n : ℕ) :=
  (start P (book false l P) n).mean + (start P (book true r P) n).mean

def UnitRow (V : Claim → ℚ) := ∀ j, 0 ≤ V j ∧ V j ≤ 1

/-- The choice at the given date is independent of the observed price
within the unit interval. No requirement on other dates. -/
def Blind {h : ℕ → ℕ} (r : Calendar.Menu h) (n : ℕ) : Prop :=
  ∀ hist x, 0 ≤ x → x ≤ 1 → (r.choose x).day n hist = (r.choose 0).day n hist

/-- Setting a price to one half makes the other menu stationary too. -/
def Simple {h : ℕ → ℕ} (l r : Team h) (n : ℕ) (pin : Bool) : Prop :=
  if pin then ∀ j, Blind (l j) n else ∀ j, Blind (r j) n

/-- Holding the indicated leg at a half permits all tests on the
complementary coordinates. -/
def Checks {h : ℕ → ℕ} (l r : Team h) (P : Prices) (n : ℕ)
    (pin : Bool) (ε : ℚ) : Prop :=
  ∀ z : Claim → ℚ, UnitRow z →
    mean l r P (n + 1) - mean l r P n ≤ ε +
      (value z (total l r P n) - z (leg pin n) * value (payout all) (total l r P n)) / 4

end Rati.LogicalInduction.Universal.Effective.Corner.Mixed
