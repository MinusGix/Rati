/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayBlock

/-!
# Passing a short position to another account

A sparse reference reader can buy a late claim on the opening day.
A second reference reader can sell then and trade that claim until
settlement. The second reader has a fixed personal horizon. The last
trades on this copy take place on its own day. The third reader only
trades the current copy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

open Existence Adaptive Reader Finset
open Relay (stake lot stake_pos lot_pos one_le_stake Step)

inductive Role | left | right | aux deriving DecidableEq, Repr

abbrev Amounts := Role → ℚ

/-- Number of internal sales needed to cover the largest repurchase. -/
def middle (k : ℕ) := (512 * (k + 1)) ^ 3 * (k + 1)

def length (k : ℕ) := middle k + 2

def factor (k i : ℕ) : ℚ :=
  if i = 0 then 1 else if i = middle k + 1 then stake k / lot k else lot k

def level (k : ℕ) (f : ℚ) (i : ℕ) := f / (4 * stake k) / Relay.ratio k ^ (length k - i - 1)

/-- Dimensionless quantities before applying the scale of each account.
The later-copy trade is split by sign on the first and final dates. -/
def assign (k i : ℕ) (x y : ℚ) : Amounts
  | .right => y
  | .left => if i = 0 then max 0 x else if i = middle k + 1 then min 0 x else 0
  | .aux => if i = 0 then min 0 x else if i = middle k + 1 then max 0 x else x

def mult (k i : ℕ) (s : Role) := if s = .right then 1 else factor k i

/-- The first discount in this record already includes the multiplier. -/
abbrev Tape := ℕ → Relay.Record

namespace Tape

def Valid (u : Tape) (k : ℕ) (f : ℚ) : Prop :=
  ∀ i < length k, Step k (level k f i) ((u i).discount false) ((u i).discount true)
    ((u i).quantity false) ((u i).quantity true)

def part (u : Tape) (k i : ℕ) (s : Role) :=
  assign k i ((u i).quantity false) ((u i).quantity true) s

def cash (u : Tape) (k i : ℕ) (s : Role) :=
  u.part k i s * (u i).discount (decide (s = .right))

def shares (u : Tape) (k i : ℕ) (s : Role) := mult k i s * u.part k i s

end Tape

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
