/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MonitorCore

/-!
# The Referee of a Blind Test: the Program

Somebody claims that some settings cannot be told apart. So a coin picks one of them, and somebody
else, who sees only what came out, says how likely each of them is. The referee needs to know three
things about each round: the weights of the coin, the stakes, and what the coin picked. It does not
need to know what the settings are, what came out, or how the stakes were found.

`Experiment.lean` proves that a true claim is seldom called wrong. All numbers are integers, and
every rounding works in favour of the claim. This file does not import Mathlib.
-/

namespace Rati.Market.Referee

open Monitor

/-- One round. The coin picks the setting `i` with the chance `coin[i] / total coin`, and `stake[i]`
is staked on it. Settings that the claim does not compare have the weight `0` in both. -/
structure Round (n : Nat) where
  coin : Vector Nat n
  stake : Vector Nat n
  pick : Fin n

/-- What has been won so far, after one more round. If nothing was staked, nothing happens. -/
def see {n : Nat} (won : Score) (r : Round n) : Score :=
  let den := total r.stake * r.coin[r.pick]
  if den = 0 then won else won.mul (r.stake[r.pick] * total r.coin) den

/-- **The Verdict**: so much was won that the claim is wrong. -/
def wrong (bits : Nat) (won : Score) : Bool := won.beats bits Score.one

end Rati.Market.Referee
