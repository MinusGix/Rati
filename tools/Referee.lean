/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.RefereeCore
import Std.Data.HashMap

/-!
# The Referee of a Blind Test: the Command

It reads bets and says which claims are wrong. `Rati/Market/Experiment.lean` proves that the
judgement is fair. What this file reads and prints is not proved to be right.
-/

open Rati.Market.Monitor Rati.Market.Referee

def usage : String :=
"Usage: referee [BITS]     (reads bets from the standard input, BITS is 10 if it is left out)

A claim says that some settings cannot be told apart. In each round a coin picks one of them, and
somebody who sees only the outcome says how likely each of them is. Each line is one bet:

  CLAIM WEIGHTS STAKES PICK        for example:   colour 1,1,2 30,10,0 0

CLAIM is any name without spaces. WEIGHTS says how the coin was weighted, and STAKES how much was
staked on each setting, both as whole numbers. PICK is the setting that the coin picked, counted
from 0. The lines of one claim have to be in the right order.

A true claim is ever called wrong with a chance of at most 1 in 2^BITS, if the coin was fair to
its weights and the stakes were chosen before anybody told what the coin had picked."

structure Entry where
  won : Score := Score.one
  most : Int := 0
  rounds : Nat := 0
  wrongAt : Option Nat := none

def numbers (s : String) : Option (List Nat) := (s.splitOn ",").mapM (·.toNat?)

/-- Reads one line and plays one round. -/
def play (bits : Nat) (e : Entry) (coin stake : List Nat) (pick : Nat) : Except String Entry := do
  if hc : coin.length = stake.length then
    if hp : pick < coin.length then
      if coin[pick] = 0 then throw "the coin cannot pick a setting of weight 0"
      let r : Round coin.length :=
        { coin := ⟨coin.toArray, by simp⟩
          stake := ⟨stake.toArray, by simp [hc]⟩
          pick := ⟨pick, hp⟩ }
      let won := see e.won r
      let rounds := e.rounds + 1
      return { won, rounds, most := max e.most (won.gain Score.one)
               wrongAt := e.wrongAt <|> if wrong bits won then some rounds else none }
    else throw s!"PICK is {pick}, but there are only {coin.length} settings"
  else throw s!"there are {coin.length} weights and {stake.length} stakes"

def main (args : List String) : IO UInt32 := do
  let some bits := (match args with | [] => some 10 | [b] => b.toNat? | _ => none)
    | IO.eprintln usage; return 2
  let input ← IO.getStdin
  let mut table : Std.HashMap String Entry := ∅
  let mut order : Array String := #[]
  let mut n := 0
  repeat
    let line ← input.getLine
    if line.isEmpty then break
    n := n + 1
    let words := line.split Char.isWhitespace |>.toList.map (·.toString) |>.filter (· ≠ "")
    match words with
    | [] => continue
    | [name, coin, stake, pick] =>
      let some c := numbers coin | IO.eprintln s!"Line {n}: cannot read the weights."; return 2
      let some s := numbers stake | IO.eprintln s!"Line {n}: cannot read the stakes."; return 2
      let some p := pick.toNat? | IO.eprintln s!"Line {n}: cannot read PICK."; return 2
      unless table.contains name do order := order.push name
      match play bits (table.getD name {}) c s p with
      | .ok e => table := table.insert name e
      | .error m => IO.eprintln s!"Line {n}: {m}."; return 2
    | _ => IO.eprintln s!"Line {n}: there should be 4 words.\n\n{usage}"; return 2
  if order.isEmpty then IO.eprintln usage; return 2
  for name in order do
    let e := table.getD name {}
    let verdict := match e.wrongAt with
      | some t => s!"wrong, since round {t}"
      | none => "open"
    IO.println s!"{name}\t{e.rounds} rounds\tat most {e.most} bits\t{verdict}"
  return 0
