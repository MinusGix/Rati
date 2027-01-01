/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Market.MonitorCore

/-!
# The Monitor as a Command

Run `lake build monitor` and then `.lake/build/bin/monitor --help`.

`Rati/Market/MonitorCore.lean` does the counting, and `Rati/Market/Monitor.lean` proves that false
alarms are rare. This file reads the input and prints the result. Nothing is proved about it.
-/

open Rati.Market.Monitor

def usage : String := "Say when no idea on a list can be right throughout, and what explains the
data better.

  monitor [--bits N] [--logs] [--trace FILE] [INPUT]

INPUT is a table (standard input if left out). The first line names the ideas. Each later line is
one round and holds the chance that each idea gave, beforehand, to what then happened. Columns are
separated by commas, tabs or blanks, and chances are written like 0.25 or 2.5e-1.

  --bits N      a false alarm has a chance of at most 1 in 2^N, however long the input is
                (default 10)
  --logs        the table holds natural logarithms of chances
  --trace FILE  write the share of each idea before each round, for the learner that explains most

The exit code is 0 without an alarm, 1 with an alarm and 2 if the input cannot be read."

/-- All shares are handed out again (the average of all ideas), or a half of them, a quarter, and so
on. -/
def rates : Vector Nat 12 := Vector.ofFn fun j => 2 ^ 20 / 2 ^ j.val

/-- Reads a decimal number exactly, as `m / 10 ^ k`. -/
def readDecimal (s : String) : Option (Int × Nat) := do
  let parts := s.toLower.splitOn "e"
  let e ← match parts with
    | [_] => some 0
    | [_, e] => (if e.startsWith "+" then (e.drop 1).toString else e).toInt?
    | _ => none
  let body ← parts.head?
  let neg := body.startsWith "-"
  let body := if neg || body.startsWith "+" then (body.drop 1).toString else body
  let (whole, frac) ← match body.splitOn "." with
    | [a] => some (a, "")
    | [a, b] => some (a, b)
    | _ => none
  let digits := whole ++ frac
  guard (digits ≠ "" && digits.all Char.isDigit)
  let m : Int := digits.toNat!
  let m := if neg then -m else m
  let k : Int := frac.length - e
  return if k < 0 then (m * 10 ^ k.natAbs, 0) else (m, k.toNat)

/-- Reads the natural logarithm of a chance. The mantissa is rounded to 53 binary digits, and very
small chances do not become `0`. -/
def readLog (s : String) : Option (Int × Nat) := do
  let (m, k) ← readDecimal s
  let y := Float.ofInt m / Float.ofScientific 1 false k / Float.log 2
  let whole := y.floor
  let a : Nat := ((2 : Float) ^ (y - whole) * 2 ^ (52 : Float)).toUInt64.toNat
  let e : Int := (if whole < 0 then -(whole.abs.toUInt64.toNat : Int) else whole.toUInt64.toNat) - 52
  -- The chance is `a * 2 ^ e`, and for `e < 0` this is `a * 5 ^ (-e) / 10 ^ (-e)`.
  return if e < 0 then (a * 5 ^ e.natAbs, e.natAbs) else (a * 2 ^ e.toNat, 0)

def fields (line : String) : List String :=
  let parts := line.split fun c => c == ',' || c.isWhitespace
  (parts.toList.map (·.toString)).filter (· ≠ "")

def readRow (n : Nat) (logs : Bool) (line : String) : Except String (Row n) := do
  let fs := fields line
  let xs ← fs.mapM fun f => match (if logs then readLog f else readDecimal f) with
    | some x => pure x
    | none => throw s!"cannot read the number {f}"
  if h : xs.toArray.size = n then
    let k := xs.foldl (fun k x => max k x.2) 0
    let v : Vector Nat n := (Vector.mk xs.toArray h).map fun x => (x.1 * 10 ^ (k - x.2)).toNat
    for (x, f) in xs.zip fs do
      if x.1 ≤ 0 then throw s!"a chance of {f} is not positive. An idea that gives the chance 0 \
        to something that happens is refuted without any statistics. Mix it with a small floor."
      if x.1 > 10 ^ x.2 then throw s!"a chance of {f} is more than 1"
    return ⟨v, 10 ^ k⟩
  else throw s!"expected {n} numbers and found {xs.length}"

/-- A decimal with a few digits. -/
def show' (x : Float) (digits : Nat := 3) : String :=
  let p := (10 : Float) ^ digits.toFloat
  let y := (x.abs * p).round.toUInt64.toNat
  let frac := toString (y % 10 ^ digits)
  (if x < 0 && y ≠ 0 then "-" else "") ++ toString (y / 10 ^ digits) ++
    (if digits = 0 then "" else "." ++ "".pushn '0' (digits - frac.length) ++ frac)

/-- The surprise at everything so far, in bits. For display only. -/
def Rati.Market.Monitor.Score.bits (x : Score) : Float :=
  let l := x.lo.log2
  let lead := if l ≤ 52 then x.lo.toFloat else (x.lo / 2 ^ (l - 52)).toFloat
  x.scale.toFloat - (lead.log2 + (l - min l 52).toFloat)

def rateName (rate : Nat) : String :=
  if rate = 2 ^ 20 then "average of all ideas" else s!"forgets 1/{2 ^ 20 / rate} per round"

def pad (k : Nat) (s : String) : String := s ++ "".pushn ' ' (k - s.length)

def best {α : Type} (xs : List α) (f : α → Float) : Option α :=
  xs.foldl (fun b x => match b with
    | none => some x
    | some y => if f x < f y then some x else b) none

def main (args : List String) : IO UInt32 := do
  let mut bits := 10
  let mut logs := false
  let mut trace : Option String := none
  let mut input : Option String := none
  let mut rest := args
  repeat
    match rest with
    | [] => break
    | "--help" :: _ | "-h" :: _ => IO.println usage; return 0
    | "--logs" :: r => logs := true; rest := r
    | "--bits" :: b :: r =>
      match b.toNat? with
      | some b => bits := b; rest := r
      | none => IO.eprintln s!"--bits needs a number, not {b}"; return 2
    | "--trace" :: f :: r => trace := some f; rest := r
    | f :: r =>
      if f.startsWith "-" || input.isSome then IO.eprintln s!"cannot use {f}\n\n{usage}"; return 2
      input := some f; rest := r
  let stream ← match input with
    | some f => do
      unless ← System.FilePath.pathExists f do IO.eprintln s!"there is no file {f}"; return 2
      pure (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk f .read))
    | none => IO.getStdin
  let names := (fields (← stream.getLine)).toArray
  let n := names.size
  if n < 2 then IO.eprintln "the first line has to name at least two ideas"; return 2
  let mut s : State n 12 := State.start n rates
  let mut rounds := 0
  let mut alarm : Option Nat := none
  let mut shares : Array (Vector (Vector Nat n) 12) := #[]
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    if (fields line).isEmpty then continue
    match readRow n logs line with
    | .error e => IO.eprintln s!"round {rounds + 1}: {e}"; return 2
    | .ok row =>
      if trace.isSome then shares := shares.push (s.learners.map (·.weights))
      s := s.step row
      rounds := rounds + 1
      if alarm.isNone && s.alarm bits then alarm := some rounds
  if rounds = 0 then IO.eprintln "there are no rounds"; return 2
  let perRound := fun (x : Score) => x.bits / rounds.toFloat
  let wide := (names.toList.map String.length).foldl max 26
  IO.println s!"{rounds} rounds. Surprise in bits per round:"
  for h : i in [0:n] do
    IO.println s!"  {pad wide names[i]!}  {show' (perRound (s.ideas[i]'h.2.1))}"
  for h : j in [0:12] do
    let l := s.learners[j]'h.2.1
    IO.println s!"  {pad wide (rateName l.rate)}  {show' (perRound l.score)}"
  let some i := best (List.finRange n) fun i => s.ideas[i].bits | return 2
  let some j := best (List.finRange 12) fun j => s.learners[j].score.bits | return 2
  let l := s.learners[j]
  let ahead := (s.ideas[i].bits - l.score.bits)
  IO.println ""
  match alarm with
  | none =>
    IO.println s!"No alarm at {bits} bits. One of these ideas may be right throughout. This does \
      not show that it is:\nwhat none of them can see stays hidden."
  | some t =>
    IO.println s!"ALARM in round {t}: none of these ideas is right throughout.\nIf one of them \
      were, this would ever happen with a chance of at most 1 in 2^{bits}."
    let even := s.learners[(0 : Fin 12)].score
    if j = 0 then
      IO.println s!"Best explanation: all of them at once. Their average beats the best single \
        idea, {names[i.val]!}, by {show' ahead 0} bits.\nNone of the learners that switch \
        does better."
    else
      let lasts := 1 / (l.rate.toFloat / 2 ^ (20 : Float) * (1 - 1 / n.toFloat))
      IO.println s!"Best explanation: believe one of them at a time, and switch. This beats the \
        best single idea, {names[i.val]!}, by {show' ahead 0} bits."
      if s.refutesLearner bits 0 then
        IO.println s!"It also beats the average of all by {show' (even.bits - l.score.bits) 0} \
          bits, so \"all of them at once\" is refuted, too.\nA condition is missing that says \
          when to believe which. It seems to last for about {show' lasts 0} rounds."
      else
        IO.println s!"It is only {show' (even.bits - l.score.bits) 1} bits ahead of the average of \
          all. So it is open whether a condition is missing,\nor whether they are right all at \
          once."
    -- A learner that forgets much never gives a share of 19/20, so the count needs a slower one.
    let slow := (List.finRange 12).filter fun j => s.learners[j].rate ≤ 2 ^ 20 / 64
    if let some k := best slow fun k => s.learners[k].score.bits then
      let l := s.learners[k]
      let rate := l.rate.toFloat / 2 ^ (20 : Float)
      let most := (rate * n.toFloat / (4 * (1 - rate)) * rounds.toFloat + 1 / 19) / (19 - 1 / 19)
      IO.println s!"How often the learner that {rateName l.rate} gave up an idea (from a share of \
        95% to 5%):"
      for i in List.finRange n do
        let count := l.turns[i].1
        let chance := count.toFloat * (19 : Float).log2 + rounds.toFloat * (1 - rate).log2
        let rare := if chance < 1 then "." else
          s!",\n  {pad wide ""}  and so many with a chance of at most 1 in \
            2^{show' chance.floor 0}."
        IO.println <| s!"  {pad wide names[i.val]!}  {count} times. If it were right throughout, \
          one should expect at most {show' most 1}" ++ rare
  if let some f := trace then
    let h ← IO.FS.Handle.mk f .write
    h.putStrLn ("round," ++ ",".intercalate names.toList)
    for h' : t in [0:shares.size] do
      let v := (shares[t]'h'.2.1)[j]
      let all := (total v).toFloat
      h.putStrLn (toString (t + 1) ++ "," ++ ",".intercalate
        ((List.finRange n).map fun i => show' (v[i].toFloat / all) 4))
    IO.println s!"\nThe shares before each round are in {f}."
  return if alarm.isSome then 1 else 0
