/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import MonitorSearch
import Rati.Market.ConditionCore

/-!
# The Monitor as a Command

Run `lake build monitor` and then `.lake/build/bin/monitor --help`.

`Rati/Market/MonitorCore.lean` does the counting, and `Rati/Market/Monitor.lean` proves that false
alarms are rare. `Rati/Market/ConditionCore.lean` checks the conditions that `MonitorSearch.lean`
finds, and `Rati/Market/Condition.lean` proves that it is seldom wrong. This file reads the input
and prints the result. Nothing is proved about it.
-/

open Rati.Market.Monitor

def usage : String := "Say when no idea on a list can be right throughout, and what explains the
data better. Find out which of the things that you know beforehand says when to believe which idea.

  monitor [--bits N] [--logs] [--trace FILE] [--rule FILE] [INPUT]

INPUT is a table (standard input if left out). The first line names the ideas. Each later line is
one round and holds the chance that each idea gave, beforehand, to what then happened. Columns are
separated by commas, tabs or blanks, and chances are written like 0.25 or 2.5e-1.

A column whose name begins with ? or # is a question, and not an idea. It holds something that was
known before the round. After ? this is any word without blanks. After # it is a number, and numbers
of about the same size count as the same answer. The monitor then looks for the questions that say
when to believe which idea. It cannot tell whether an answer was really known before the round.

A column whose name begins with @ says which rounds belong together, such as all runs of one job.
Rounds next to each other with the same word are one block. What happens in one block is often alike
for a reason that nobody wrote down. Then it counts for less than it seems, and luck in a few blocks
can look like a rule. With this column a question has to say more than where a block begins.

  --bits N      a false alarm has a chance of at most 1 in 2^N, however long the input is
                (default 10)
  --logs        the table holds natural logarithms of chances
  --trace FILE  write the share of each idea before each round, for the learner that explains most
  --rule FILE   write what to believe after all answers to the questions that were found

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
  let size : Int := whole.abs.toUInt64.toNat
  let e : Int := (if whole < 0 then -size else size) - 52
  -- The chance is `a * 2 ^ e`, and for `e < 0` this is `a * 5 ^ (-e) / 10 ^ (-e)`.
  return if e < 0 then (a * 5 ^ e.natAbs, e.natAbs) else (a * 2 ^ e.toNat, 0)

def fields (line : String) : List String :=
  let parts := line.split fun c => c == ',' || c.isWhitespace
  (parts.toList.map (·.toString)).filter (· ≠ "")

def readRow (n : Nat) (logs : Bool) (fs : List String) : Except String (Row n) := do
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
  else throw s!"expected {n} chances and found {xs.length}"

/-- The number `m * 10 ^ e` in the usual way of writing. -/
def showPower (m : Nat) (e : Int) : String :=
  if 0 ≤ e then toString (m * 10 ^ e.toNat) else "0." ++ "".pushn '0' (e.natAbs - 1) ++ toString m

/-- Numbers of about the same size count as the same answer: `1 to 2`, `2 to 5`, `5 to 10` and so
on. These steps do not depend on the data. -/
def sizeOf' (s : String) : Option String := do
  let (m, k) ← readDecimal s
  if m = 0 then return "0"
  let digits := toString m.natAbs
  let e : Int := digits.length - 1 - k
  let lead := (digits.toList.headD '1').toNat - '0'.toNat
  let (low, high) := if lead < 2 then (showPower 1 e, showPower 2 e)
    else if lead < 5 then (showPower 2 e, showPower 5 e) else (showPower 5 e, showPower 1 (e + 1))
  return if m < 0 then s!"-{high} to -{low}" else s!"{low} to {high}"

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

/-- How often a guide expects the belief to start afresh, at first. Always, or half of the time, and
so on. -/
def firsts : Vector Nat 5 := #v[2 ^ 20, 2 ^ 19, 2 ^ 17, 2 ^ 15, 2 ^ 12]

/-- Something that is known before each round. The answers are kept as numbers. -/
structure Question where
  name : String
  numeric : Bool
  /-- It only says where a block of rounds begins. All explanations may use this. -/
  isBlock : Bool := false
  names : Std.HashMap String Nat := ∅
  texts : Array String := #[]
  column : Array Nat := #[]
deriving Inhabited

def Question.push (q : Question) (answer : String) : Question :=
  let text := if q.numeric then (sizeOf' answer).getD answer else answer
  match q.names[text]? with
  | some k => { q with column := q.column.push k }
  | none => { q with
      names := q.names.insert text q.texts.size
      column := q.column.push q.texts.size
      texts := q.texts.push text }

/-- `a / b` for numbers of any size. -/
def ratio (a b : Nat) : Float :=
  let lead := fun (x : Nat) => (x / 2 ^ (x.log2 - 52)).toFloat
  let up := (a.log2 - 52 : Nat).toFloat - (b.log2 - 52 : Nat).toFloat
  lead a / lead b * (2 : Float) ^ up

def toData {n : Nat} (rows : Array (Row n)) : Search.Data where
  ideas := n
  rounds := rows.size
  odds := rows.foldl (init := .emptyWithCapacity (n * rows.size)) fun out row =>
    let most := row.chance.foldl max 1
    row.chance.foldl (fun out x => out.push (ratio x most)) out

/-- The best shares as numbers for the proved program. What it says is true for any table, but only
useful for the best one. -/
def toTable (n : Nat) (c : Search.Column) (answers : Array (List Nat)) (shares : FloatArray) :
    Std.HashMap (List Nat) (Vector Nat n) := Id.run do
  let mut out := ∅
  for a in c.answers, key in answers do
    unless out.contains key do
      out := out.insert key <| Vector.ofFn fun i =>
        (shares.get! (a * n + i.val) * 2 ^ (30 : Float)).toUInt64.toNat
  return out

/-- The bound for all fixed shares after the answers in `c`, if these are the best ones. -/
def bound {n : Nat} (rows : Array (Row n)) (c : Search.Column) (answers : Array (List Nat))
    (shares : FloatArray) : Score :=
  let table := toTable n c answers shares
  ceiling (fun key => table.getD key (Vector.ofFn fun _ => 0)) (answers.zip rows).toList

/-- What the proved program says about some questions after a number of rounds. -/
structure Verdict where
  /-- They matter. -/
  certain : Bool
  /-- They leave something out. -/
  incomplete : Bool

def judge {n q : Nat} (bits : Nat) (rows : Array (Row n)) (answers : Array (Vector Nat q))
    (base c : Condition q) (baseColumn column : Search.Column) : Verdict :=
  let data := toData rows
  let seen := answers.map c.look
  let run := fun (keys : Array (List Nat)) => firsts.map fun f => Task.spawn fun _ =>
    (keys.zip rows).foldl (fun (g : Guide n) x => g.step x.1 x.2) (Guide.start n f)
  let guides := run seen
  let plain := run (answers.map base.look)
  let state := Task.spawn fun _ => rows.foldl State.step (State.start n rates)
  let limit := fun c keys => Task.spawn fun _ => bound rows c keys (Search.bestShares data c)
  let fixed := limit baseColumn (answers.map base.look)
  let table := limit column seen
  let guides := guides.map Task.get
  { certain := matters bits c guides fixed.get state.get (plain.map Task.get)
    incomplete := outdone bits c guides table.get }

/-- The rule that was found: for each answer how often it was given, what was believed then, and how
often the belief started afresh. The answer that says most comes first: it was given often, and the
shares were far from their average then. -/
def rule {n : Nat} (data : Search.Data) (questions : Array Question) (f : Search.Found) :
    List (List String × Nat × Vector Float n × Float) := Id.run do
  let p : Search.Places := ⟨n, f.column.kinds⟩
  let m := Search.walk data f.column f.first true
  let mut rounds := Array.replicate p.kinds 0
  let mut seenAt := Array.replicate p.kinds 0
  for a in f.column.answers, t in [0:data.rounds] do
    rounds := rounds.modify a (· + 1)
    seenAt := seenAt.set! a t
  let share := fun a i => m.get! (p.sums + a * n + i) / rounds[a]!.toFloat
  let average := (Array.range n).map fun i =>
    (List.range p.kinds).foldl (fun x a => x + m.get! (p.sums + a * n + i)) 0 / data.rounds.toFloat
  let says := (Array.range p.kinds).map fun a => rounds[a]!.toFloat *
    (List.range n).foldl (fun x i => x + share a i * (share a i / average[i]!).log) 0
  let order := (List.range p.kinds).mergeSort fun a b => says[a]! ≥ says[b]!
  return order.map fun a =>
    let stay := m.get! (a * (n + 1) + n)
    let go := (List.range n).foldl (fun x i => x + m.get! (a * (n + 1) + i)) 0
    (f.questions.map fun j => let q := questions[j]!; q.texts[q.column[seenAt[a]!]!]!, rounds[a]!,
      Vector.ofFn fun i => share a i.val, go / (stay + go))

def percent (x : Float) : String :=
  show' (100 * x) (if (0 < x && x < 0.02) || (0.98 < x && x < 1) then 1 else 0) ++ "%"

/-- Looks for the questions that say when to believe which idea, and prints what it finds. -/
def findCondition {n : Nat} (bits : Nat) (names : Array String) (rows : Array (Row n))
    (questions : Array Question) (file : Option String) : IO Unit := do
  let q := questions.size
  let data := toData rows
  let guesses := firsts.toList.map fun f => f.toFloat / 2 ^ (20 : Float)
  let columns := questions.map fun q => (⟨q.column, q.texts.size⟩ : Search.Column)
  let known := (List.range q).filter fun j => questions[j]!.isBlock
  let base := (known.head?.map (columns[·]!)).getD (Search.nothing data)
  let before := Search.start data guesses known base
  let mut starts := Array.range rows.size
  if let j :: _ := known then
    starts := starts.filter fun t => questions[j]!.column[t]! = questions[j]!.column[0]!
    let gain := before.score - (Search.start data guesses).score
    IO.println s!"\nThe rounds come in {starts.size} blocks. Every explanation may use where a \
      block begins ({questions[j]!.name}).\nThis takes away {show' gain 0} bits of surprise."
    if q = 1 then return
  let mut next := Search.look data guesses columns starts before
  let wide := (questions.toList.map (·.name.length)).foldl max 8
  IO.println s!"\nWHICH CONDITION? Bits of surprise that each question takes away on its own. To \
    compare, the most\nthat it takes away when its answers are moved to {Search.moves} other times:"
  IO.println s!"  {pad wide "question"}  {pad 7 "answers"}  {pad 9 "bits"}  at other times"
  for x in next.1.take 30 do
    IO.println s!"  {pad wide questions[x.question]!.name}  {pad 7 (toString
      questions[x.question]!.texts.size)}  {pad 9 (show' x.gain 0)}  {show' x.astray 0}"
  if next.1.length > 30 then IO.println s!"  and {next.1.length - 30} more"
  let mut found := before
  let mut steps : List (Nat × Float) := []
  repeat
    let some x := next.1.head? | break
    -- It has to pay for the choice, and to beat every question at every wrong time.
    if x.gain ≤ (width q + 1).toFloat || x.gain ≤ next.2 then break
    let old := found.score
    found := Search.add data guesses columns found x.question
    steps := steps ++ [(x.question, found.score - old)]
    next := Search.look data guesses columns starts found
  if steps.isEmpty then
    IO.println "\nNone of them says more than it or another one does at other times. Either the \
      condition is not among\nthem, or it has not changed often enough to be recognized."
    if file.isSome then IO.println "So there is no rule to write."
    return
  let answers : Array (Vector Nat q) := Array.ofFn (n := rows.size) fun t =>
    Vector.ofFn fun j : Fin q => questions[j].column[t.val]!
  let chosen := fun (js : List Nat) =>
    (js.filterMap fun j => if h : j < q then some ⟨j, h⟩ else none : Condition q)
  -- The whole record, its first half, the first quarter and so on.
  let verdicts := (List.range 12).filterMap fun k =>
    let size := rows.size / 2 ^ k
    if size < 8 then none else some <| (size, Task.spawn fun _ =>
      let first := fun (c : Search.Column) => { c with answers := c.answers.take size }
      judge bits (rows.take size) (answers.take size) (chosen known) (chosen found.questions)
        (first base) (first found.column))
  let name := fun j => questions[j]!.name
  IO.println s!"\nFound: {", then ".intercalate <| steps.map fun (j, gain) =>
    s!"{name j} (+{show' gain 0} bits)"}."
  IO.println s!"Each one does more than any question does at any of the other times. If no \
    question were of use, this would\nhappen with a chance of 1 in {Search.moves + 1}."
  let some (_, all) := verdicts.head? | return
  let it := if steps.length = 1 then "this question" else "these questions"
  let others := if known.isEmpty then "any learner\nwithout questions. " else
    "any learner\nthat knows only where a block begins.\n"
  if all.get.certain then
    let first := ((verdicts.takeWhile fun x => x.2.get.certain).getLast?.map (·.1)).getD rows.size
    IO.println s!"CERTAIN: with {it} one can explain the data better than with any fixed shares \
      and {others}If one of those were right, this would ever happen, for \
      any choice of questions, with\na chance of at most 1 in 2^{bits}. The first {first} rounds \
      are enough to say so."
  else
    IO.println s!"But this is only a hint, and not certain at {bits} bits. An explanation without \
      {it} may still be right."
  -- The search counts from somebody who always knows which idea gives the highest chance.
  let least := rows.foldl (fun x row => x - (ratio (row.chance.foldl max 1) row.den).log2) 0
  let perRound := fun (x : Float) => show' ((least - x) / rows.size.toFloat)
  IO.println s!"Surprise in bits per round: {perRound found.score} instead of \
    {perRound before.score}. If one always knew which idea is best, it would be {perRound 0}."
  let first := Search.add data guesses columns before (steps.head?.map (·.1)).get!
  let lines : List (List String × Nat × Vector Float n × Float) := rule data questions first
  let shown := lines.take 12
  let what := ", ".intercalate (first.questions.map name)
  let wide := (shown.map fun x => (", ".intercalate x.1).length).foldl max what.length
  let columnsOf := fun (xs : List String) => "  ".intercalate <|
    (names.toList.zip xs).map fun (a, x) => pad (max 5 a.length) x
  IO.println s!"\nWhat to believe after each answer to the first question, and how often to forget \
    what one believed:\n  {pad wide what}  rounds   {columnsOf names.toList}  forget"
  for (answer, count, shares, afresh) in shown do
    IO.println s!"  {pad wide (", ".intercalate answer)}  {pad 7 (toString count)}  \
      {columnsOf (shares.toList.map percent)}  {percent afresh}"
  if lines.length > 12 then IO.println s!"  and {lines.length - 12} more answers"
  if all.get.incomplete then
    IO.println s!"\nSOMETHING ELSE IS MISSING, and it lasts. Even if one knew what is best to \
      believe after each answer,\nit would help to remember what was right before. No question \
      asks for the reason."
  else
    IO.println s!"\nIt is open whether something else is missing. Perhaps one should always \
      believe the same after the same\nanswers. There are {found.column.kinds} different ones."
  if let some f := file then
    let lines : List (List String × Nat × Vector Float n × Float) := rule data questions found
    let h ← IO.FS.Handle.mk f .write
    h.putStrLn <| ",".intercalate <|
      found.questions.map name ++ ["rounds"] ++ names.toList ++ ["forget"]
    for (answer, count, shares, afresh) in lines do
      h.putStrLn (",".intercalate (answer ++ [toString count] ++
        shares.toList.map (show' · 4) ++ [show' afresh 4]))
    IO.println s!"The whole rule, for all answers to {it}, is in {f}."

/-- The surprise that is left at least, if `x` is an upper bound for the chance of everything. -/
def Rati.Market.Monitor.Score.leastBits (x : Score) : Float := Score.bits { x with lo := x.hi }

/-- What the monitor says about the ideas. -/
def report {n : Nat} (bits : Nat) (names : Array String) (rows : Array (Row n)) (s : State n 12)
    (alarm : Option Nat) : IO Unit := do
  let rounds := rows.size
  let data := toData rows
  let alone := Search.nothing data
  let mixed := Search.bestShares data alone
  let fixed := bound rows alone (rows.map fun _ => []) mixed
  let perRound := fun (x : Float) => show' (x / rounds.toFloat)
  let wide := (names.toList.map String.length).foldl max 26
  IO.println s!"{rounds} rounds. Surprise in bits per round:"
  for h : i in [0:n] do
    IO.println s!"  {pad wide names[i]!}  {perRound (s.ideas[i]'h.2.1).bits}"
  IO.println s!"  {pad wide "best fixed shares"}  {perRound fixed.leastBits}  (in hindsight: \
    {", ".intercalate <| (List.range n).map fun i => s!"{names[i]!} {percent (mixed.get! i)}"})"
  for h : j in [0:12] do
    let l := s.learners[j]'h.2.1
    IO.println s!"  {pad wide (rateName l.rate)}  {perRound l.score.bits}"
  let some i := best (List.finRange n) fun i => s.ideas[i].bits | return
  let some j := best (List.finRange 12) fun j => s.learners[j].score.bits | return
  let l := s.learners[j]
  let ahead := fixed.leastBits - l.score.bits
  IO.println ""
  match alarm with
  | none =>
    IO.println s!"No alarm at {bits} bits. One of these ideas may be right throughout. This does \
      not show that it is:\nwhat none of them can see stays hidden."
  | some t =>
    IO.println s!"ALARM in round {t}: none of these ideas is right throughout.\nIf one of them \
      were, this would ever happen with a chance of at most 1 in 2^{bits}."
    let single := s.ideas[i].bits
    if ahead < 0 then
      IO.println s!"Best explanation: all of them at once. With the best fixed shares they beat \
        the best single idea, {names[i.val]!},\nby {show' (single - fixed.leastBits) 0} bits. None \
        of the learners that switch does better."
    else
      let lasts := 1 / (l.rate.toFloat / 2 ^ (20 : Float) * (1 - 1 / n.toFloat))
      IO.println s!"Best explanation: believe one of them at a time, and switch. This beats the \
        best single idea, {names[i.val]!}, by {show' (single - l.score.bits) 0} bits."
      if s.refutesFixed bits fixed then
        IO.println s!"It also beats all of them at once with any fixed shares by {show' ahead 0} \
          bits, so this is refuted, too.\nA condition is missing that says when to believe which. \
          It seems to last for about {show' lasts 0} rounds."
      else
        IO.println s!"It is only {show' ahead 1} bits ahead of the best fixed shares. So it is \
          open whether a condition is missing,\nor whether they are right all at once."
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

def main (args : List String) : IO UInt32 := do
  let mut bits := 10
  let mut logs := false
  let mut trace : Option String := none
  let mut ruleFile : Option String := none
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
    | "--rule" :: f :: r => ruleFile := some f; rest := r
    | f :: r =>
      if f.startsWith "-" || input.isSome then IO.eprintln s!"cannot use {f}\n\n{usage}"; return 2
      input := some f; rest := r
  let stream ← match input with
    | some f => do
      unless ← System.FilePath.pathExists f do IO.eprintln s!"there is no file {f}"; return 2
      pure (IO.FS.Stream.ofHandle (← IO.FS.Handle.mk f .read))
    | none => IO.getStdin
  let header := fields (← stream.getLine)
  let isQuestion := fun (x : String) => x.startsWith "?" || x.startsWith "#" || x.startsWith "@"
  if (header.filter (·.startsWith "@")).length > 1 then
    IO.eprintln "only one column can say which rounds belong together"; return 2
  let asks := header.map isQuestion
  let names := (header.filter fun x => !isQuestion x).toArray
  let questions : Array Question := (header.filter isQuestion).toArray.map fun x =>
    { name := (if x.startsWith "@" then "new_" else "") ++ (x.drop 1).toString
      numeric := x.startsWith "#"
      isBlock := x.startsWith "@" }
  let n := names.size
  if n < 2 then IO.eprintln "the first line has to name at least two ideas"; return 2
  let mut s : State n 12 := State.start n rates
  let mut rounds := 0
  let mut alarm : Option Nat := none
  let mut shares : Array (Vector (Vector Nat n) 12) := #[]
  let mut rows : Array (Row n) := #[]
  let mut answers : Array (Array String) := #[]
  repeat
    let line ← stream.getLine
    if line.isEmpty then break
    let fs := fields line
    if fs.isEmpty then continue
    if fs.length ≠ header.length then
      IO.eprintln s!"round {rounds + 1}: expected {header.length} columns and found {fs.length}"
      return 2
    let marked := fs.zip asks
    match readRow n logs ((marked.filter fun x => !x.2).map (·.1)) with
    | .error e => IO.eprintln s!"round {rounds + 1}: {e}"; return 2
    | .ok row =>
      if trace.isSome then shares := shares.push (s.learners.map (·.weights))
      s := s.step row
      rounds := rounds + 1
      if alarm.isNone && s.alarm bits then alarm := some rounds
      rows := rows.push row
      unless questions.isEmpty do
        answers := answers.push ((marked.filter (·.2)).map (·.1)).toArray
  if rounds = 0 then IO.eprintln "there are no rounds"; return 2
  report bits names rows s alarm
  unless questions.isEmpty do 
    let asked := questions.mapIdx fun j q =>
      if !q.isBlock then answers.foldl (·.push ·[j]!) q else
      (answers.foldl (init := (q, none)) fun (q, last) row =>
        (q.push (if last == some row[j]! then "no" else "yes"), some row[j]!)).1
    findCondition bits names rows asked ruleFile
  if let some f := trace then
    let some j := best (List.finRange 12) fun j => s.learners[j].score.bits | return 2
    let h ← IO.FS.Handle.mk f .write
    h.putStrLn ("round," ++ ",".intercalate names.toList)
    for h' : t in [0:shares.size] do
      let v := (shares[t]'h'.2.1)[j]
      let all := (total v).toFloat
      h.putStrLn (toString (t + 1) ++ "," ++ ",".intercalate
        ((List.finRange n).map fun i => show' (v[i].toFloat / all) 4))
    IO.println s!"\nThe shares before each round are in {f}."
  return if alarm.isSome then 1 else 0
