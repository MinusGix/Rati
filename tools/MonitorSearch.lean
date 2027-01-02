/-
Copyright (c) 2027 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Std.Data.HashMap

/-!
# A Search for the Missing Condition

Which columns say when to believe which idea? This search is fast and uses floating point numbers.
Nothing is proved about it, and nothing has to be: whatever it finds is checked by
`Rati/Market/ConditionCore.lean`, which charges for the choice.

It also asks whether a column would do as well at other times. A column that changes slowly can look
useful only because the data change slowly, too. So the search is repeated with all columns moved to
other times.
-/

namespace Search

/-- How likely each idea made each round, compared with the best idea in this round. -/
structure Data where
  ideas : Nat
  rounds : Nat
  odds : FloatArray

/-- The answers to a question, or to several ones, as numbers below `kinds`. -/
structure Column where
  answers : Array Nat
  kinds : Nat
deriving Inhabited

def nothing (d : Data) : Column := ⟨Array.replicate d.rounds 0, 1⟩

/-- Where the numbers of a walk are kept. One array holds them all, so that nothing is copied. For
each answer there are the counts of `Guide` in `ConditionCore.lean`, `go` for each idea and then
`stay`. -/
structure Places where
  ideas : Nat
  kinds : Nat

namespace Places
variable (p : Places)
def belief : Nat := p.kinds * (p.ideas + 1)
def going : Nat := p.belief + p.ideas
def score : Nat := p.going + p.ideas
def got : Nat := p.score + 1
def stayed : Nat := p.score + 2
def all : Nat := p.score + 3
/-- The shares of all ideas, added up over the rounds with each answer. -/
def sums : Nat := p.score + 4
end Places

@[inline] def plus (m : FloatArray) (i : Nat) (x : Float) : FloatArray := m.set! i (m.get! i + x)

/-- The same as `Guide` in `ConditionCore.lean`, in floating point. -/
def walk (d : Data) (c : Column) (first : Float) (watch : Bool := false) : FloatArray := Id.run do
  let n := d.ideas
  let p : Places := ⟨n, c.kinds⟩
  let even := 1 / n.toFloat
  let (belief, going, score, got, stayed, all, sums) :=
    (p.belief, p.going, p.score, p.got, p.stayed, p.all, p.sums)
  let mut m := FloatArray.mk (Array.replicate (sums + if watch then c.kinds * n else 0) 0)
  for a in [0:c.kinds] do
    for i in [0:n] do m := m.set! (a * (n + 1) + i) (2 * first * even)
    m := m.set! (a * (n + 1) + n) (2 * (1 - first))
  for i in [0:n] do m := m.set! (belief + i) even
  for t in [0:d.rounds] do
    let a := c.answers[t]!
    let row := a * (n + 1)
    m := m.set! all (m.get! (row + n))
    m := m.set! got 0
    m := m.set! stayed 0
    for i in [0:n] do m := plus m all (m.get! (row + i))
    if watch then
      for i in [0:n] do
        m := plus m (sums + a * n + i)
          ((m.get! (row + i) + m.get! (row + n) * m.get! (belief + i)) / m.get! all)
    for i in [0:n] do
      let x := d.odds.get! (t * n + i)
      let go := m.get! (row + i) * x
      let old := m.get! (row + n) * m.get! (belief + i) * x
      m := m.set! (going + i) go
      m := m.set! (belief + i) (go + old)
      m := plus m stayed old
      m := plus m got (go + old)
    m := plus m score (m.get! got / m.get! all).log2
    for i in [0:n] do
      m := m.set! (belief + i) (m.get! (belief + i) / m.get! got)
      m := plus m (row + i) (m.get! (going + i) / m.get! got)
    m := plus m (row + n) (m.get! stayed / m.get! got)
  return m

/-- The score in bits. -/
def scoreOf (d : Data) (c : Column) (first : Float) : Float :=
  (walk d c first).get! (Places.score ⟨d.ideas, c.kinds⟩)

/-- The best of the given first guesses, with its score. -/
def explain (d : Data) (firsts : List Float) (c : Column) : Float × Float :=
  (firsts.map fun f => (scoreOf d c f, f)).foldl (fun a b => if a.1 < b.1 then b else a) (-1 / 0, 1)

/-- The best shares to believe in after each answer, if they are always the same. They are improved
step by step until no others could save more than half a bit. -/
def bestShares (d : Data) (c : Column) : FloatArray := Id.run do
  let n := d.ideas
  let mut shares := FloatArray.mk (Array.replicate (c.kinds * n) (1 / n.toFloat))
  let mut rounds := FloatArray.mk (Array.replicate c.kinds 0)
  for a in c.answers do rounds := plus rounds a 1
  for _ in [0:100] do
    -- The last place holds the chance of the round.
    let mut sums := FloatArray.mk (Array.replicate (c.kinds * n + 1) 0)
    for t in [0:d.rounds] do
      let row := c.answers[t]! * n
      sums := sums.set! (c.kinds * n) 0
      for i in [0:n] do
        sums := plus sums (c.kinds * n) (shares.get! (row + i) * d.odds.get! (t * n + i))
      for i in [0:n] do
        sums := plus sums (row + i) (d.odds.get! (t * n + i) / sums.get! (c.kinds * n))
    let mut left : Float := 0
    for a in [0:c.kinds] do
      if rounds.get! a = 0 then continue
      let mut most : Float := 1
      let mut all : Float := 0
      for i in [0:n] do
        let better := sums.get! (a * n + i) / rounds.get! a
        most := max most better
        let x := max 1e-12 (shares.get! (a * n + i) * better ^ (1.7 : Float))
        shares := shares.set! (a * n + i) x
        all := all + x
      for i in [0:n] do shares := shares.set! (a * n + i) (shares.get! (a * n + i) / all)
      left := left + rounds.get! a * most.log2
    if left < 0.5 then break
  return shares

/-- Both questions at once. -/
def both (a b : Column) : Column := Id.run do
  if a.kinds = 1 then return b
  let pairs := a.kinds * b.kinds
  let mut out := Array.emptyWithCapacity a.answers.size
  let mut count := 0
  if pairs ≤ 2 ^ 22 then
    -- `0` is for pairs that have not come yet.
    let mut names := Array.replicate pairs 0
    for t in [0:a.answers.size] do
      let pair := a.answers[t]! * b.kinds + b.answers[t]!
      if names[pair]! = 0 then
        count := count + 1
        names := names.set! pair count
      out := out.push (names[pair]! - 1)
  else
    let mut names : Std.HashMap Nat Nat := ∅
    for t in [0:a.answers.size] do
      let pair := a.answers[t]! * b.kinds + b.answers[t]!
      unless names.contains pair do
        names := names.insert pair count
        count := count + 1
      out := out.push (names.getD pair 0)
  return ⟨out, count⟩

/-- For each round, the round whose answers it gets if everything moves by `by'` blocks. Rounds that
belong together move together, and `starts` says where each block begins. If a block gets the
answers of a shorter one, they are repeated. -/
def source (starts : Array Nat) (rounds by' : Nat) : Array Nat := Id.run do
  let size := starts.size
  let stop := fun b => if b + 1 < size then starts[b + 1]! else rounds
  let mut out := Array.emptyWithCapacity rounds
  for b in [0:size] do
    let other := (b + by') % size
    let long := stop other - starts[other]!
    for place in [0:stop b - starts[b]!] do
      out := out.push (starts[other]! + place % long)
  return out

/-- The same column at the wrong times. -/
def moved (c : Column) (source : Array Nat) : Column :=
  { c with answers := source.map fun t => c.answers[t]! }

/-- To how many other times the columns are moved. -/
def moves : Nat := 19

/-- What one more question adds. -/
structure Step where
  question : Nat
  /-- Bits of surprise that it takes away. -/
  gain : Float
  /-- The most that it takes away at any of the wrong times. -/
  astray : Float
deriving Inhabited

structure Found where
  questions : List Nat
  column : Column
  score : Float
  first : Float

/-- Every question on its own, after those in `f`, with the best one first. The last number is the
most that any question takes away at any of the wrong times. The right times are treated in exactly
the same way as the wrong ones. The questions in `f` stay where they are. -/
def look (d : Data) (firsts : List Float) (columns : Array Column) (starts : Array Nat)
    (f : Found) : List Step × Float :=
  let sources := (List.range moves).map fun k =>
    Task.spawn fun _ => source starts d.rounds ((k + 1) * starts.size / (moves + 1))
  let gain := fun (c : Column) => (explain d firsts (both f.column c)).1 - f.score
  let tasks := ((List.range columns.size).filter fun j => !f.questions.contains j).map fun j =>
    let c := columns[j]!
    (j, Task.spawn fun _ => gain c, sources.map fun s =>
      Task.spawn fun _ => gain (moved c s.get))
  let steps := tasks.map fun (j, right, wrong) =>
    { question := j
      gain := right.get
      astray := wrong.foldl (fun a b => max a b.get) (-1 / 0) : Step }
  (steps.mergeSort fun a b => a.gain ≥ b.gain, steps.foldl (fun a s => max a s.astray) (-1 / 0))

def add (d : Data) (firsts : List Float) (columns : Array Column) (f : Found) (j : Nat) : Found :=
  let c := both f.column columns[j]!
  let (score, first) := explain d firsts c
  ⟨f.questions ++ [j], c, score, first⟩

/-- Before the search: only the answers that are given. -/
def start (d : Data) (firsts : List Float) (known : List Nat := [])
    (c : Column := nothing d) : Found :=
  let (score, first) := explain d firsts c
  ⟨known, c, score, first⟩

end Search
