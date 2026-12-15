import Rati.Physics.StreamClock
import Rati.Physics.StreamLabels

/-! Run with `lake env lean examples/StreamMemory.lean` after building the library. -/

open Rati.Physics Rati.Physics.Stream

namespace StreamExamples

def widths (e f : ℕ) := (List.range (horizon e f + 1)).map (profile e f)

#eval widths 0 1
#eval widths 2 2
#guard widths 0 1 = [1, 2, 3, 2]
#guard widths 0 2 = [1, 2, 3, 4, 3, 2]
#guard widths 2 2 = [1, 2, 3, 4, 4, 4, 3, 2]

-- Every physical record allowed by the separate-component model is covered.
example (e f : ℕ) (b : Bool) (o : Fin (horizon e f) → Report)
    (h : Trace.Possible (fun i => {i}) (fun _ => true) e f b o) :
    (counter e f).finish ((counter e f).state (List.ofFn o)) = b :=
  counter_exact e f b _ (by simp) ((possible_iff e f b o).mp h)

def pair (a b : Bool) : Log := [some a, some b]

-- The meaning of each reachable state after two out of three reports.
def responses (xs : Log) :=
  let r := counter 0 1
  let s := r.state xs
  (s.val, r.finish (r.step 2 s (some false)), r.finish (r.step 2 s (some true)))

#eval [pair false false, pair false true, pair true false, pair true true].map responses
#guard responses (pair false false) = (0, false, false)
#guard responses (pair false true) = (1, false, true)
#guard responses (pair true false) = (1, false, true)
#guard responses (pair true true) = (2, true, true)

-- Two exact readers with the same peak storage disagree about how to merge a gap.
example : (counter 1 1).dual.Exact 1 1 4 := Reader.dual_exact (counter_exact 1 1)
#guard (counter 1 1).state [none] = (counter 1 1).state [some false]
#guard (counter 1 1).dual.state [none] = (counter 1 1).dual.state [some true]

example {M : Type} (r : Reader M) (ok : r.Exact 1 1 4) :
    r.state [some true] ≠ r.state [some false] := by
  intro eq
  have h := overlap (x := [some true]) (y := [some false]) (e := 1) (f := 1) ok
    rfl (by decide) (by decide) (by decide) eq
  revert h
  decide

-- One bit at every isolated handoff. No way to update just that bit.
example (t : ℕ) : ∃ store : Log → Bool, ∃ read, AtCut 0 1 5 t store read :=
  one_bit_at_each_cut (by decide) t

example (r : Reader Bool) : ¬ r.Exact 0 1 5 := by
  intro ok
  have := three_needed (by decide) r ok
  simp at this

-- Two faults. At the shortest horizon (five), four states are necessary.
example {M : Type} [Fintype M] (r : Reader M) (ok : r.Exact 0 2 5) :
    4 ≤ Fintype.card M := peak_lower (e := 0) (f := 2) ok

-- With nine reports, three clocked states suffice at every later stopping time.
example : ((blocks 3).freeze 9).Lasting 0 2 9 :=
  Reader.freeze_lasting (blocks_exact 0 2)

example {M : Type} [Fintype M] (r : Reader M) (fixed : r.Stationary)
    (ok : r.Lasting 0 2 9) : 4 ≤ Fintype.card M := Reader.stationary_lower fixed ok

def walk {M : Type} (r : Reader M) (xs : Log) :=
  (List.range (xs.length + 1)).map fun t => r.state (xs.take t)

def slow : Log :=
  [true, true, false, true, false, true, true, true, true].map some

open Phase in
#guard walk (blocks 3) slow = [clean, clean, clean, clean, clean, missed, clean, clean, clean, won]
#eval walk (blocks 3) slow

-- Check every nine-bit input consistent with either value under two faults.
def passes (b : Bool) (o : Finset (Fin 9)) :=
  let xs := List.ofFn fun i => some (decide (i ∈ o))
  decide (2 < xs.count (some (!b))) || (blocks 3).finish ((blocks 3).state xs) == b

#guard ∀ b, ∀ o, passes b o = true

end StreamExamples
