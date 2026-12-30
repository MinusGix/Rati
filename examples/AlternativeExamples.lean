import examples.AlternativeCore

/-!
Source-independent checks for definition retrieval. No Mathlib workloads.
Build with `lake build examples.AlternativeExamples`.
-/

open Lean Elab

namespace AlternativeExamples

def bump (x : Nat) := x + 1
def twice (x : Nat) := x + x
def tag (x : Nat) := x > 0
def «with space» (x : Nat) := x + 3
private def hidden (x : Nat) := x + 2
unsafe def unchecked (x : Nat) := x

structure Box where
  val : Nat

instance box : Inhabited Box := ⟨⟨0⟩⟩

def left := ∀ n, tag n → bump (twice n) = twice (bump n)
def right := ∀ n : Nat, Nat.succ n = bump n
def iffRule := ∀ n, tag (twice n) ↔ n = 0
def weak := ∀ n : Nat, n ≤ twice n
def privateHead := ∀ n : Nat, hidden (twice n) = bump n
def projection := ∀ x : Box, x.val = bump 0
def escaped := ∀ n : Nat, «with space» n = twice n

run_cmd do
  let env ← getEnv
  for (rule, expected) in [
      (``left, some ``bump), (``right, none), (``iffRule, some ``tag),
      (``weak, some ``twice), (``privateHead, some ``twice),
      (``projection, none), (``escaped, some ``«with space»)] do
    let some (.defnInfo d) := env.find? rule | throwError "Missing rule"
    let found := Alternative.choose env d.value
    unless found == expected.map Name.toString do
      throwError "Wrong hint for {rule}, got {found}"
  for n in [``Nat.add, ``Box.val, ``Box.casesOn, ``box, ``hidden, ``unchecked] do
    if (Alternative.spelling? env n).isSome then throwError "Ineligible hint {n}"

/- A first lookup must be paid. A repeat must use the cached answer even
on a miss. The invalid predicate would fail if consulted on such a repeat. -/
run_cmd do
  let s ← get
  let cache : Alternative.Cache ← IO.mkRef (Array.replicate 3 none)
  let invalid := " invalid predicate"
  let (early, idle) ← Alternative.lookup s invalid cache 0 false
  let (yes, a) ← Alternative.lookup s " (x : Nat) := (bump x = x + 1 : Prop)" cache 0 true
  let (no, b) ← Alternative.lookup s " (x : Nat) := (x = bump x : Prop)" cache 1 true
  let (same, c) ← Alternative.lookup s invalid cache 0 true
  let (miss, d) ← Alternative.lookup s invalid cache 1 true
  let (later, e) ← Alternative.lookup s invalid cache 0 false
  let (other, f) ← Alternative.lookup s invalid cache 2 false
  let some (some hint) := yes | throwError "Missing local definition"
  unless hint == (``bump).toString && no == some none && early.isNone && other.isNone &&
      same == yes && later == yes && miss == no && a > 0 && b > 0 && idle+c+d+e+f == 0 do
    throwError "Lookup charge or account isolation failed"
  let result ← Alternative.expand s " (x : Nat) : bump x ≠ 0" hint
  let _ ← PurchaseBenchmark.receipt s result
  if result.ty.isNone || result.state.env.contains SourceReuse.helper then
    throwError "Expansion should prove this statement without purchase"

end AlternativeExamples
