import examples.InspectionCore

/-!
Regression checks for structural inspection. Raw expression patterns make
the distinction between an outer pattern variable and a local binder explicit.
-/

open Lean Inspection

namespace InspectionExamples

private def pair (a b : Expr) := mkApp2 (mkConst ``Prod.mk) a b

private def fn (a : Expr) := mkLambda `x .default (mkConst ``Nat) a

-- Repeated variables agree, and search looks within a larger statement.
#guard occurs (pair (.bvar 0) (.bvar 0)) (fn (pair (.bvar 0) (.bvar 0)))
#guard !(occurs (pair (.bvar 0) (.bvar 0)) (fn (pair (.bvar 0) (.bvar 1))))
-- The second occurrence is one binder deeper. It still refers to the
-- surrounding variable, never the inner one introduced by the pattern.
#guard occurs (pair (.bvar 0) (fn (.bvar 1))) (pair (.bvar 3) (fn (.bvar 4)))
#guard !(occurs (fn (.bvar 1)) (fn (.bvar 0)))
#guard !(occurs (fn (.bvar 0)) (fn (.bvar 1)))

def positive (n : Nat) := 0 < n+1
def growing := ∀ n : Nat, positive n ↔ positive (n+1)
def hypothesis := ∀ n : Nat, positive n → True

def score (n : Nat) := n+1
def original := ∀ k : Nat, score 0 = k + 1 ↔ k = 0
def simplified := score 0 = 1
def lowerBound := ∀ k : Nat, 1 ≤ k + 1
def containsBound := ∀ n : Nat, 1 ≤ n + 1 → True
def sameLeft := ∀ n : Nat, 1 ≤ n + 2

theorem lowerBound_iff_true (k : Nat) : (1 ≤ k + 1) ↔ True :=
  iff_true_intro (Nat.succ_le_succ (Nat.zero_le k))

theorem original_holds : original := fun _ =>
  ⟨fun h => (Nat.succ.inj h).symm, fun h => h ▸ rfl⟩

/-- In this case the literal pattern misses an available instance. -/
theorem instance_available : simplified := (original_holds 0).mpr rfl

run_cmd do
  let body := fun name => do
    let some (.defnInfo d) := (← getEnv).find? name | throwError "Missing proposition"
    return d.value
  let some a := question (← body ``growing) (← body ``hypothesis)
    | throwError "Expected a structural answer"
  unless a.hit && a.recursive && !a.yes do throwError "Missed self application"
  let some x := question (← body ``original) (← body ``simplified)
    | throwError "Expected a structural answer"
  if x.hit then throwError "Unexpected definitional simplification"
  let some y := question (← body ``lowerBound) (← body ``containsBound)
    | throwError "Missing inequality rule"
  unless y.yes do throwError "Expected a complete inequality in the hypothesis"
  let some z := question (← body ``lowerBound) (← body ``sameLeft)
    | throwError "Missing inequality rule"
  if z.hit then throwError "Sharing one operand is insufficient"

end InspectionExamples
