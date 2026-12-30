import examples.AcquisitionSignal

/-!
# A paid structural question about two anonymous statements

The diagnostic sees neither proof. Rebuild both types in the original context
even when the buyer already has a lemma. The fee includes these elaborations.
This is an occurrence test on expressions. It makes no calls to the simplifier.
-/

open Lean Elab PurchaseBenchmark

namespace Inspection

/-- Ignore annotations and levels. These shapes are only used for comparison.
They are never submitted to the kernel as proof terms. -/
private def shape : Expr → Expr
  | .mdata _ a => shape a
  | .const n _ => .const n []
  | .sort _ => .sort .zero
  | .app f a => .app (shape f) (shape a)
  | .forallE n t b i => .forallE n (shape t) (shape b) i
  | .lam n t b i => .lam n (shape t) (shape b) i
  | .letE n t v b i => .letE n (shape t) (shape v) (shape b) i
  | .proj n i a => .proj n i (shape a)
  | e => e

private def conclusion : Expr → Expr
  | .forallE _ _ b _ => conclusion b
  | e => e

private abbrev Subst := Array (Option Expr)

/-- Quantifiers outside the rule become pattern variables. Variables bound
inside the pattern stay rigid. A substitution may depend on the context of
the candidate subterm, but must not capture a binder inside the pattern. -/
private def unify (p q : Expr) (depth : Nat) (σ : Subst) : Option Subst := do
  match p, q with
  | .bvar i, _ =>
    if i < depth then
      guard (q == p)
      return σ
    for j in [:depth] do guard (!q.hasLooseBVar j)
    let v := q.lowerLooseBVars depth depth
    let k := i - depth
    match σ[k]! with
    | none => return σ.set! k (some v)
    | some t =>
      guard (v == t)
      return σ
  | .app f a, .app g b =>
    unify a b depth (← unify f g depth σ)
  | .proj n i a, .proj m j b =>
    guard (n == m && i == j)
    unify a b depth σ
  | .lam _ t a _, .lam _ u b _
  | .forallE _ t a _, .forallE _ u b _ =>
    unify a b (depth+1) (← unify t u depth σ)
  | .letE _ t v a _, .letE _ u w b _ =>
    let σ ← unify t u depth σ
    unify a b (depth+1) (← unify v w depth σ)
  | _, _ =>
    guard (p == q)
    return σ
termination_by structural p

/-- All subterms count, including hypotheses and implicit arguments. -/
def occurs (p q : Expr) : Bool :=
  let empty : Subst := Array.replicate p.looseBVarRange none
  (q.find? fun t => (unify p t 0 empty).isSome).isSome

structure Answer where
  hit : Bool
  recursive : Bool
  deriving ToJson, BEq, Repr

def Answer.yes (r : Answer) : Bool := r.hit && !r.recursive

/-- A literal instance of the left side in the right side is a warning.
An earlier Kleene algebra offer is a proposition `a ≤ b`. Use the entire
inequality as the pattern for the corresponding rewrite to `True`.
This test does not try to infer how simp orients a theorem or what it unfolds. -/
def question (rule request : Expr) : Option Answer := do
  let body := conclusion (shape rule)
  let (lhs, rhs) ←
    if body.isAppOfArity ``Eq 3 || body.isAppOfArity ``Iff 2 then
      some (body.appFn!.appArg!, body.appArg!)
    else if body.isAppOfArity ``LE.le 4 then some (body, mkConst ``True)
    else none
  return ⟨occurs lhs (shape request), occurs lhs rhs⟩

def ask (s : Command.State) (offer q : Input) : IO (Answer × Nat) := do
  let start ← IO.getNumHeartbeats
  let rule ← SourceReuse.statement s offer.predicate cap
  let request ← SourceReuse.statement s q.predicate cap
  let some result := question rule request
    | throw <| IO.userError "Expected an equality, equivalence or weak inequality"
  return (result, (← IO.getNumHeartbeats) - start)

end Inspection
