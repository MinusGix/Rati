import examples.AcquisitionSignal

/-!
# Finding an alternative to a supplied lemma

Inspect only the elaborated anonymous offer, in the prefix before either
purchase. Strip outer binders including premises. For equality and
equivalence inspect the left operand. For a weak inequality inspect the
whole proposition, as for a rewrite to True. Other shapes give no hint.

The first eligible constant wins, including constants in implicit arguments.
Visit an application function before its argument, binder types before
bodies, and each let type, value and body in order. Do no unfolding or
orientation search during retrieval. Keep even a negative answer.
-/

open Lean Elab ProofBenchmark PurchaseBenchmark

namespace Alternative

private def conclusion : Expr → Expr
  | .forallE _ _ body _ | .mdata _ body => conclusion body
  | e => e

def pattern? (rule : Expr) : Option Expr :=
  let body := conclusion rule
  if body.isAppOfArity' ``Eq 3 || body.isAppOfArity' ``Iff 2 then
    some (body.getRevArg!' 1)
  else if body.isAppOfArity' ``LE.le 4 then some body
  else none

/-- Only safe, public definitions introduced in this file. Check the actual
definition in the local environment and visibility of its name in the public
interface separately. Skip instances, internal names and generated eliminators.
Require the fully rooted spelling to parse as this exact identifier. -/
def spelling? (env : Environment) (n : Name) : Option String := do
  guard (!n.isInternalDetail && !isPrivateName n && !n.hasMacroScopes &&
    (env.getModuleIdxFor? n).isNone && (env.setExporting true).contains n)
  let some (.defnInfo d) := (env.setExporting false).find? n | none
  guard (d.safety == .safe && !env.isProjectionFn n && !Meta.isInstanceCore env n &&
    !isAuxRecursor env n && !isNoConfusion env n && !Meta.isMatcherCore env n)
  let text := n.toString
  let .ok id := Parser.runParserCategory env `term ("_root_." ++ text) | none
  guard (id.isIdent && id.getId == rootNamespace ++ n)
  return text

private def first? (env : Environment) : Expr → Option String
  | .const n _ => spelling? env n
  | .app f a => first? env f <|> first? env a
  | .lam _ t b _ | .forallE _ t b _ => first? env t <|> first? env b
  | .letE _ t v b _ => first? env t <|> first? env v <|> first? env b
  | .mdata _ a | .proj _ _ a => first? env a
  | _ => none

def choose (env : Environment) (rule : Expr) : Option String :=
  (pattern? rule).bind (first? env)

/-- Outer option records whether this account has paid. Inner option
records whether its paid lookup found a definition. -/
abbrev Cache := IO.Ref (Array (Option (Option String)))

def lookup (s : Command.State) (predicate : String) (cache : Cache) (key : Nat)
    (expand : Bool) : IO (Option (Option String) × Nat) := do
  let start ← IO.getNumHeartbeats
  let entry := (← cache.get)[key]!
  if !expand || entry.isSome then return (entry, 0)
  let rule ← SourceReuse.statement s predicate cap
  let answer := some (choose s.env rule)
  cache.modify fun entries => entries.set! key answer
  return (answer, (← IO.getNumHeartbeats) - start)

/-- Same cap and fallback as Buy. Expanding a definition adds no declaration. -/
def expand (s : Command.State) (header hint : String) : IO Trial := do
  let start ← IO.getNumHeartbeats
  let code := "first | rfl | (solve | simp) | (solve | simp_all [_root_." ++ hint ++ "]) | grind"
  let result ← runOne s ("theorem _root_.ratiSourceTarget" ++ header ++ " := by " ++ code) cap
  let ty := match result.env.toKernelEnv.find? SourceReuse.target with
    | some (.thmInfo t) =>
      if result.messages.hasErrors || t.type.hasSorry || t.value.hasSorry then none else some t.type
    | _ => none
  return ⟨result, ty, (← IO.getNumHeartbeats) - start⟩

end Alternative
