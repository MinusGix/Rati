/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Cartesian.Decision

/-!
# Pattern Physics: Agent-Free, Utility-Free Intensional Computation & `Chu(W)` Cutouts

Moving below `NPlayerGame n` (which presupposes discrete billiard-ball players `Fin n`), this
module builds a minimal, total **intensional computational physics** where
the universe consists solely of `n` finite program-pieces `WorldCode n := Fin n → Prog n` with
**no baked-in agents, no baked-in utilities, and no extensional function oracles**:

## Main Results

1. **§1 Minimal 7-Op Intensional VM (`Prog n`, `eval`, `runWorld`)**:
   * Opcodes: `const`, `arg` (local incoming observation wire), `not`, `ite`, `delay k`
     (explicit depth cost), `sim target budget input onTimeout` (intensional bounded
     simulation), and `codeEq t₁ t₂` (structural syntax inspection).
   * Structural recursion on `fuel : ℕ` guarantees **total termination** even under arbitrary
     cyclic mutual reflection (`eval_zero_fuel`).

2. **§2 Intensional vs. Extensional Separation (`extensional_eq_but_intensional_sep`)**:
   * `fastTrue := const true` and `slowTrue := delay 5 (const true)` compute the **exact same**
     extensional function `Bool → Option Bool` at `fuel = 20`, yet a bounded simulator
     (`budget = 3`) outputs `some true` on `fastTrue` and times out (`some false`) on `slowTrue`.
   * Legibility vs. opacity emerges directly from execution physics rather than an exogenous
     parameter `ρ`.

3. **§3 Cyclic Mutual Simulation Deadlock vs. Structural `codeEq` Phase Shift**:
   * **`symmetric_sim_fairBots_deadlock`**: Two symmetric `sim`-only FairBots simulating each
     other can **NEVER** output `some true` for **ANY** `fuel : ℕ` and **ANY** `budget : ℕ`
     (proved by strong induction on `fuel`!) — formalizing the universal bounded-simulation
     deadlock.
   * **`fast_vs_slow_cooperator_against_sim_fairBot`**: A fast transparent cooperator cooperates
     with a bounded `sim`-FairBot, while a slow deliberative cooperator gets timed out and
     defected against.
   * **`codeEq_breaks_sim_deadlock`**: Using structural `codeEq 0 1`, two identical pieces
     recognize each other at depth `2` and **both output `some true`** (cooperation!), while
     immediately outputting `some false` against any non-identical piece.

4. **§4 Refactoring / Carving Sensitivity (`simFree_world_indep` vs. `tight_sim_detects_delay`)**:
   * Purely causal (`IsSimFree`) circuits are completely independent of `WorldCode` (cannot see
     internal refactoring of other pieces), whereas a tight-budget simulator (`budget = 1`)
     separates `const true` from `delay 1 (const true)`.

5. **§5 Agent-Free `Chu(W)` Cutout (`patternFrame`) & First-Person UDT (`WeightedFrame`)**:
   * `patternFrame n id fuel x₀ : CartesianFrame (Fin n → Option Bool)` treats any piece `id` as
     `Agent = Prog n` and any exotic unknown soup `WorldCode n` as `Env`, attaching utilities
     `U : (Fin n → Option Bool) → ℚ` *only* after taking the cutout.
   * **`firstPerson_udt_prefers_legible_fastTrue`**: In a first-person `WeightedFrame` facing a
     bounded predictor, `fastTrue` strictly beats extensionally-identical `slowTrue`!
-/

namespace Rati.Cartesian

/-! ### §1 Minimal 7-Op Intensional VM (`Prog n`, `eval`, `runWorld`) -/

/-- A minimal, total, 7-op intensional program AST over `n` world piece slots. -/
inductive Prog (n : ℕ) : Type
  | const (b : Bool)
  | arg
  | not (e : Prog n)
  | ite (c t f : Prog n)
  | delay (k : ℕ) (e : Prog n)
  | sim (target : Fin n) (budget : ℕ) (input : Prog n) (onTimeout : Prog n)
  | codeEq (t₁ t₂ : Fin n)
  deriving DecidableEq, Repr

/-- An agent-free, utility-free world state: simply `n` program-pieces in memory. -/
abbrev WorldCode (n : ℕ) : Type := Fin n → Prog n

/-- The fuel bounds recursion depth. Siblings reuse the same remaining depth, so
this does not bound total work by the fuel. The cap enforces nested simulation budgets.
Even `delay 0` consumes a level. Syntax equality costs one level in this model,
although the host comparison can traverse arbitrarily large programs. -/
def evalAux {n : ℕ} (world : WorldCode n) : ℕ → ℕ → Prog n → Bool → Option Bool
  | 0, _, _, _ => none
  | _, 0, _, _ => none
  | _ + 1, _ + 1, .const b, _ => some b
  | _ + 1, _ + 1, .arg, x => some x
  | fuel + 1, cap + 1, .not e, x => (evalAux world fuel cap e x).map Bool.not
  | fuel + 1, cap + 1, .ite c t f, x =>
    match evalAux world fuel cap c x with
    | none => none
    | some true => evalAux world fuel cap t x
    | some false => evalAux world fuel cap f x
  | fuel + 1, cap + 1, .delay 0 e, x => evalAux world fuel cap e x
  | fuel + 1, cap + 1, .delay (k + 1) e, x => evalAux world fuel cap (.delay k e) x
  | fuel + 1, cap + 1, .sim target budget input onTimeout, x =>
    match evalAux world fuel cap input x with
    | none => none
    | some v =>
      match evalAux world fuel (min cap budget) (world target) v with
      | some res => some res
      | none => evalAux world fuel cap onTimeout x
  | _ + 1, _ + 1, .codeEq t₁ t₂, _ => some (decide (world t₁ = world t₂))

/-- Top-level fuel-bounded total evaluator (`cap = fuel`). -/
def eval {n : ℕ} (world : WorldCode n) (fuel : ℕ) (p : Prog n) (x : Bool) : Option Bool :=
  evalAux world fuel fuel p x

@[simp]
theorem eval_zero_fuel {n : ℕ} (world : WorldCode n) (p : Prog n) (x : Bool) :
    eval world 0 p x = none := rfl

/-- Run piece `i` in `world` with budget `fuel` and initial local input `x`. -/
def runPiece {n : ℕ} (world : WorldCode n) (fuel : ℕ) (x : Bool) (i : Fin n) : Option Bool :=
  eval world fuel (world i) x

/-- Complete world trace: output of every piece `i : Fin n` under budget `fuel` and input `x`. -/
def runWorld {n : ℕ} (world : WorldCode n) (fuel : ℕ) (x : Bool) : Fin n → Option Bool :=
  fun i => runPiece world fuel x i

/-- Helper constructing a 2-piece world `(p₀, p₁)` without needing `VecNotation`. -/
def pairWorld (p₀ p₁ : Prog 2) : WorldCode 2 :=
  fun i => if i = 0 then p₀ else p₁

/-! ### §2 Intensional vs. Extensional Separation (Emergent Legibility) -/

section IntensionalSeparation

/-- Fast transparent constant `true` (depth `1`). -/
def fastTrue {n : ℕ} : Prog n := .const true

/-- Slow opaque constant `true` (depth `7`, including the `delay 0` node). -/
def slowTrue {n : ℕ} : Prog n := .delay 5 (.const true)

/-- The timeout boundary includes the final zero-delay instruction. -/
theorem slowTrue_boundary {n : ℕ} (w : WorldCode n) (x : Bool) :
    eval w 6 slowTrue x = none ∧ eval w 7 slowTrue x = some true := ⟨rfl, rfl⟩

/-- Bounded simulator inspecting piece `0` with budget `3`, falling back to `false` on timeout. -/
def boundedOmega : Prog 2 := .sim 0 3 .arg (.const false)

/-- **Intensional vs. Extensional Separation**:
1. `fastTrue` and `slowTrue` compute the **exact same** extensional function `Bool → Option Bool`
   at sufficient fuel (`fuel = 20`), returning `some true` for every input `x` and every `world`.
2. Yet `boundedOmega` (`budget = 3`) outputs **`some true`** when piece `0` is `fastTrue` and
   **`some false`** (timeout fallback) when piece `0` is `slowTrue`! -/
theorem extensional_eq_but_intensional_sep :
    (∀ (world : WorldCode 2) (x : Bool),
      eval world 20 fastTrue x = some true ∧ eval world 20 slowTrue x = some true) ∧
    runPiece (pairWorld fastTrue boundedOmega) 20 false 1 = some true ∧
    runPiece (pairWorld slowTrue boundedOmega) 20 false 1 = some false := by
  refine ⟨fun world x => ⟨rfl, rfl⟩, rfl, rfl⟩

end IntensionalSeparation

/-! ### §3 Cyclic Mutual Simulation Deadlock vs. Structural `codeEq` Phase Shift -/

section CyclicReflection

/-- A `sim`-only FairBot at slot `0` simulating slot `1` with budget `B`, defaulting to `false`
on timeout. -/
def simFairBot0 (B : ℕ) : Prog 2 := .sim 1 B .arg (.const false)

/-- A `sim`-only FairBot at slot `1` simulating slot `0` with budget `B`, defaulting to `false`
on timeout. -/
def simFairBot1 (B : ℕ) : Prog 2 := .sim 0 B .arg (.const false)

/-- **Universal Bounded-Simulation Deadlock Theorem**:
Two symmetric `sim`-only FairBots simulating each other
(`pairWorld (simFairBot0 B₀) (simFairBot1 B₁)`) can **NEVER** output `some true` for **ANY**
fuel `f : ℕ`, **ANY** budgets `B₀, B₁ : ℕ`, and **ANY** input `x : Bool`!
(Proved by strong induction on `f`.) -/
private theorem symmetric_sim_fairBots_deadlock_aux (B₀ B₁ : ℕ) :
    let w : WorldCode 2 := pairWorld (simFairBot0 B₀) (simFairBot1 B₁)
    ∀ (f cap : ℕ) (x : Bool),
      evalAux w f cap (w 0) x ≠ some true ∧ evalAux w f cap (w 1) x ≠ some true := by
  intro w f
  induction f with
  | zero => intro cap x; simp [evalAux]
  | succ f ih =>
    intro cap x
    cases cap with
    | zero => simp [evalAux]
    | succ cap =>
      constructor
      · change evalAux w (f + 1) (cap + 1) (.sim 1 B₀ .arg (.const false)) x ≠ some true
        unfold evalAux
        cases f with
        | zero => simp [evalAux]
        | succ f' =>
          cases cap with
          | zero => simp [evalAux]
          | succ cap' =>
            have harg : evalAux w (f' + 1) (cap' + 1) .arg x = some x := rfl
            rw [harg]; dsimp only
            have hne1 := (ih (min (cap' + 1) B₀) x).2
            cases hres : evalAux w (f' + 1) (min (cap' + 1) B₀) (w 1) x with
            | none => simp [evalAux]
            | some b =>
              cases b
              · simp
              · exact absurd hres hne1
      · change evalAux w (f + 1) (cap + 1) (.sim 0 B₁ .arg (.const false)) x ≠ some true
        unfold evalAux
        cases f with
        | zero => simp [evalAux]
        | succ f' =>
          cases cap with
          | zero => simp [evalAux]
          | succ cap' =>
            have harg : evalAux w (f' + 1) (cap' + 1) .arg x = some x := rfl
            rw [harg]; dsimp only
            have hne0 := (ih (min (cap' + 1) B₁) x).1
            cases hres : evalAux w (f' + 1) (min (cap' + 1) B₁) (w 0) x with
            | none => simp [evalAux]
            | some b =>
              cases b
              · simp
              · exact absurd hres hne0

theorem symmetric_sim_fairBots_deadlock (B₀ B₁ : ℕ) :
    let w : WorldCode 2 := pairWorld (simFairBot0 B₀) (simFairBot1 B₁)
    ∀ (f : ℕ) (x : Bool),
      eval w f (w 0) x ≠ some true ∧ eval w f (w 1) x ≠ some true := fun f x =>
  symmetric_sim_fairBots_deadlock_aux B₀ B₁ f f x

/-- **Asymmetric Compute Against Bounded `sim`-FairBot**:
A fast transparent cooperator (`fastTrue`) achieves mutual cooperation `(some true, some true)`
against `simFairBot1 3`, whereas a slow deliberative cooperator (`slowTrue`) gets timed out and
defected against (`(some true, some false)`). -/
theorem fast_vs_slow_cooperator_against_sim_fairBot :
    runPiece (pairWorld fastTrue (simFairBot1 3)) 20 false 0 = some true ∧
    runPiece (pairWorld fastTrue (simFairBot1 3)) 20 false 1 = some true ∧
    runPiece (pairWorld slowTrue (simFairBot1 3)) 20 false 0 = some true ∧
    runPiece (pairWorld slowTrue (simFairBot1 3)) 20 false 1 = some false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

/-- A structural twin-cooperator using `codeEq 0 1`: cooperates iff pieces `0` and `1` have
identical syntax, and defects otherwise. -/
def twinCodeBot : Prog 2 := .ite (.codeEq 0 1) (.const true) (.const false)

/-- Exact recognition at any depth of at least two, including arbitrary opponents. -/
theorem twinCodeBot_recognizes (other : Prog 2) (d : ℕ) (x : Bool) :
    runPiece (pairWorld twinCodeBot other) (d + 2) x 0 =
      some (decide (twinCodeBot = other)) := by
  simp [runPiece, eval, pairWorld, evalAux, twinCodeBot]
  split <;> simp_all

/-- **Structural `codeEq` Legibility Phase Shift**:
Unlike `sim`-only FairBots (which deadlock universally by `symmetric_sim_fairBots_deadlock`),
two identical `twinCodeBot`s recognize each other at depth `2` and **mutually cooperate**,
while immediately defecting (`some false`) against any non-identical piece. -/
theorem codeEq_breaks_sim_deadlock :
    runPiece (pairWorld twinCodeBot twinCodeBot) 5 false 0 = some true ∧
    runPiece (pairWorld twinCodeBot twinCodeBot) 5 false 1 = some true ∧
    runPiece (pairWorld twinCodeBot (.const false)) 5 false 0 = some false ∧
    runPiece (pairWorld twinCodeBot (.const true)) 5 false 0 = some false := by
  refine ⟨by decide, by decide, by decide, by decide⟩

end CyclicReflection

/-! ### §4 Refactoring / Carving Sensitivity (`IsSimFree` vs. Tight Simulators) -/

section RefactoringSensitivity

/-- A purely causal / non-reflective circuit: uses neither `sim` nor `codeEq`. -/
inductive IsSimFree {n : ℕ} : Prog n → Prop
  | const (b : Bool) : IsSimFree (.const b)
  | arg : IsSimFree .arg
  | not {e : Prog n} : IsSimFree e → IsSimFree (.not e)
  | ite {c t f : Prog n} : IsSimFree c → IsSimFree t → IsSimFree f → IsSimFree (.ite c t f)
  | delay (k : ℕ) {e : Prog n} : IsSimFree e → IsSimFree (.delay k e)

/-- **Pure Causal Circuits Are Blind to Other Pieces' Internals**:
If `p` is `IsSimFree`, then `eval world fuel p x` is completely independent of `world`
(invariant under arbitrary refactoring/replacement of all other pieces in memory). -/
private theorem simFree_world_indep_aux {n : ℕ} (w₁ w₂ : WorldCode n) :
    ∀ (fuel cap : ℕ) (p : Prog n), IsSimFree p →
      ∀ x : Bool, evalAux w₁ fuel cap p x = evalAux w₂ fuel cap p x := by
  intro fuel
  induction fuel with
  | zero => intro cap p _ x; rfl
  | succ fuel ih =>
    intro cap p hp x
    cases cap with
    | zero => rfl
    | succ cap =>
      cases hp with
      | const b => rfl
      | arg => rfl
      | not he =>
        simp only [evalAux]
        rw [ih cap _ he x]
      | ite hc ht hf =>
        simp only [evalAux]
        rw [ih cap _ hc x]
        cases evalAux w₂ fuel cap _ x with
        | none => rfl
        | some b => cases b <;> [exact ih cap _ hf x; exact ih cap _ ht x]
      | delay k he =>
        cases k with
        | zero => exact ih cap _ he x
        | succ k' => exact ih cap _ (.delay k' he) x

theorem simFree_world_indep {n : ℕ} (w₁ w₂ : WorldCode n) :
    ∀ (fuel : ℕ) (p : Prog n), IsSimFree p → ∀ x : Bool, eval w₁ fuel p x = eval w₂ fuel p x :=
  fun fuel p hp x => simFree_world_indep_aux w₁ w₂ fuel fuel p hp x

/-- **Tight Simulators Detect Internal Refactoring**:
A `budget = 1` simulator separates `const true` from `delay 1 (const true)` (`some true` vs.
`some false`), showing refactoring invariance breaks once tight reflection enters the physics. -/
theorem tight_sim_detects_delay :
    let tightSim : Prog 2 := .sim 0 1 .arg (.const false)
    runPiece (pairWorld (.const true) tightSim) 10 false 1 = some true ∧
    runPiece (pairWorld (.delay 1 (.const true)) tightSim) 10 false 1 = some false := by
  refine ⟨by decide, by decide⟩

end RefactoringSensitivity

/-! ### §5 Agent-Free `Chu(W)` Cutout & First-Person UDT -/

section CartesianCutout

/-- **Agent-Free `Chu(W)` Cutout of `PatternPhysics`**:
Pick *any* slot `id : Fin n` as `Agent = Prog n` and *any* exotic unknown world `WorldCode n`
as `Env`; evaluation installs `p` at slot `id` (`Function.update env id p`) and returns the
utility-free trace `Fin n → Option Bool`. No souls or utilities exist in the physics! -/
def patternFrame (n : ℕ) (id : Fin n) (fuel : ℕ) (x₀ : Bool) :
    CartesianFrame (Fin n → Option Bool) where
  Agent := Prog n
  Env := WorldCode n
  eval p env := runWorld (Function.update env id p) fuel x₀

/-- Concrete first-person `WeightedFrame` cutout for slot `0` facing a deterministic bounded
predictor environment (`world₁ = boundedOmega`), valuing piece `1`'s cooperation (`some true`)
at `+10` and `some false` / timeout at `0`. -/
def legiblePredictorWeightedFrame : WeightedFrame (Fin 2 → Option Bool) where
  frame :=
    { Agent := Prog 2
      Env := PUnit
      eval := fun p _ => runWorld (pairWorld p boundedOmega) 20 false }
  envFintype := inferInstance
  prior := fun _ => 1
  prior_nonneg := fun _ => by norm_num
  prior_sum := by simp
  util := fun trace => if trace 1 = some true then 10 else 0

/-- **First-Person UDT Strictly Prefers Fast Legible `fastTrue` Over Slow Opaque `slowTrue`**:
Even though `fastTrue` and `slowTrue` are extensionally identical, in the first-person
`WeightedFrame` facing `boundedOmega`, `fastTrue` achieves expected utility `10` while
`slowTrue` achieves `0`, and `fastTrue` is globally UDT-optimal (`IsGlobalOpt`)! -/
theorem firstPerson_udt_prefers_legible_fastTrue :
    legiblePredictorWeightedFrame.eu fastTrue = 10 ∧
    legiblePredictorWeightedFrame.eu slowTrue = 0 ∧
    legiblePredictorWeightedFrame.eu slowTrue < legiblePredictorWeightedFrame.eu fastTrue ∧
    legiblePredictorWeightedFrame.IsGlobalOpt fastTrue := by
  have h1 : runPiece (pairWorld fastTrue boundedOmega) 20 false 1 = some true := by decide
  have h2 : runPiece (pairWorld slowTrue boundedOmega) 20 false 1 = some false := by decide
  have hfast : legiblePredictorWeightedFrame.eu fastTrue = 10 := by
    unfold WeightedFrame.eu legiblePredictorWeightedFrame
    simp [runWorld, h1]
  have hslow : legiblePredictorWeightedFrame.eu slowTrue = 0 := by
    unfold WeightedFrame.eu legiblePredictorWeightedFrame
    simp [runWorld, h2]
  refine ⟨hfast, hslow, by linarith, fun p => ?_⟩
  rw [hfast]
  unfold WeightedFrame.eu legiblePredictorWeightedFrame
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton, one_mul]
  split_ifs <;> norm_num

end CartesianCutout

end Rati.Cartesian
