/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.MultiFixedPoint
import Rati.Modal.MultiAgents

/-!
# Computable `Fin`-Indexed Sambin–De Jongh Compiler & Verified Heyting Simplifier

This module turns the constructive `Fin`-indexed Sambin–De Jongh–Smoryński algorithm from
`Rati.Modal.MultiFixedPoint` into an **executable, kernel-reducible fixed-point compiler** over
any Heyting `ProvabilityAlgebra`:

1. **Heyting-Sound Symbolic Simplifier (`ModalExpr.simplify`, `eval_simplify`)**:
   Uses only intuitionistically valid `ProvabilityAlgebra` identities (including the universal
   collapse `box_compl_box : □(□a)ᶜ = □⊥`, `box_box_bot_inf_box_compl_compl_box_bot`, and
   Heyting lattice identities) — requiring zero `DecidableEq` and zero classical LEM.
2. **Step-Simplified Computable Solver (`solveBoxedExprFinOpt`, `sambinDeJonghFinOpt`,
   `sambinDeJonghSingleOpt`)**:
   Applies `ModalExpr.simplify` at every elimination step so intermediate formulas stay small
   (even on 36-variable, 30-box coupled arenas!), and plugs directly into
   `ModalExpr.sambinDeJonghCore` for zero-duplication soundness.
3. **Pure Constant-Free Provability Logic (`ModalExpr Empty V` & `ModalExpr.mapConst`)**:
   A pure formula in `ModalExpr Empty V` is algebra-independent and embeds into *every*
   `ProvabilityAlgebra α` via `mapConst Empty.elim`. Because closed `ModalExpr Empty` terms
   contain no free variables, Lean's kernel reduces `sambinDeJonghFinOpt` and
   `sambinDeJonghSingleOpt` directly by **bare `rfl`**!
4. **Bare-`rfl` Kernel-Compiled Multi-Variable Benchmarks**:
   - **2-Box Equation** `x = (□x)ᶜ ⊓ □(xᶜ)` ↦ `(□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ)` (`rfl`)
   - **`FairBot` vs `FairBot`** ↦ `(⊤, ⊤)` (`rfl`)
   - **`MasochistBot` vs `FairBot`** ↦ `(□⊥, □(□⊥))` (`rfl`)
   - **3-Player Cyclic `FairBot` Ring** ↦ `(⊤, ⊤, ⊤)` (`rfl`)
   - **`PrudentBot` vs `MasochistBot` vs `DefectBot`** (4-var coupled system with `□₁`)
     ↦ `(□(□⊥), □⊥, ⊤, ⊥)` (`rfl`)
   - **Full 36-Variable, 30-Box `CanonicalBot` Arena (`canonicalCoopExprOpt`)**:
     Computably compiles all 36 closed-form formulas in `ModalExpr Empty Empty` and proves
     exact semantic agreement with `Rati.Modal.Agents.canonicalCoop` in *every* Heyting
     `ProvabilityAlgebra`!
-/

namespace Rati.Modal.ProvabilityAlgebra

open scoped Provability

variable {α : Type*} [Rati.Modal.ProvabilityAlgebra α]

/-! ### Universal Heyting Provability Identities for Simplification -/

/-- **Universal Box-Complement Collapse**: For *every* proposition `a` in any Heyting
`ProvabilityAlgebra`, `□(□a)ᶜ = □⊥`. Subsumes `godel_second_incompleteness`,
`box_compl_box_box_bot`, and `□(□₁⊥)ᶜ = □⊥`. -/
theorem box_compl_box (a : α) : □(□a)ᶜ = □⊥ := by
  refine le_antisymm ?_ (box_mono bot_le)
  calc
    □(□a)ᶜ ≤ □(□⊥)ᶜ := box_mono (compl_le_compl (box_mono bot_le))
    _ = □⊥ := godel_second_incompleteness

/-- `□(□⊥) ⊓ □((□⊥)ᶜᶜ) = □(□⊥)` in every Heyting `ProvabilityAlgebra`. -/
theorem box_box_bot_inf_box_compl_compl_box_bot :
    □(□(⊥ : α)) ⊓ □(((□(⊥ : α))ᶜ)ᶜ) = □(□(⊥ : α)) := by
  have hle : □(□(⊥ : α)) ≤ □(((□(⊥ : α))ᶜ)ᶜ) := by
    simpa [boxCon, relBox, himp_bot] using box_box_bot_le_boxCon_bot (α := α)
  exact inf_eq_left.mpr hle

/-! ### Constant Mapping (`mapConst`) & Verified Heyting-Sound Simplifier -/

namespace ModalExpr

/-- Maps constants in a `ModalExpr` along `f : β → γ`. In particular, `mapConst Empty.elim`
interprets any pure constant-free provability formula `ModalExpr Empty V` in *every*
`ProvabilityAlgebra α`. -/
def mapConst {β γ V : Type*} (f : β → γ) : ModalExpr β V → ModalExpr γ V
  | .const c => .const (f c)
  | .var v => .var v
  | .top => .top
  | .bot => .bot
  | .compl e => .compl (mapConst f e)
  | .inf e₁ e₂ => .inf (mapConst f e₁) (mapConst f e₂)
  | .sup e₁ e₂ => .sup (mapConst f e₁) (mapConst f e₂)
  | .himp e₁ e₂ => .himp (mapConst f e₁) (mapConst f e₂)
  | .box e => .box (mapConst f e)

/-- Evaluates a pure constant-free formula `ModalExpr Empty V` in any `ProvabilityAlgebra α`. -/
def evalPure {V : Type*} (env : V → α) (e : ModalExpr Empty V) : α :=
  (e.mapConst Empty.elim).eval env

@[simp] theorem evalPure_var {V : Type*} (env : V → α) (v : V) :
    evalPure env (.var v) = env v := rfl
@[simp] theorem evalPure_top {V : Type*} (env : V → α) :
    evalPure (α := α) env .top = ⊤ := rfl
@[simp] theorem evalPure_bot {V : Type*} (env : V → α) :
    evalPure (α := α) env .bot = ⊥ := rfl
@[simp] theorem evalPure_compl {V : Type*} (env : V → α) (e : ModalExpr Empty V) :
    evalPure env (.compl e) = (evalPure env e)ᶜ := rfl
@[simp] theorem evalPure_inf {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr Empty V) :
    evalPure env (.inf e₁ e₂) = evalPure env e₁ ⊓ evalPure env e₂ := rfl
@[simp] theorem evalPure_sup {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr Empty V) :
    evalPure env (.sup e₁ e₂) = evalPure env e₁ ⊔ evalPure env e₂ := rfl
@[simp] theorem evalPure_himp {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr Empty V) :
    evalPure env (.himp e₁ e₂) = evalPure env e₁ ⇨ evalPure env e₂ := rfl
@[simp] theorem evalPure_box {V : Type*} (env : V → α) (e : ModalExpr Empty V) :
    evalPure env (.box e) = □(evalPure env e) := rfl

theorem mapConst_mapVar {β γ V W : Type*} (f : β → γ) (g : V → W) (e : ModalExpr β V) :
    (e.mapVar g).mapConst f = (e.mapConst f).mapVar g := by
  induction e <;> simp [mapConst, mapVar, *]

theorem evalPure_mapVar {V W : Type*} (g : V → W) (env : W → α) (e : ModalExpr Empty V) :
    evalPure env (e.mapVar g) = evalPure (env ∘ g) e := by
  unfold evalPure
  rw [mapConst_mapVar, eval_mapVar]

theorem mapConst_subst {β γ V W : Type*} (f : β → γ) (σ : V → ModalExpr β W) (e : ModalExpr β V) :
    (e.subst σ).mapConst f = (e.mapConst f).subst (fun v => (σ v).mapConst f) := by
  induction e <;> simp [mapConst, subst, *]

theorem guardedRight_mapConst {β γ π ι : Type*} (f : β → γ) (e : ModalExpr β (π ⊕ ι))
    (he : GuardedRight e) : GuardedRight (e.mapConst f) := by
  induction e with
  | const _ => trivial
  | var v => cases v with | inl _ => trivial | inr _ => exact False.elim he
  | top => trivial
  | bot => trivial
  | compl _ ih => exact ih he
  | inf _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
  | sup _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
  | himp _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
  | box _ _ => trivial

/-- Structural recognizer for `□(□⊥)`. -/
def isBoxBoxBot {β V : Type*} : ModalExpr β V → Bool
  | .box (.box .bot) => true
  | _ => false

/-- Structural recognizer for `□((□⊥)ᶜᶜ)` (the simplified form of `□₁⊥`). -/
def isBoxComplComplBoxBot {β V : Type*} : ModalExpr β V → Bool
  | .box (.compl (.compl (.box .bot))) => true
  | _ => false

/-- Structural recognizer for `(□⊥)ᶜ`. -/
def isComplBoxBot {β V : Type*} : ModalExpr β V → Bool
  | .compl (.box .bot) => true
  | _ => false

theorem eq_box_box_bot_of_isBoxBoxBot {β V : Type*} {e : ModalExpr β V}
    (h : isBoxBoxBot e = true) : e = .box (.box .bot) := by
  cases e with
  | box e₁ =>
    cases e₁ with
    | box e₂ =>
      cases e₂ <;> simp [isBoxBoxBot] at h ⊢
    | _ => simp [isBoxBoxBot] at h
  | _ => simp [isBoxBoxBot] at h

theorem eq_box_compl_compl_box_bot_of_isBoxComplComplBoxBot {β V : Type*} {e : ModalExpr β V}
    (h : isBoxComplComplBoxBot e = true) : e = .box (.compl (.compl (.box .bot))) := by
  cases e with
  | box e₁ =>
    cases e₁ with
    | compl e₂ =>
      cases e₂ with
      | compl e₃ =>
        cases e₃ with
        | box e₄ =>
          cases e₄ <;> simp [isBoxComplComplBoxBot] at h ⊢
        | _ => simp [isBoxComplComplBoxBot] at h
      | _ => simp [isBoxComplComplBoxBot] at h
    | _ => simp [isBoxComplComplBoxBot] at h
  | _ => simp [isBoxComplComplBoxBot] at h

theorem eq_compl_box_bot_of_isComplBoxBot {β V : Type*} {e : ModalExpr β V}
    (h : isComplBoxBot e = true) : e = .compl (.box .bot) := by
  cases e with
  | compl e₁ =>
    cases e₁ with
    | box e₂ =>
      cases e₂ <;> simp [isComplBoxBot] at h ⊢
    | _ => simp [isComplBoxBot] at h
  | _ => simp [isComplBoxBot] at h

/-- Smart constructor for `compl`, simplifying `⊤ᶜ ↦ ⊥` and `⊥ᶜ ↦ ⊤`. -/
def mkCompl {β V : Type*} : ModalExpr β V → ModalExpr β V
  | .top => .bot
  | .bot => .top
  | e => .compl e

/-- Smart constructor for `inf`, simplifying `⊤`, `⊥`, and `□(□⊥) ⊓ □((□⊥)ᶜᶜ) = □(□⊥)`. -/
def mkInf {β V : Type*} (e₁ e₂ : ModalExpr β V) : ModalExpr β V :=
  match e₁ with
  | .top => e₂
  | .bot => .bot
  | _ =>
    match e₂ with
    | .top => e₁
    | .bot => .bot
    | _ =>
      if (isBoxBoxBot e₁ && isBoxComplComplBoxBot e₂) ||
         (isBoxComplComplBoxBot e₁ && isBoxBoxBot e₂) then
        .box (.box .bot)
      else .inf e₁ e₂

/-- Smart constructor for `sup`, simplifying `⊤` and `⊥`. -/
def mkSup {β V : Type*} (e₁ e₂ : ModalExpr β V) : ModalExpr β V :=
  match e₁ with
  | .top => .top
  | .bot => e₂
  | _ =>
    match e₂ with
    | .top => .top
    | .bot => e₁
    | _ => .sup e₁ e₂

/-- Smart constructor for `himp`, simplifying `⊤`, `⊥`, and `(□⊥)ᶜ ⇨ (□⊥)ᶜ = ⊤`. -/
def mkHimp {β V : Type*} (e₁ e₂ : ModalExpr β V) : ModalExpr β V :=
  match e₁ with
  | .top => e₂
  | .bot => .top
  | _ =>
    match e₂ with
    | .top => .top
    | .bot => mkCompl e₁
    | _ => if isComplBoxBot e₁ && isComplBoxBot e₂ then .top else .himp e₁ e₂

/-- Smart constructor for `box`, simplifying `□⊤ = ⊤` and `□(□e)ᶜ = □⊥`. -/
def mkBox {β V : Type*} : ModalExpr β V → ModalExpr β V
  | .top => .top
  | .compl (.box _) => .box .bot
  | e => .box e

/-- Bottom-up Heyting-sound syntactic simplifier on `ModalExpr`. -/
def simplify {β V : Type*} : ModalExpr β V → ModalExpr β V
  | .const c => .const c
  | .var v => .var v
  | .top => .top
  | .bot => .bot
  | .compl e => mkCompl (simplify e)
  | .inf e₁ e₂ => mkInf (simplify e₁) (simplify e₂)
  | .sup e₁ e₂ => mkSup (simplify e₁) (simplify e₂)
  | .himp e₁ e₂ => mkHimp (simplify e₁) (simplify e₂)
  | .box e => mkBox (simplify e)

theorem eval_mkCompl {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (mkCompl e).eval env = (e.eval env)ᶜ := by
  cases e <;> simp [mkCompl]

theorem eval_mkInf {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (mkInf e₁ e₂).eval env = e₁.eval env ⊓ e₂.eval env := by
  unfold mkInf
  split
  · simp
  · simp
  · split
    · simp
    · simp
    · split_ifs with h
      · rcases Bool.or_eq_true_iff.mp h with h1 | h2
        · rcases Bool.and_eq_true_iff.mp h1 with ⟨ha, hb⟩
          rw [eq_box_box_bot_of_isBoxBoxBot ha,
            eq_box_compl_compl_box_bot_of_isBoxComplComplBoxBot hb]
          simpa using box_box_bot_inf_box_compl_compl_box_bot.symm
        · rcases Bool.and_eq_true_iff.mp h2 with ⟨ha, hb⟩
          rw [eq_box_compl_compl_box_bot_of_isBoxComplComplBoxBot ha,
            eq_box_box_bot_of_isBoxBoxBot hb, inf_comm]
          simpa using box_box_bot_inf_box_compl_compl_box_bot.symm
      · rfl

theorem eval_mkSup {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (mkSup e₁ e₂).eval env = e₁.eval env ⊔ e₂.eval env := by
  unfold mkSup
  split
  · simp
  · simp
  · split <;> simp

theorem eval_mkHimp {V : Type*} (env : V → α) (e₁ e₂ : ModalExpr α V) :
    (mkHimp e₁ e₂).eval env = e₁.eval env ⇨ e₂.eval env := by
  unfold mkHimp
  split
  · simp
  · simp
  · split
    · simp
    · simp [eval_mkCompl, himp_bot]
    · split_ifs with h
      · rcases Bool.and_eq_true_iff.mp h with ⟨ha, hb⟩
        rw [eq_compl_box_bot_of_isComplBoxBot ha, eq_compl_box_bot_of_isComplBoxBot hb]
        simp
      · rfl

theorem eval_mkBox {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (mkBox e).eval env = □(e.eval env) := by
  unfold mkBox
  split
  · simp [box_top]
  · simpa using (box_compl_box _).symm
  · rfl

/-- **Soundness of `ModalExpr.simplify`**: Simplification preserves evaluation identically in
every Heyting `ProvabilityAlgebra`. -/
theorem eval_simplify {V : Type*} (env : V → α) (e : ModalExpr α V) :
    (e.simplify).eval env = e.eval env := by
  induction e with
  | const _ => rfl
  | var _ => rfl
  | top => rfl
  | bot => rfl
  | compl _ ih => rw [simplify, eval_mkCompl, ih, eval_compl]
  | inf _ _ ih₁ ih₂ => rw [simplify, eval_mkInf, ih₁, ih₂, eval_inf]
  | sup _ _ ih₁ ih₂ => rw [simplify, eval_mkSup, ih₁, ih₂, eval_sup]
  | himp _ _ ih₁ ih₂ => rw [simplify, eval_mkHimp, ih₁, ih₂, eval_himp]
  | box _ ih => rw [simplify, eval_mkBox, ih, eval_box]

/-! ### Step-Simplified Computable Boxed-System & Sambin–De Jongh Solvers -/

/-- Step-simplified computable boxed-system solver: calls `ModalExpr.simplify` at every
variable-elimination step to prevent exponential formula blow-up, using `finConsFast` for
fast kernel reduction. -/
def solveBoxedExprFinOpt {β π : Type*} :
    ∀ {n : ℕ}, (Fin n → ModalExpr β (π ⊕ Fin n)) → (Fin n → ModalExpr β π)
  | 0, _ => Fin.elim0
  | _ + 1, H =>
    let elim0 : ModalExpr β (π ⊕ Fin _) :=
      mkBox (((H 0).subst (Sum.elim (fun p => .var (.inl p))
        (finConsFast .top (fun j => .var (.inr j))))).simplify)
    let H' : Fin _ → ModalExpr β (π ⊕ Fin _) := fun i =>
      ((H i.succ).subst (Sum.elim (fun p => .var (.inl p))
        (finConsFast elim0 (fun j => .var (.inr j))))).simplify
    let vSol : Fin _ → ModalExpr β π := solveBoxedExprFinOpt H'
    let x0Sol : ModalExpr β π :=
      (elim0.subst (Sum.elim (fun p => .var p) vSol)).simplify
    finConsFast x0Sol vSol

/-- `solveBoxedExprFinOpt` evaluates identically to `boxedSysFixFin` in every Heyting
`ProvabilityAlgebra`. -/
theorem eval_solveBoxedExprFinOpt_eq_boxedSysFixFin {π : Type*} :
    ∀ {n : ℕ} (H : Fin n → ModalExpr α (π ⊕ Fin n)) (envP : π → α) (i : Fin n),
      (solveBoxedExprFinOpt H i).eval envP =
        boxedSysFixFin (fun u j => (H j).eval (Sum.elim envP u)) i
  | 0, _, _, i => Fin.elim0 i
  | n + 1, H, envP, i => by
    let elim0Expr : ModalExpr α (π ⊕ Fin n) :=
      mkBox (((H 0).subst (Sum.elim (fun p => .var (.inl p))
        (finConsFast .top (fun j => .var (.inr j))))).simplify)
    let H' : Fin n → ModalExpr α (π ⊕ Fin n) := fun j =>
      ((H j.succ).subst (Sum.elim (fun p => .var (.inl p))
        (finConsFast elim0Expr (fun k => .var (.inr k))))).simplify
    have helim0 : ∀ v : Fin n → α,
        elim0Expr.eval (Sum.elim envP v) =
          □((H 0).eval (Sum.elim envP (Fin.cons ⊤ v))) := by
      intro v
      simp only [elim0Expr, eval_mkBox, eval_simplify, eval_subst, finConsFast_eq_cons]
      congr 2
      funext s
      cases s with
      | inl p => rfl
      | inr k => refine Fin.cases rfl (fun _ => rfl) k
    have hH' : (fun v j => (H' j).eval (Sum.elim envP v)) =
        (fun v j => (H j.succ).eval (Sum.elim envP
          (Fin.cons (□((H 0).eval (Sum.elim envP (Fin.cons ⊤ v)))) v))) := by
      funext v j
      simp only [H', eval_simplify, eval_subst, finConsFast_eq_cons]
      congr 1
      funext s
      cases s with
      | inl p => rfl
      | inr k =>
        refine Fin.cases ?_ (fun _ => rfl) k
        exact helim0 v
    have hIH : ∀ j : Fin n, (solveBoxedExprFinOpt H' j).eval envP =
        boxedSysFixFin (fun v k => (H k.succ).eval (Sum.elim envP
          (Fin.cons (□((H 0).eval (Sum.elim envP (Fin.cons ⊤ v)))) v))) j := by
      intro j
      rw [eval_solveBoxedExprFinOpt_eq_boxedSysFixFin H' envP j, hH']
    refine Fin.cases ?_ ?_ i
    · change ((elim0Expr.subst
        (Sum.elim (fun p => .var p) (solveBoxedExprFinOpt H'))).simplify).eval envP =
        □((H 0).eval (Sum.elim envP (Fin.cons ⊤ (boxedSysFixFin _))))
      rw [eval_simplify, eval_subst]
      have hsub :
          (fun s => (Sum.elim (fun p => .var (α := α) p) (solveBoxedExprFinOpt H') s).eval envP) =
          Sum.elim envP (fun j => (solveBoxedExprFinOpt H' j).eval envP) := by
        funext s; cases s <;> rfl
      rw [hsub, helim0]
      congr 2
      funext s
      cases s with
      | inl p => rfl
      | inr k => exact Fin.cases rfl (fun j => hIH j) k
    · intro j
      simpa [solveBoxedExprFinOpt, boxedSysFixFin, elim0Expr, H', finConsFast_eq_cons]
        using hIH j

theorem eval_solveBoxedExprFinOpt {π : Type*} {n : ℕ}
    (H : Fin n → ModalExpr α (π ⊕ Fin n)) (envP : π → α) (i : Fin n) :
    (solveBoxedExprFinOpt H i).eval envP =
      □((H i).eval (Sum.elim envP (fun j => (solveBoxedExprFinOpt H j).eval envP))) := by
  have hH : BoxdotLipSys (fun (u : Fin n → α) (j : Fin n) => (H j).eval (Sum.elim envP u)) :=
    boxdotLipSys_iff.mpr fun j => eval_boxdotLipRight (H j) envP
  have hfix := boxedSysFixFin_eq hH i
  have heq : (fun j => (solveBoxedExprFinOpt H j).eval envP) =
      boxedSysFixFin (fun u j => (H j).eval (Sum.elim envP u)) :=
    funext fun j => eval_solveBoxedExprFinOpt_eq_boxedSysFixFin H envP j
  rw [eval_solveBoxedExprFinOpt_eq_boxedSysFixFin H envP i, heq]
  exact hfix

/-- `mapConst` commutes with `mkCompl`, `mkInf`, `mkSup`, `mkHimp`, `mkBox`, and `simplify`. -/
theorem mapConst_isBoxBoxBot {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    isBoxBoxBot (e.mapConst f) = isBoxBoxBot e := by
  cases e with
  | box e₁ =>
    cases e₁ with
    | box e₂ => cases e₂ <;> rfl
    | _ => rfl
  | _ => rfl

theorem mapConst_isBoxComplComplBoxBot {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    isBoxComplComplBoxBot (e.mapConst f) = isBoxComplComplBoxBot e := by
  cases e with
  | box e₁ =>
    cases e₁ with
    | compl e₂ =>
      cases e₂ with
      | compl e₃ =>
        cases e₃ with
        | box e₄ => cases e₄ <;> rfl
        | _ => rfl
      | _ => rfl
    | _ => rfl
  | _ => rfl

theorem mapConst_isComplBoxBot {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    isComplBoxBot (e.mapConst f) = isComplBoxBot e := by
  cases e with
  | compl e₁ =>
    cases e₁ with
    | box e₂ => cases e₂ <;> rfl
    | _ => rfl
  | _ => rfl

theorem mapConst_mkCompl {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    (mkCompl e).mapConst f = mkCompl (e.mapConst f) := by
  cases e <;> rfl

theorem mapConst_mkInf {β γ V : Type*} (f : β → γ) (e₁ e₂ : ModalExpr β V) :
    (mkInf e₁ e₂).mapConst f = mkInf (e₁.mapConst f) (e₂.mapConst f) := by
  have h1 := mapConst_isBoxBoxBot f e₁
  have h2 := mapConst_isBoxBoxBot f e₂
  have h3 := mapConst_isBoxComplComplBoxBot f e₁
  have h4 := mapConst_isBoxComplComplBoxBot f e₂
  unfold mkInf
  cases e₁ <;> cases e₂ <;>
    first
    | rfl
    | (dsimp only; rw [h1, h2, h3, h4]; split_ifs <;> rfl)

theorem mapConst_mkSup {β γ V : Type*} (f : β → γ) (e₁ e₂ : ModalExpr β V) :
    (mkSup e₁ e₂).mapConst f = mkSup (e₁.mapConst f) (e₂.mapConst f) := by
  cases e₁ <;> cases e₂ <;> rfl

theorem mapConst_mkHimp {β γ V : Type*} (f : β → γ) (e₁ e₂ : ModalExpr β V) :
    (mkHimp e₁ e₂).mapConst f = mkHimp (e₁.mapConst f) (e₂.mapConst f) := by
  have h1 := mapConst_isComplBoxBot f e₁
  have h2 := mapConst_isComplBoxBot f e₂
  unfold mkHimp
  cases e₁ <;> cases e₂ <;>
    first
    | rfl
    | (dsimp only; rw [h1, h2]; split_ifs <;> rfl)

theorem mapConst_mkBox {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    (mkBox e).mapConst f = mkBox (e.mapConst f) := by
  cases e with
  | compl e₁ => cases e₁ <;> rfl
  | _ => rfl

theorem mapConst_simplify {β γ V : Type*} (f : β → γ) (e : ModalExpr β V) :
    (e.simplify).mapConst f = (e.mapConst f).simplify := by
  induction e with
  | const _ | var _ | top | bot => rfl
  | compl _ ih => rw [simplify, mapConst_mkCompl, ih]; rfl
  | inf _ _ ih₁ ih₂ => rw [simplify, mapConst_mkInf, ih₁, ih₂]; rfl
  | sup _ _ ih₁ ih₂ => rw [simplify, mapConst_mkSup, ih₁, ih₂]; rfl
  | himp _ _ ih₁ ih₂ => rw [simplify, mapConst_mkHimp, ih₁, ih₂]; rfl
  | box _ ih => rw [simplify, mapConst_mkBox, ih]; rfl

/-- **Step-Simplified Computable `Fin`-Indexed Sambin–De Jongh Compiler**:
Computes simplified closed-form fixed-point formulas for any `n`-equation guarded system
`E : Fin n → ModalExpr β (π ⊕ Fin n)` (working uniformly for both algebra-specific `β = α`
and pure constant-free `β = Empty`!). -/
def sambinDeJonghFinOpt {β π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr β (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i)) :
    Fin n → ModalExpr β π :=
  fun i => (sambinDeJonghCore solveBoxedExprFinOpt E hE (finBoxEquiv E) i).simplify

theorem eval_sambinDeJonghFinOpt {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr α (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) (i : Fin n) :
    (sambinDeJonghFinOpt E hE i).eval envP =
      (E i).eval (Sum.elim envP (fun j => (sambinDeJonghFinOpt E hE j).eval envP)) := by
  have hcore := eval_sambinDeJonghCore solveBoxedExprFinOpt E hE (finBoxEquiv E) envP
    (fun Hfin j => eval_solveBoxedExprFinOpt Hfin envP j) i
  have hsimp : (fun j => (sambinDeJonghFinOpt E hE j).eval envP) =
      (fun j => (sambinDeJonghCore solveBoxedExprFinOpt E hE (finBoxEquiv E) j).eval envP) := by
    funext j
    exact eval_simplify envP _
  rw [sambinDeJonghFinOpt, eval_simplify, hsimp]
  exact hcore

theorem sambinDeJonghFinOpt_unique {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr α (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) {y : Fin n → α}
    (hy : ∀ i, y i = (E i).eval (Sum.elim envP y)) :
    ∀ i, y i = (sambinDeJonghFinOpt E hE i).eval envP := by
  have hmod : ModalizedSys (fun (x : Fin n → α) (i : Fin n) => (E i).eval (Sum.elim envP x)) :=
    modalizedSys_iff.mpr fun i => eval_modalizedRight_of_guarded (hE i) envP
  have huniq := modalizedSys_unique_fix hmod
    (funext fun i => (hy i).symm)
    (funext fun i => (eval_sambinDeJonghFinOpt E hE envP i).symm)
  intro i
  exact congrFun huniq i

/-- Pure constant-free soundness: evaluating `sambinDeJonghFinOpt` on a pure `ModalExpr Empty`
system in *any* Heyting `ProvabilityAlgebra α` solves the system! -/
theorem evalPure_solveBoxedExprFinOpt {π : Type*} {n : ℕ}
    (H : Fin n → ModalExpr Empty (π ⊕ Fin n)) (envP : π → α) (i : Fin n) :
    evalPure envP (solveBoxedExprFinOpt H i) =
      □(evalPure (Sum.elim envP (fun j => evalPure envP (solveBoxedExprFinOpt H j))) (H i)) := by
  let emb : Empty → α := Empty.elim
  have hmap : ∀ {m : ℕ} (K : Fin m → ModalExpr Empty (π ⊕ Fin m)) (j : Fin m),
      (solveBoxedExprFinOpt K j).mapConst emb =
        solveBoxedExprFinOpt (fun k => (K k).mapConst emb) j := by
    intro m
    induction m with
    | zero => intro _ j; exact Fin.elim0 j
    | succ m ih =>
      intro K j
      have h0 :
          (mkBox (((K 0).subst (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
            (finConsFast ModalExpr.top (fun k => ModalExpr.var (Sum.inr k))))).simplify)).mapConst
              emb =
          mkBox ((((K 0).mapConst emb).subst (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
            (finConsFast ModalExpr.top (fun k => ModalExpr.var (Sum.inr k))))).simplify) := by
        rw [mapConst_mkBox, mapConst_simplify, mapConst_subst]
        congr 3
        funext s
        cases s with
        | inl _ => rfl
        | inr k => cases k with | mk v hv => cases v <;> rfl
      have htail : ∀ l : Fin m,
          (((K l.succ).subst (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
            (finConsFast (mkBox (((K 0).subst (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
              (finConsFast ModalExpr.top (fun k => ModalExpr.var (Sum.inr k))))).simplify))
              (fun k => ModalExpr.var (Sum.inr k))))).simplify).mapConst emb =
          (((K l.succ).mapConst emb).subst (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
            (finConsFast (mkBox ((((K 0).mapConst emb).subst
              (Sum.elim (fun p => ModalExpr.var (Sum.inl p))
                (finConsFast ModalExpr.top (fun k => ModalExpr.var (Sum.inr k))))).simplify))
              (fun k => ModalExpr.var (Sum.inr k))))).simplify := by
        intro l
        rw [mapConst_simplify, mapConst_subst]
        congr 2
        funext s
        cases s with
        | inl _ => rfl
        | inr k =>
          cases k with
          | mk v hv =>
            cases v with
            | zero => exact h0
            | succ _ => rfl
      cases j with
      | mk v hv =>
        cases v with
        | zero =>
          change (((mkBox _).subst _).simplify).mapConst emb =
            ((mkBox _).subst _).simplify
          rw [mapConst_simplify, mapConst_subst, h0]
          congr 2
          funext s
          cases s with
          | inl _ => rfl
          | inr k =>
            simp only [Sum.elim_inr]
            rw [ih]
            exact congrFun (congrArg solveBoxedExprFinOpt (funext htail)) k
        | succ v' =>
          change (solveBoxedExprFinOpt _ ⟨v', _⟩).mapConst emb =
            solveBoxedExprFinOpt _ ⟨v', _⟩
          rw [ih]
          exact congrFun (congrArg solveBoxedExprFinOpt (funext htail)) ⟨v', _⟩
  have hev := eval_solveBoxedExprFinOpt (fun k => (H k).mapConst emb) envP i
  have hfn : (fun j => ((solveBoxedExprFinOpt H j).mapConst emb).eval envP) =
      (fun j => (solveBoxedExprFinOpt (fun k => (H k).mapConst emb) j).eval envP) := by
    funext j; rw [hmap]
  unfold evalPure
  change ((solveBoxedExprFinOpt H i).mapConst emb).eval envP =
    □(((H i).mapConst emb).eval (Sum.elim envP
      (fun j => ((solveBoxedExprFinOpt H j).mapConst emb).eval envP)))
  rw [hmap, hev, ← hfn]

theorem evalPure_sambinDeJonghCore {ι : Type*} {π : Type*} {m : ℕ}
    (E : ι → ModalExpr Empty (π ⊕ ι)) (hE : ∀ i, GuardedRight (E i))
    (eqv : ((i : ι) × BoxIdx (E i)) ≃ Fin m) (envP : π → α) (i : ι) :
    evalPure envP (sambinDeJonghCore solveBoxedExprFinOpt E hE eqv i) =
      evalPure (Sum.elim envP
        (fun j => evalPure envP (sambinDeJonghCore solveBoxedExprFinOpt E hE eqv j))) (E i) := by
  -- Transport along `mapConst Empty.elim` directly via `eval_sambinDeJonghCore`!
  let κ := (i : ι) × BoxIdx (E i)
  let G : ι → ModalExpr Empty (π ⊕ κ) := fun j =>
    (skeleton (E j) (hE j)).mapVar (Sum.map id (Sigma.mk j))
  let H : κ → ModalExpr Empty (π ⊕ κ) := fun k =>
    (boxInner (E k.1) k.2).subst (Sum.elim (fun p => .var (.inl p)) G)
  let Hfin : Fin m → ModalExpr Empty (π ⊕ Fin m) := fun j =>
    (H (eqv.symm j)).mapVar (Sum.map id eqv)
  let Ufin : Fin m → ModalExpr Empty π := solveBoxedExprFinOpt Hfin
  let U : κ → ModalExpr Empty π := fun k => Ufin (eqv k)
  let X : ι → α := fun j => evalPure envP (sambinDeJonghCore solveBoxedExprFinOpt E hE eqv j)
  have hX_def : ∀ j, X j = evalPure (Sum.elim envP (fun k => evalPure envP (U k))) (G j) := by
    intro j
    change (((G j).subst (Sum.elim (fun p => .var p) U)).mapConst Empty.elim).eval envP = _
    rw [mapConst_subst, eval_subst]
    congr 1
    funext s; cases s <;> rfl
  have hU_eq : ∀ k : κ,
      evalPure envP (U k) = □(evalPure (Sum.elim envP X) (boxInner (E k.1) k.2)) := by
    intro k
    have hfin := evalPure_solveBoxedExprFinOpt (α := α) Hfin envP (eqv k)
    change evalPure envP (Ufin (eqv k)) = _
    rw [hfin]
    have hcomp : (Sum.elim envP (fun j => evalPure envP (Ufin j)) ∘ Sum.map id eqv) =
        Sum.elim envP (fun k' => evalPure envP (U k')) := by
      funext s; cases s <;> rfl
    simp only [Hfin, eqv.symm_apply_apply, evalPure_mapVar]
    change □(evalPure (Sum.elim envP (fun j => evalPure envP (Ufin j)) ∘ Sum.map id eqv) (H k)) = _
    rw [hcomp]
    unfold evalPure
    simp only [H, mapConst_subst, eval_subst]
    congr 2
    funext s
    cases s with
    | inl p => rfl
    | inr j => exact (hX_def j).symm
  have hskel : ∀ (e : ModalExpr Empty (π ⊕ ι)) (hg : GuardedRight e),
      evalPure (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e b))))
        (skeleton e hg) = evalPure (Sum.elim envP X) e := by
    intro e hg
    induction e with
    | const c => exact Empty.elim c
    | var v => cases v with | inl _ => rfl | inr _ => exact False.elim hg
    | top => rfl
    | bot => rfl
    | compl _ ih => exact congrArg (fun x : α => xᶜ) (ih hg)
    | inf e₁ e₂ ih₁ ih₂ =>
      have h1 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.inf e₁ e₂) b))) ∘ Sum.map id Sum.inl) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₁ b))) := by
        funext s; cases s <;> rfl
      have h2 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.inf e₁ e₂) b))) ∘ Sum.map id Sum.inr) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₂ b))) := by
        funext s; cases s <;> rfl
      simp only [skeleton, evalPure_inf, evalPure_mapVar]
      rw [h1, h2]
      exact congrArg₂ (· ⊓ ·) (ih₁ hg.1) (ih₂ hg.2)
    | sup e₁ e₂ ih₁ ih₂ =>
      have h1 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.sup e₁ e₂) b))) ∘ Sum.map id Sum.inl) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₁ b))) := by
        funext s; cases s <;> rfl
      have h2 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.sup e₁ e₂) b))) ∘ Sum.map id Sum.inr) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₂ b))) := by
        funext s; cases s <;> rfl
      simp only [skeleton, evalPure_sup, evalPure_mapVar]
      rw [h1, h2]
      exact congrArg₂ (· ⊔ ·) (ih₁ hg.1) (ih₂ hg.2)
    | himp e₁ e₂ ih₁ ih₂ =>
      have h1 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.himp e₁ e₂) b))) ∘ Sum.map id Sum.inl) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₁ b))) := by
        funext s; cases s <;> rfl
      have h2 : (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X)
          (boxInner (ModalExpr.himp e₁ e₂) b))) ∘ Sum.map id Sum.inr) =
          Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner e₂ b))) := by
        funext s; cases s <;> rfl
      simp only [skeleton, evalPure_himp, evalPure_mapVar]
      rw [h1, h2]
      exact congrArg₂ (· ⇨ ·) (ih₁ hg.1) (ih₂ hg.2)
    | box _ _ => rfl
  calc
    evalPure envP (sambinDeJonghCore solveBoxedExprFinOpt E hE eqv i) = X i := rfl
    _ = evalPure (Sum.elim envP (fun k => evalPure envP (U k))) (G i) := hX_def i
    _ = evalPure (Sum.elim envP (fun b => evalPure envP (U ⟨i, b⟩))) (skeleton (E i) (hE i)) := by
      unfold evalPure
      simp only [G, mapConst_mapVar, eval_mapVar]
      congr 1
      funext s; cases s <;> rfl
    _ = evalPure (Sum.elim envP (fun b => □(evalPure (Sum.elim envP X) (boxInner (E i) b))))
          (skeleton (E i) (hE i)) := by
      congr 1
      funext s
      cases s with
      | inl _ => rfl
      | inr b => exact hU_eq ⟨i, b⟩
    _ = evalPure (Sum.elim envP X) (E i) := hskel (E i) (hE i)

/-- **Universal Soundness of Pure `sambinDeJonghFinOpt`**: Any pure `ModalExpr Empty` system
compiled ONCE by `sambinDeJonghFinOpt` evaluates to the simultaneous fixed point in *every*
Heyting `ProvabilityAlgebra α`. -/
theorem evalPure_sambinDeJonghFinOpt {π : Type*} {n : ℕ}
    (E : Fin n → ModalExpr Empty (π ⊕ Fin n)) (hE : ∀ i, GuardedRight (E i))
    (envP : π → α) (i : Fin n) :
    evalPure envP (sambinDeJonghFinOpt E hE i) =
      evalPure (Sum.elim envP (fun j => evalPure envP (sambinDeJonghFinOpt E hE j))) (E i) := by
  have hcore := evalPure_sambinDeJonghCore (α := α) E hE (finBoxEquiv E) envP i
  have hsimp : (fun j => evalPure envP (sambinDeJonghFinOpt E hE j)) =
      (fun j => evalPure envP (sambinDeJonghCore solveBoxedExprFinOpt E hE (finBoxEquiv E) j)) := by
    funext j
    unfold evalPure sambinDeJonghFinOpt
    rw [mapConst_simplify, eval_simplify]
  rw [hsimp]
  unfold evalPure sambinDeJonghFinOpt
  rw [mapConst_simplify, eval_simplify]
  exact hcore

/-- Step-simplified computable single-variable Sambin–De Jongh compiler. -/
def sambinDeJonghSingleOpt {β π : Type*}
    (e : ModalExpr β (π ⊕ Unit)) (he : GuardedRight e) : ModalExpr β π :=
  (sambinDeJonghCore solveBoxedExprFinOpt (fun _ : Unit => e) (fun _ => he)
    (unitBoxEquiv e) ()).simplify

theorem evalPure_sambinDeJonghSingleOpt {π : Type*}
    (e : ModalExpr Empty (π ⊕ Unit)) (he : GuardedRight e) (envP : π → α) :
    evalPure envP (sambinDeJonghSingleOpt e he) =
      evalPure (Sum.elim envP (fun _ => evalPure envP (sambinDeJonghSingleOpt e he))) e := by
  have hcore := evalPure_sambinDeJonghCore (α := α) (fun _ : Unit => e) (fun _ => he)
    (unitBoxEquiv e) envP ()
  have hsimp : (fun _ : Unit => evalPure envP (sambinDeJonghSingleOpt e he)) =
      (fun j : Unit => evalPure envP
        (sambinDeJonghCore solveBoxedExprFinOpt (fun _ : Unit => e) (fun _ => he)
          (unitBoxEquiv e) j)) := by
    funext u; cases u
    unfold evalPure sambinDeJonghSingleOpt
    rw [mapConst_simplify, eval_simplify]
  rw [hsimp]
  unfold evalPure sambinDeJonghSingleOpt
  rw [mapConst_simplify, eval_simplify]
  exact hcore

end ModalExpr

/-! ### Bare-`rfl` Kernel-Compiled Multi-Variable Fixed-Point Benchmarks -/

section KernelBenchmarks

open ModalExpr

/-- **Benchmark 1 (2-Box Equation, Bare `rfl`)**:
`x = (□x)ᶜ ⊓ □(xᶜ)` compiles directly by kernel `rfl` to `(□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ)`. -/
def twoBoxExpr : ModalExpr Empty (Empty ⊕ Unit) :=
  .inf (.compl (.box (.var (.inr ())))) (.box (.compl (.var (.inr ()))))

theorem twoBox_compiled_rfl :
    sambinDeJonghSingleOpt twoBoxExpr ⟨trivial, trivial⟩ =
      .inf (.compl (.box .bot)) (.box (.compl (.compl (.box .bot)))) := rfl

/-- Universal corollary (from `twoBox_compiled_rfl` + `evalPure_sambinDeJonghSingleOpt`):
`(□⊥)ᶜ ⊓ □((□⊥)ᶜᶜ)` is a fixed point of `x ↦ (□x)ᶜ ⊓ □(xᶜ)` in *every* Heyting
`ProvabilityAlgebra`! -/
theorem twoBox_eval_from_compiler :
    ((□(⊥ : α))ᶜ ⊓ □(((□(⊥ : α))ᶜ)ᶜ)) =
      (□((□(⊥ : α))ᶜ ⊓ □(((□(⊥ : α))ᶜ)ᶜ)))ᶜ ⊓
      □(((□(⊥ : α))ᶜ ⊓ □(((□(⊥ : α))ᶜ)ᶜ))ᶜ) := by
  have h := evalPure_sambinDeJonghSingleOpt (α := α) twoBoxExpr ⟨trivial, trivial⟩ Empty.elim
  rw [twoBox_compiled_rfl] at h
  simpa [twoBoxExpr] using h

/-- **Benchmark 2 (`FairBot` vs `FairBot`, Bare `rfl`)**:
`x₀ = □(x₀ ⇨ x₁)`, `x₁ = □(x₁ ⇨ x₀)` compiles directly by kernel `rfl` to `(⊤, ⊤)`. -/
def fairVsFairExpr : Fin 2 → ModalExpr Empty (Empty ⊕ Fin 2)
  | ⟨0, _⟩ => .box (.himp (.var (.inr 0)) (.var (.inr 1)))
  | ⟨1, _⟩ => .box (.himp (.var (.inr 1)) (.var (.inr 0)))

theorem fairVsFair_guarded : ∀ i : Fin 2, GuardedRight (fairVsFairExpr i)
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial

theorem fairVsFair_compiled_rfl :
    sambinDeJonghFinOpt fairVsFairExpr fairVsFair_guarded 0 = .top ∧
    sambinDeJonghFinOpt fairVsFairExpr fairVsFair_guarded 1 = .top :=
  ⟨rfl, rfl⟩

/-- **Benchmark 3 (`MasochistBot` vs `FairBot`, Bare `rfl`)**:
`MB = □(FBᶜ)`, `FB = □(FB ⇨ MB)` compiles directly by kernel `rfl` to `(□⊥, □(□⊥))`. -/
def masochistVsFairExpr : Fin 2 → ModalExpr Empty (Empty ⊕ Fin 2)
  | ⟨0, _⟩ => .box (.compl (.var (.inr 1)))
  | ⟨1, _⟩ => .box (.himp (.var (.inr 1)) (.var (.inr 0)))

theorem masochistVsFair_guarded : ∀ i : Fin 2, GuardedRight (masochistVsFairExpr i)
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial

theorem masochistVsFair_compiled_rfl :
    sambinDeJonghFinOpt masochistVsFairExpr masochistVsFair_guarded 0 = .box .bot ∧
    sambinDeJonghFinOpt masochistVsFairExpr masochistVsFair_guarded 1 = .box (.box .bot) :=
  ⟨rfl, rfl⟩

/-- **Benchmark 4 (3-Player Cyclic `FairBot` Ring, Bare `rfl`)**:
`x₀ = □(x₀ ⇨ x₁)`, `x₁ = □(x₁ ⇨ x₂)`, `x₂ = □(x₂ ⇨ x₀)` compiles directly by kernel `rfl`
to `(⊤, ⊤, ⊤)`. -/
def cyclic3Expr : Fin 3 → ModalExpr Empty (Empty ⊕ Fin 3)
  | ⟨0, _⟩ => .box (.himp (.var (.inr 0)) (.var (.inr 1)))
  | ⟨1, _⟩ => .box (.himp (.var (.inr 1)) (.var (.inr 2)))
  | ⟨2, _⟩ => .box (.himp (.var (.inr 2)) (.var (.inr 0)))

theorem cyclic3_guarded : ∀ i : Fin 3, GuardedRight (cyclic3Expr i)
  | ⟨0, _⟩ => trivial
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => trivial

theorem cyclic3_compiled_rfl :
    sambinDeJonghFinOpt cyclic3Expr cyclic3_guarded 0 = .top ∧
    sambinDeJonghFinOpt cyclic3Expr cyclic3_guarded 1 = .top ∧
    sambinDeJonghFinOpt cyclic3Expr cyclic3_guarded 2 = .top :=
  ⟨rfl, rfl, rfl⟩

/-- **Benchmark 5 (`PrudentBot` vs `MasochistBot` vs `DefectBot` Coupled Arena, Bare `rfl`)**:
Variables `(0, 1, 2, 3) = (PB vs MB, MB vs PB, MB vs DB, DB vs MB)`:
- `PB vs MB = □(MB vs PB) ⊓ □₁((MB vs DB)ᶜ)`
- `MB vs PB = □((PB vs MB)ᶜ)`
- `MB vs DB = □((DB vs MB)ᶜ)`
- `DB vs MB = ⊥`
Compiles directly by kernel `rfl` to `(□(□⊥), □⊥, ⊤, ⊥)`! -/
def prudentVsMasochistExpr : Fin 4 → ModalExpr Empty (Empty ⊕ Fin 4)
  | ⟨0, _⟩ => .inf (.box (.var (.inr 1))) (.boxCon (.compl (.var (.inr 2))))
  | ⟨1, _⟩ => .box (.compl (.var (.inr 0)))
  | ⟨2, _⟩ => .box (.compl (.var (.inr 3)))
  | ⟨3, _⟩ => .bot

theorem prudentVsMasochist_guarded : ∀ i : Fin 4, GuardedRight (prudentVsMasochistExpr i)
  | ⟨0, _⟩ => ⟨trivial, trivial⟩
  | ⟨1, _⟩ => trivial
  | ⟨2, _⟩ => trivial
  | ⟨3, _⟩ => trivial

theorem prudentVsMasochist_compiled_rfl :
    sambinDeJonghFinOpt prudentVsMasochistExpr prudentVsMasochist_guarded 0 = .box (.box .bot) ∧
    sambinDeJonghFinOpt prudentVsMasochistExpr prudentVsMasochist_guarded 1 = .box .bot ∧
    sambinDeJonghFinOpt prudentVsMasochistExpr prudentVsMasochist_guarded 2 = .top ∧
    sambinDeJonghFinOpt prudentVsMasochistExpr prudentVsMasochist_guarded 3 = .bot :=
  ⟨rfl, rfl, rfl, rfl⟩

/-! ### Benchmark 6: Full Computable 36-Variable, 30-Box `CanonicalBot` Arena (`Fin 36`) -/

open Rati.Modal.Agents Rati.Modal.MultiAgents

/-- Computable encoding `CanonicalBot ≃ Fin 6`. -/
def canonicalBotEquivFin6 : CanonicalBot ≃ Fin 6 where
  toFun
    | .cooperate => 0
    | .defect => 1
    | .fair => 2
    | .prudent => 3
    | .troll => 4
    | .masochist => 5
  invFun
    | ⟨0, _⟩ => .cooperate
    | ⟨1, _⟩ => .defect
    | ⟨2, _⟩ => .fair
    | ⟨3, _⟩ => .prudent
    | ⟨4, _⟩ => .troll
    | ⟨5, _⟩ => .masochist
  left_inv b := by cases b <;> rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl

/-- Computable encoding `CanonicalBot × CanonicalBot ≃ Fin 36`. -/
def canonicalPairEquivFin36 : (CanonicalBot × CanonicalBot) ≃ Fin 36 :=
  (Equiv.prodCongr canonicalBotEquivFin6 canonicalBotEquivFin6).trans finProdFinEquiv

/-- The pure 36-equation guarded `Fin 36` system for the full 6-bot `CanonicalBot` arena. -/
def canonicalArenaFin36 : Fin 36 → ModalExpr Empty (Empty ⊕ Fin 36) := fun idx =>
  let p := canonicalPairEquivFin36.symm idx
  ((canonicalArenaSpec (α := Empty)).spec p.1 p.2).mapVar (Sum.map id canonicalPairEquivFin36)

theorem canonicalArenaFin36_guarded :
    ∀ idx : Fin 36, GuardedRight (canonicalArenaFin36 idx) := by
  intro idx
  change GuardedRight
    (((canonicalArenaSpec (α := Empty)).spec _ _).mapVar (Sum.map id canonicalPairEquivFin36))
  have h : ∀ {β γ : Type} (f : β → γ) (e : ModalExpr Empty (Empty ⊕ β)),
      GuardedRight e → GuardedRight (e.mapVar (Sum.map id f)) := by
    intro β γ f e he
    induction e with
    | const c => exact Empty.elim c
    | var v => cases v with | inl p => trivial | inr _ => exact False.elim he
    | top => trivial
    | bot => trivial
    | compl _ ih => exact ih he
    | inf _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
    | sup _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
    | himp _ _ ih₁ ih₂ => exact ⟨ih₁ he.1, ih₂ he.2⟩
    | box _ _ => trivial
  exact h canonicalPairEquivFin36 _ ((canonicalArenaSpec (α := Empty)).guarded _ _)

/-- **Pure Computable 6-Bot Arena Compiler**: Synthesizes all 36 closed-form pure modal
formulas (`ModalExpr Empty Empty`) of the 6-bot `CanonicalBot` arena purely computably
(zero classical choice, zero `Fintype.equivFin`, zero algebra parameter). -/
def canonicalCoopExprOpt (A B : CanonicalBot) : ModalExpr Empty Empty :=
  sambinDeJonghFinOpt canonicalArenaFin36 canonicalArenaFin36_guarded
    (canonicalPairEquivFin36 (A, B))

/-- **Exact Universal Semantic Agreement**: Evaluating the computably compiled 36-formula
pure system `canonicalCoopExprOpt` in *any* Heyting `ProvabilityAlgebra α` recovers
`Rati.Modal.Agents.canonicalCoop` identically! -/
theorem evalPure_canonicalCoopExprOpt_eq (A B : CanonicalBot) :
    evalPure (α := α) Empty.elim (canonicalCoopExprOpt A B) = canonicalCoop A B := by
  let coop : CanonicalBot → CanonicalBot → α :=
    fun X Y => evalPure (α := α) Empty.elim (canonicalCoopExprOpt X Y)
  have hspec : ∀ X Y, coop X Y =
      (canonicalArenaSpec.spec X Y).eval (Sum.elim Empty.elim (Function.uncurry coop)) := by
    intro X Y
    have h := evalPure_sambinDeJonghFinOpt (α := α) canonicalArenaFin36 canonicalArenaFin36_guarded
      Empty.elim (canonicalPairEquivFin36 (X, Y))
    have hcan_map : ((canonicalArenaSpec (α := Empty)).spec X Y).mapConst Empty.elim =
        (canonicalArenaSpec (α := α)).spec X Y := by
      cases X <;> rfl
    change coop X Y = _
    dsimp only [coop, canonicalCoopExprOpt] at h ⊢
    rw [h]
    unfold evalPure
    simp only [canonicalArenaFin36, Equiv.symm_apply_apply, mapConst_mapVar, eval_mapVar,
      hcan_map]
    congr 1
    funext s
    cases s with
    | inl e => exact Empty.elim e
    | inr p => rfl
  have heq : coop = canonicalCoop :=
    (realizeAgentArena_unique canonicalArenaSpec hspec).trans realizeAgentArena_canonical_eq
  exact congrFun (congrFun heq A) B

end KernelBenchmarks

end Rati.Modal.ProvabilityAlgebra
