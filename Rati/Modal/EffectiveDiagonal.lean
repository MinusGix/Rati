/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.IntensionalBoundedLob

/-!
# Concrete Self-Referential Unquotiented Model & Effective Bounded Diagonal Lemma

In `Rati.Modal.IntensionalBoundedLob`, the abstract theorems `intensional_bounded_lob` and
`intensional_boundedFairBot_coop` take the diagonal sentence `ψ` or FairBot sentences `C_A, C_B`
as hypotheses. This module constructs a **concrete, sound, consistent, unquotiented
`IntensionalBoundedSystem`** (`DiagForm`, `DiagProof`) with built-in guarded multi-variable
self-reference (`DiagForm.fix`), discharging those existence hypotheses constructively!

## Main definitions & results

1. **Unquotiented Guarded Self-Referential Syntax (`DiagForm`, `OpenTmpl`, `GuardedTmpl`)**:
   * `DiagForm.fix sys i` represents the `i`-th component of an `n`-variable mutually
     self-referential system `sys : Fin n → GuardedTmpl n` where every self-reference lies
     strictly beneath a bounded provability box `□⟨k⟩`.
2. **Resource-Graded Hilbert System (`DiagProof`) & Reflective Semantics (`DiagForm.eval`)**:
   * Full `IntensionalBoundedSystem DiagForm` instance with cost-1 diagonal unfolding axioms
     (`fixElim`, `fixIntro`).
   * **Soundness (`DiagProof.sound`)** and **Consistency (`DiagProof.consistent`)**: guardedness
     makes `DiagForm.eval` well-founded without quotienting, proving `∀ k, ¬ DiagProof k .bot`.
3. **Constructive Effective Bounded Diagonal Lemma & Hypothesis-Free Bounded Löb**:
   * `lobDiag N φ` constructively builds `ψ ↔ (□⟨N⟩ ψ ⟶ φ)` at cost `1`
     (`effective_bounded_diagonal_lemma`).
   * `diagProof_bounded_lob` & `diagProof_parametric_bounded_lob`: hypothesis-free Bounded Löb
     and Parametric Bounded Löb inside `DiagProof` (no assumed `ψ`!).
4. **Constructive Bounded `FairBot`s & Sharp 2-Agent Phase Separation**:
   * `boundedFairBotA N M` and `boundedFairBotB N M` constructively realize 2-agent bounded
     FairBots with budgets `(N, M)`, plus 3-player cyclic bounded FairBots (`boundedCyclic3`).
   * **Cooperation Regime (`diagProof_boundedFairBot_coop`, `diagProof_boundedCyclic3_coop`)**:
     For `N ≥ 36` and `M ≥ N + 9`, both 2-agent FairBots provably cooperate (and evaluate to
     `True` in the standard model); similarly for the 3-player bounded ring with a single
     verification level!
   * **Failure Regime (`diagProof_boundedFairBot_A_defects_below_five`,
     `diagProof_boundedFairBot_mutual_defection_below_five`,
     `diagProof_boundedFairBot_phase_separation`)**:
     For any `N < 5`, `boundedFairBotA N M` strictly defects regardless of how large `M` is;
     for `N < 5 ∧ M < 5`, both strictly defect (`(4, 4)` mutually defect while `(40, 50)`
     mutually cooperate in the exact same consistent system!).
-/

namespace Rati.Modal.Intensional

/-! ### 1. Unquotiented Self-Referential Syntax (`DiagForm`, `OpenTmpl`, `GuardedTmpl`) -/

mutual
  /-- Unquotiented bounded-provability formulas with built-in guarded `n`-variable mutual
  self-reference (`fix`). -/
  inductive DiagForm : Type
    | atom : ℕ → DiagForm
    | top : DiagForm
    | bot : DiagForm
    | imp : DiagForm → DiagForm → DiagForm
    | box : ℕ → DiagForm → DiagForm
    | fix : {n : ℕ} → (Fin n → GuardedTmpl n) → Fin n → DiagForm

  /-- Open formula template with `n` free variables (allowed inside `□⟨k⟩`). -/
  inductive OpenTmpl : ℕ → Type
    | var : {n : ℕ} → Fin n → OpenTmpl n
    | lit : {n : ℕ} → DiagForm → OpenTmpl n
    | top : {n : ℕ} → OpenTmpl n
    | bot : {n : ℕ} → OpenTmpl n
    | imp : {n : ℕ} → OpenTmpl n → OpenTmpl n → OpenTmpl n
    | box : {n : ℕ} → ℕ → OpenTmpl n → OpenTmpl n

  /-- Guarded formula template with `n` variables where every variable occurrence lies beneath
  at least one bounded provability box `□⟨k⟩`. -/
  inductive GuardedTmpl : ℕ → Type
    | lit : {n : ℕ} → DiagForm → GuardedTmpl n
    | top : {n : ℕ} → GuardedTmpl n
    | bot : {n : ℕ} → GuardedTmpl n
    | imp : {n : ℕ} → GuardedTmpl n → GuardedTmpl n → GuardedTmpl n
    | box : {n : ℕ} → ℕ → OpenTmpl n → GuardedTmpl n
end

/-- Instantiate an `OpenTmpl n` at a tuple of formulas `env : Fin n → DiagForm`. -/
def OpenTmpl.inst {n : ℕ} (env : Fin n → DiagForm) : OpenTmpl n → DiagForm
  | .var i => env i
  | .lit φ => φ
  | .top => .top
  | .bot => .bot
  | .imp t₁ t₂ => .imp (t₁.inst env) (t₂.inst env)
  | .box k t => .box k (t.inst env)

/-- Instantiate a `GuardedTmpl n` at a tuple of formulas `env : Fin n → DiagForm`. -/
def GuardedTmpl.inst {n : ℕ} (env : Fin n → DiagForm) : GuardedTmpl n → DiagForm
  | .lit φ => φ
  | .top => .top
  | .bot => .bot
  | .imp t₁ t₂ => .imp (t₁.inst env) (t₂.inst env)
  | .box k t => .box k (t.inst env)

/-- One-step unfolding of the self-referential formula `DiagForm.fix sys i`. -/
def DiagForm.unfoldFix {n : ℕ} (sys : Fin n → GuardedTmpl n) (i : Fin n) : DiagForm :=
  (sys i).inst (DiagForm.fix sys)

/-! ### 2. Resource-Graded Proof System (`DiagProof`) & Reflective Semantics -/

/-- Resource-graded Hilbert proof system on `DiagForm` with cost-1 effective diagonal
unfolding/folding axioms (`fixElim`, `fixIntro`). -/
inductive DiagProof : ℕ → DiagForm → Prop
  | mono {k₁ k₂ : ℕ} {φ : DiagForm} : k₁ ≤ k₂ → DiagProof k₁ φ → DiagProof k₂ φ
  | topIntro : DiagProof 1 .top
  | kAx (φ ψ : DiagForm) : DiagProof 1 (.imp φ (.imp ψ φ))
  | sAx (φ ψ χ : DiagForm) :
      DiagProof 1 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | mp {k₁ k₂ : ℕ} {φ ψ : DiagForm} :
      DiagProof k₁ (.imp φ ψ) → DiagProof k₂ φ → DiagProof (k₁ + k₂ + 1) ψ
  | nec {k : ℕ} {φ : DiagForm} : DiagProof k φ → DiagProof (k + 1) (.box k φ)
  | boxMono {m n : ℕ} (φ : DiagForm) : m ≤ n → DiagProof 1 (.imp (.box m φ) (.box n φ))
  | boxMp (m n : ℕ) (φ ψ : DiagForm) :
      DiagProof 1 (.imp (.box m (.imp φ ψ)) (.imp (.box n φ) (.box (m + n + 1) ψ)))
  | boxFour (k : ℕ) (φ : DiagForm) :
      DiagProof 1 (.imp (.box k φ) (.box (k + 1) (.box k φ)))
  | fixElim {n : ℕ} (sys : Fin n → GuardedTmpl n) (i : Fin n) :
      DiagProof 1 (.imp (.fix sys i) (DiagForm.unfoldFix sys i))
  | fixIntro {n : ℕ} (sys : Fin n → GuardedTmpl n) (i : Fin n) :
      DiagProof 1 (.imp (DiagForm.unfoldFix sys i) (.fix sys i))

/-- `DiagForm` with `DiagProof` is a concrete unquotiented `IntensionalBoundedSystem`. -/
instance : IntensionalBoundedSystem DiagForm where
  imp := DiagForm.imp
  top := DiagForm.top
  bot := DiagForm.bot
  box := DiagForm.box
  Prov := DiagProof
  mpCost := 1
  verif k := k + 1
  kAxCost := 1
  sAxCost := 1
  monoCost _ _ := 1
  boxMpCost _ _ := 1
  boxFourCost _ := 1
  prov_mono := DiagProof.mono
  prov_mp := DiagProof.mp
  prov_kAx := DiagProof.kAx
  prov_sAx := DiagProof.sAx
  prov_nec := DiagProof.nec
  prov_box_mono := DiagProof.boxMono
  prov_box_mp := DiagProof.boxMp
  prov_box_four := DiagProof.boxFour

mutual
  /-- Standard reflective semantics of `DiagForm`: because every self-reference in `fix sys i`
  is guarded beneath a `□⟨k⟩` (which evaluates directly to the already-defined `DiagProof k`),
  this semantics is structurally well-founded with zero circularity! -/
  def DiagForm.eval (v : ℕ → Prop) : DiagForm → Prop
    | .atom k => v k
    | .top => True
    | .bot => False
    | .imp φ ψ => φ.eval v → ψ.eval v
    | .box k φ => DiagProof k φ
    | .fix sys i => (sys i).eval v (DiagForm.fix sys)

  /-- Reflective semantics of a `GuardedTmpl n` under formula environment `env`. -/
  def GuardedTmpl.eval (v : ℕ → Prop) {n : ℕ} (env : Fin n → DiagForm) : GuardedTmpl n → Prop
    | .lit φ => φ.eval v
    | .top => True
    | .bot => False
    | .imp t₁ t₂ => t₁.eval v env → t₂.eval v env
    | .box k t => DiagProof k (t.inst env)
end

/-- Key coherence lemma: evaluating `t.inst env` agrees identically with `t.eval v env`! -/
theorem GuardedTmpl.eval_inst (v : ℕ → Prop) {n : ℕ} (env : Fin n → DiagForm) :
    ∀ (t : GuardedTmpl n), (t.inst env).eval v ↔ t.eval v env
  | .lit _ => Iff.rfl
  | .top => Iff.rfl
  | .bot => Iff.rfl
  | .imp t₁ t₂ => imp_congr (eval_inst v env t₁) (eval_inst v env t₂)
  | .box _ _ => Iff.rfl

namespace DiagProof

/-- **Soundness of `DiagProof`**: Every provable `DiagForm` (including all self-referential
`fix` sentences!) is true under every atomic valuation `v`. -/
theorem sound {k : ℕ} {φ : DiagForm} (h : DiagProof k φ) (v : ℕ → Prop) : φ.eval v := by
  induction h with
  | mono _ _ ih => exact ih
  | topIntro => trivial
  | kAx _ _ => exact fun a _ => a
  | sAx _ _ _ => exact fun f g a => f a (g a)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
  | nec hp _ => exact hp
  | boxMono _ hmn => exact fun hp => DiagProof.mono hmn hp
  | boxMp _ _ _ _ => exact fun h₁ h₂ => DiagProof.mp h₁ h₂
  | boxFour _ _ => exact fun hp => DiagProof.nec hp
  | fixElim sys i =>
    intro hfix
    exact (GuardedTmpl.eval_inst v (DiagForm.fix sys) (sys i)).mpr hfix
  | fixIntro sys i =>
    intro hunf
    exact (GuardedTmpl.eval_inst v (DiagForm.fix sys) (sys i)).mp hunf

/-- **Consistency of `DiagProof`**: `.bot` is unprovable at every budget `k`, proving that
guarded multi-variable bounded self-reference is 100% consistent! -/
theorem consistent (k : ℕ) : ¬ DiagProof k .bot :=
  fun h => sound h (fun _ => True)

/-- Every `DiagProof` requires cost at least `1`. -/
theorem pos {k : ℕ} {φ : DiagForm} (h : DiagProof k φ) : 1 ≤ k := by
  induction h with
  | mono hle _ ih => exact ih.trans hle
  | topIntro => exact le_rfl
  | kAx _ _ => exact le_rfl
  | sAx _ _ _ => exact le_rfl
  | mp _ _ _ _ => omega
  | nec _ _ => omega
  | boxMono _ _ => exact le_rfl
  | boxMp _ _ _ _ => exact le_rfl
  | boxFour _ _ => exact le_rfl
  | fixElim _ _ => exact le_rfl
  | fixIntro _ _ => exact le_rfl

/-! ### 3. Constructive Effective Bounded Diagonal Lemma & Hypothesis-Free Bounded Löb -/

/-- The explicit bounded Löb diagonal sentence `ψ` for target `φ` at budget `N`, satisfying
`ψ ↔ (□⟨N⟩ ψ ⟶ φ)` at diagonal cost `1`. -/
def lobDiag (N : ℕ) (φ : DiagForm) : DiagForm :=
  DiagForm.fix (n := 1) (fun _ => .imp (.box N (.var 0)) (.lit φ)) 0

/-- **Constructive Effective Bounded Diagonal Lemma**:
For every budget `N` and target sentence `φ : DiagForm`, `ψ := lobDiag N φ` provably satisfies
`ψ ⟶ (□⟨N⟩ ψ ⟶ φ)` and `(□⟨N⟩ ψ ⟶ φ) ⟶ ψ` at cost `1`! -/
theorem effective_bounded_diagonal_lemma (N : ℕ) (φ : DiagForm) :
    DiagProof 1 (.imp (lobDiag N φ) (.imp (.box N (lobDiag N φ)) φ)) ∧
    DiagProof 1 (.imp (.imp (.box N (lobDiag N φ)) φ) (lobDiag N φ)) :=
  ⟨DiagProof.fixElim (fun _ : Fin 1 => .imp (.box N (.var 0)) (.lit φ)) 0,
   DiagProof.fixIntro (fun _ : Fin 1 => .imp (.box N (.var 0)) (.lit φ)) 0⟩

/-- **Hypothesis-Free Effective Bounded Löb Theorem (in `DiagProof`)**:
Given ONLY a bounded reflection proof `DiagProof r (.imp (.box M φ) φ)` (with NO assumed
diagonal sentence `ψ`!), whenever `N ≥ r + 27` and `M ≥ 2 * N + 4`, `φ` is provable within
`r + 2 * N + 26` steps! -/
theorem diagProof_bounded_lob {r N M : ℕ} {φ : DiagForm}
    (hrefl : DiagProof r (.imp (.box M φ) φ))
    (hN : r + 27 ≤ N)
    (hM : 2 * N + 4 ≤ M) :
    DiagProof (r + 2 * N + 26) φ := by
  rcases effective_bounded_diagonal_lemma N φ with ⟨hd₁, hd₂⟩
  have hM' : IntensionalBoundedSystem.lobInnerBudget DiagForm 1 N ≤ M := by
    simp only [IntensionalBoundedSystem.lobInnerBudget]
    change (1 + N + 1) + (N + 1) + 1 ≤ M
    omega
  have hN' : IntensionalBoundedSystem.lobDiagThreshold DiagForm 1 r N M ≤ N := by
    simp only [IntensionalBoundedSystem.lobDiagThreshold, IntensionalBoundedSystem.lobImpliesCost,
      IntensionalBoundedSystem.lobStepCost, IntensionalBoundedSystem.compCost,
      IntensionalBoundedSystem.sAppCost]
    change 1 + (1 + (1 + r + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + (1 + 1 + 1) + 1 + (1 + (1 + 1) + 1) + 1) + 1 + 1 + 1) + 1) + 1) + 1 ≤ N
    omega
  have hconcl := IntensionalBoundedSystem.intensional_bounded_lob hd₁ hd₂ hrefl hM' hN'
  refine DiagProof.mono ?_ hconcl
  simp only [IntensionalBoundedSystem.lobConclusionCost, IntensionalBoundedSystem.lobImpliesCost,
    IntensionalBoundedSystem.lobStepCost, IntensionalBoundedSystem.compCost,
    IntensionalBoundedSystem.sAppCost]
  change (1 + (1 + r + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + (1 + 1 + 1) + 1 + (1 + (1 + 1) + 1) + 1) + 1 + 1 + 1) + 1) + 1) +
    (N + 1) + 1 ≤ r + 2 * N + 26
  omega

/-- **Hypothesis-Free Parametric Bounded Löb Theorem (in `DiagProof`)**:
For any parametric family `φ : ℕ → DiagForm` with reflection `∀ k, DiagProof r (□⟨f k⟩ (φ k) ⟶ φ k)`
where `k ≤ N k` and `2 * N k + 4 ≤ f k`, every `φ k` is provable for all `k ≥ r + 27`! -/
theorem diagProof_parametric_bounded_lob {r : ℕ} {φ : ℕ → DiagForm} {N f : ℕ → ℕ}
    (hrefl : ∀ k, DiagProof r (.imp (.box (f k) (φ k)) (φ k)))
    (hN_ge : ∀ k, k ≤ N k)
    (hf_ge : ∀ k, 2 * N k + 4 ≤ f k) :
    ∀ k ≥ r + 27, DiagProof (r + 2 * N k + 26) (φ k) :=
  fun k hk => diagProof_bounded_lob (hrefl k) (hk.trans (hN_ge k)) (hf_ge k)

/-! ### 4. Constructive Realization of 2-Agent & 3-Player Bounded `FairBot`s -/

/-- Guarded 2-variable system realizing `FairBot_N` vs `FairBot_M`:
- `0 ↦ □⟨N⟩ (x₀ ⟶ x₁)`
- `1 ↦ □⟨M⟩ (x₁ ⟶ x₀)`. -/
def boundedFairBotSys (N M : ℕ) : Fin 2 → GuardedTmpl 2
  | ⟨0, _⟩ => .box N (.imp (.var 0) (.var 1))
  | ⟨1, _⟩ => .box M (.imp (.var 1) (.var 0))

/-- Constructively realized cooperation sentence for `FairBot_N` facing `FairBot_M`. -/
def boundedFairBotA (N M : ℕ) : DiagForm :=
  DiagForm.fix (boundedFairBotSys N M) 0

/-- Constructively realized cooperation sentence for `FairBot_M` facing `FairBot_N`. -/
def boundedFairBotB (N M : ℕ) : DiagForm :=
  DiagForm.fix (boundedFairBotSys N M) 1

theorem boundedFairBotA_spec (N M : ℕ) :
    DiagProof 1 (.imp (boundedFairBotA N M)
      (.box N (.imp (boundedFairBotA N M) (boundedFairBotB N M)))) ∧
    DiagProof 1 (.imp (.box N (.imp (boundedFairBotA N M) (boundedFairBotB N M)))
      (boundedFairBotA N M)) :=
  ⟨DiagProof.fixElim (boundedFairBotSys N M) 0, DiagProof.fixIntro (boundedFairBotSys N M) 0⟩

theorem boundedFairBotB_spec (N M : ℕ) :
    DiagProof 1 (.imp (boundedFairBotB N M)
      (.box M (.imp (boundedFairBotB N M) (boundedFairBotA N M)))) ∧
    DiagProof 1 (.imp (.box M (.imp (boundedFairBotB N M) (boundedFairBotA N M)))
      (boundedFairBotB N M)) :=
  ⟨DiagProof.fixElim (boundedFairBotSys N M) 1, DiagProof.fixIntro (boundedFairBotSys N M) 1⟩

/-- **Constructive 2-Agent Bounded `FairBot` Cooperation Regime**:
Whenever `N ≥ 36` and `M ≥ N + 9`, the constructively realized bounded FairBots
`boundedFairBotA N M` and `boundedFairBotB N M` both provably cooperate (and evaluate to
`True` in the standard reflective model)! -/
theorem diagProof_boundedFairBot_coop {N M : ℕ} (hN : 36 ≤ N) (hM : N + 9 ≤ M) :
    DiagProof (N + 3) (boundedFairBotA N M) ∧
    DiagProof (N + 40) (boundedFairBotB N M) := by
  rcases boundedFairBotA_spec N M with ⟨hA₁, hA₂⟩
  rcases boundedFairBotB_spec N M with ⟨_, hB₂⟩
  have hM' : IntensionalBoundedSystem.fbRequiredM DiagForm 1 N ≤ M := by
    simp only [IntensionalBoundedSystem.fbRequiredM, IntensionalBoundedSystem.fbWeakenCost,
      IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
    change (1 + (1 + 1 + 1) + 1 + 1 + 1) + (N + 1) + 1 ≤ M
    omega
  have hN' : IntensionalBoundedSystem.fbImpCost DiagForm 1 1 N M ≤ N := by
    simp only [IntensionalBoundedSystem.fbImpCost, IntensionalBoundedSystem.fbWeakenCost,
      IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
    change 1 + (1 + 1 + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + (1 + ((1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1) + 1 +
          (1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1 ≤ N
    omega
  rcases IntensionalBoundedSystem.intensional_boundedFairBot_coop hA₁ hA₂ hB₂ hM' hN'
    with ⟨hA, hB⟩
  refine ⟨DiagProof.mono (by change 1 + (N + 1) + 1 ≤ N + 3; omega) hA,
    DiagProof.mono ?_ hB⟩
  simp only [IntensionalBoundedSystem.fbImpCost, IntensionalBoundedSystem.fbWeakenCost,
    IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
  change (1 + (1 + 1 + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + (1 + ((1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1) + 1 +
          (1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1) + (1 + (N + 1) + 1) + 1 ≤ N + 40
  omega

/-- Guarded 3-player cyclic bounded `FairBot` ring (`A₀ → A₁ → A₂ → A₀`). -/
def boundedCyclic3Sys (N₀ N₁ N₂ : ℕ) : Fin 3 → GuardedTmpl 3
  | ⟨0, _⟩ => .box N₀ (.imp (.var 0) (.var 1))
  | ⟨1, _⟩ => .box N₁ (.imp (.var 1) (.var 2))
  | ⟨2, _⟩ => .box N₂ (.imp (.var 2) (.var 0))

/-- **Constructive 3-Player Bounded Cyclic `FairBot` Cooperation (Single Verification Level!)**:
All three constructively realized agents in `boundedCyclic3Sys N₀ N₁ N₂` provably cooperate
whenever `N₂ ≥ N₀ + 9`, `N₁ ≥ N₀ + 40`, and `N₀ ≥ 70`! -/
theorem diagProof_boundedCyclic3_coop {N₀ N₁ N₂ : ℕ}
    (hN₂ : N₀ + 9 ≤ N₂) (hN₁ : N₀ + 40 ≤ N₁) (hN₀ : 70 ≤ N₀) :
    (∃ k₀, DiagProof k₀ (DiagForm.fix (boundedCyclic3Sys N₀ N₁ N₂) 0)) ∧
    (∃ k₁, DiagProof k₁ (DiagForm.fix (boundedCyclic3Sys N₀ N₁ N₂) 1)) ∧
    (∃ k₂, DiagProof k₂ (DiagForm.fix (boundedCyclic3Sys N₀ N₁ N₂) 2)) := by
  have h0₁ := DiagProof.fixElim (boundedCyclic3Sys N₀ N₁ N₂) 0
  have h0₂ := DiagProof.fixIntro (boundedCyclic3Sys N₀ N₁ N₂) 0
  have h1₂ := DiagProof.fixIntro (boundedCyclic3Sys N₀ N₁ N₂) 1
  have h2₂ := DiagProof.fixIntro (boundedCyclic3Sys N₀ N₁ N₂) 2
  have hN₂' : IntensionalBoundedSystem.ringStepReqM DiagForm N₀ 1 ≤ N₂ := by
    simp only [IntensionalBoundedSystem.ringStepReqM, IntensionalBoundedSystem.compCost,
      IntensionalBoundedSystem.sAppCost]
    change (1 + (1 + 1 + 1) + 1 + 1 + 1) + (N₀ + 1) + 1 ≤ N₂
    omega
  have hN₁' : IntensionalBoundedSystem.ringStepReqM DiagForm N₀
      (IntensionalBoundedSystem.ringStepCost DiagForm 1 N₀ N₂ 1) ≤ N₁ := by
    simp only [IntensionalBoundedSystem.ringStepReqM, IntensionalBoundedSystem.ringStepCost,
      IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
    change (1 + (1 + 1 + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + 1 + 1) + 1 +
          (1 + (1 + (1 + ((1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1 + 1) + 1) +
        1) + 1) + (N₀ + 1) + 1 ≤ N₁
    omega
  have hN₀' : IntensionalBoundedSystem.compCost DiagForm
      (IntensionalBoundedSystem.ringStepCost DiagForm 1 N₀ N₁
        (IntensionalBoundedSystem.ringStepCost DiagForm 1 N₀ N₂ 1)) 1 ≤ N₀ := by
    simp only [IntensionalBoundedSystem.ringStepCost, IntensionalBoundedSystem.compCost,
      IntensionalBoundedSystem.sAppCost]
    change 1 + (1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + 1 + 1) + 1 +
          (1 + (1 +
            (1 + ((1 + (1 + 1 + 1) + 1 +
              (1 + (1 + 1 + 1) + 1 +
                (1 + (1 + 1 + 1) + 1 +
                  (1 + (1 + (1 + ((1 + (1 + 1 + 1) + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1 + 1) +
                  1) + 1) + 1) + 1) + 1) + 1) + 1 + 1 + 1) + 1) + 1) + 1) + 1 + 1 + 1 ≤ N₀
    omega
  exact IntensionalBoundedSystem.intensional_bounded_cyclic3_coop h0₁ h0₂ h1₂ h2₂ hN₂' hN₁' hN₀'

/-! ### 5. Sharp 2-Agent Bounded `FairBot` Failure Counterexample & Phase Separation -/

/-- No axiom of `DiagProof` directly outputs a `.fix` formula, so every proof of any
self-referential `.fix sys i` formula requires at least one Modus Ponens (`cost ≥ 3`). -/
theorem cost_ge_three_of_fix {k n : ℕ} {sys : Fin n → GuardedTmpl n} {i : Fin n}
    (h : DiagProof k (.fix sys i)) : 3 ≤ k := by
  generalize hφ : DiagForm.fix sys i = φ at h
  induction h with
  | mono hle _ ih => exact (ih hφ).trans hle
  | topIntro => cases hφ
  | kAx _ _ => cases hφ
  | sAx _ _ _ => cases hφ
  | mp d₁ d₂ _ _ =>
    have h1 := pos d₁
    have h2 := pos d₂
    omega
  | nec _ _ => cases hφ
  | boxMono _ _ => cases hφ
  | boxMp _ _ _ _ => cases hφ
  | boxFour _ _ => cases hφ
  | fixElim _ _ => cases hφ
  | fixIntro _ _ => cases hφ

/-- Helper: if `d₁ : DiagProof k₁ (.imp α (.imp (.fix sA iA) (.fix sB iB)))` and
`d₂ : DiagProof k₂ α`, then `k₁ + k₂ + 1 ≥ 5`!
- If `d₁` is an axiom (`kAx` or `fixElim`), `α` must itself be a `.fix` formula, forcing `k₂ ≥ 3`;
- Otherwise `d₁` is a `mp`, forcing `k₁ ≥ 3` and `k₂ ≥ 1`! -/
private theorem mp_imp_fix_fix_cost_ge_five {k₁ k₂ nA nB : ℕ}
    {sA : Fin nA → GuardedTmpl nA} {iA : Fin nA}
    {sB : Fin nB → GuardedTmpl nB} {iB : Fin nB} {α : DiagForm}
    (d₁ : DiagProof k₁ (.imp α (.imp (.fix sA iA) (.fix sB iB))))
    (d₂ : DiagProof k₂ α) :
    5 ≤ k₁ + k₂ + 1 := by
  generalize hφ : DiagForm.imp α (.imp (.fix sA iA) (.fix sB iB)) = φ at d₁
  induction d₁ generalizing α with
  | mono hle _ ih =>
    have := ih d₂ hφ
    omega
  | topIntro => cases hφ
  | kAx φ₁ ψ₁ =>
    injection hφ with hα h2
    injection h2 with _ hφ₁
    subst hα
    subst hφ₁
    have h2' := cost_ge_three_of_fix d₂
    omega
  | sAx _ _ _ =>
    injection hφ with _ h2
    injection h2 with h3 _
    cases h3
  | mp p₁ p₂ _ _ =>
    have hp₁ := pos p₁
    have hp₂ := pos p₂
    have hd₂ := pos d₂
    omega
  | nec _ _ => cases hφ
  | boxMono _ _ =>
    injection hφ with _ h2
    cases h2
  | boxMp _ _ _ _ =>
    injection hφ with _ h2
    injection h2 with h3 _
    cases h3
  | boxFour _ _ =>
    injection hφ with _ h2
    cases h2
  | fixElim sys j =>
    injection hφ with hα _
    subst hα
    have h2' := cost_ge_three_of_fix d₂
    omega
  | fixIntro _ _ =>
    injection hφ with _ h2
    cases h2

/-- **Exact Lower Bound on 2-Agent Bounded `FairBot` Implication Proofs**:
For *every* budget pair `(N, M)`, proving `boundedFairBotA N M ⟶ boundedFairBotB N M` (or the
converse) requires cost at least `5` in `DiagProof`! -/
theorem not_diagProof_fairBotA_imp_B_lt_five {k : ℕ} (N M : ℕ) (hk : k < 5) :
    ¬ DiagProof k (.imp (boundedFairBotA N M) (boundedFairBotB N M)) := by
  intro h
  have hge : 5 ≤ k := by
    clear hk
    generalize hφ : DiagForm.imp (boundedFairBotA N M) (boundedFairBotB N M) = φ at h
    induction h with
    | mono hle _ ih => exact (ih hφ).trans hle
    | topIntro => cases hφ
    | kAx _ _ =>
      injection hφ with _ h2
      cases h2
    | sAx _ _ _ =>
      injection hφ with _ h2
      cases h2
    | mp d₁ d₂ _ _ =>
      subst hφ
      exact mp_imp_fix_fix_cost_ge_five d₁ d₂
    | nec _ _ => cases hφ
    | boxMono _ _ =>
      injection hφ with h1 _
      cases h1
    | boxMp _ _ _ _ =>
      injection hφ with h1 _
      cases h1
    | boxFour _ _ =>
      injection hφ with h1 _
      cases h1
    | fixElim sys j =>
      injection hφ with h1 h2
      cases h1
      cases h2
    | fixIntro sys j =>
      injection hφ with h1 h2
      cases h2
      cases h1
  omega

theorem not_diagProof_fairBotB_imp_A_lt_five {k : ℕ} (N M : ℕ) (hk : k < 5) :
    ¬ DiagProof k (.imp (boundedFairBotB N M) (boundedFairBotA N M)) := by
  intro h
  have hge : 5 ≤ k := by
    clear hk
    generalize hφ : DiagForm.imp (boundedFairBotB N M) (boundedFairBotA N M) = φ at h
    induction h with
    | mono hle _ ih => exact (ih hφ).trans hle
    | topIntro => cases hφ
    | kAx _ _ =>
      injection hφ with _ h2
      cases h2
    | sAx _ _ _ =>
      injection hφ with _ h2
      cases h2
    | mp d₁ d₂ _ _ =>
      subst hφ
      exact mp_imp_fix_fix_cost_ge_five d₁ d₂
    | nec _ _ => cases hφ
    | boxMono _ _ =>
      injection hφ with h1 _
      cases h1
    | boxMp _ _ _ _ =>
      injection hφ with h1 _
      cases h1
    | boxFour _ _ =>
      injection hφ with h1 _
      cases h1
    | fixElim sys j =>
      injection hφ with h1 h2
      cases h1
      cases h2
    | fixIntro sys j =>
      injection hφ with h1 h2
      cases h2
      cases h1
  omega

/-- **Unconditional Asymmetric Failure Below Threshold**:
Whenever `N < 5`, `boundedFairBotA N M` strictly **defects** (`¬ eval`) in the standard model
for *every* opponent budget `M` (no matter how huge `M` is)! -/
theorem diagProof_boundedFairBot_A_defects_below_five {N : ℕ} (M : ℕ) (hN : N < 5)
    (v : ℕ → Prop) : ¬ (boundedFairBotA N M).eval v :=
  not_diagProof_fairBotA_imp_B_lt_five N M hN

/-- **2-Agent Mutual Defection Below Threshold**:
Whenever `N < 5` and `M < 5`, **both** `boundedFairBotA N M` and `boundedFairBotB N M` strictly
defect in the standard reflective model! -/
theorem diagProof_boundedFairBot_mutual_defection_below_five {N M : ℕ} (hN : N < 5) (hM : M < 5)
    (v : ℕ → Prop) :
    ¬ (boundedFairBotA N M).eval v ∧ ¬ (boundedFairBotB N M).eval v :=
  ⟨not_diagProof_fairBotA_imp_B_lt_five N M hN, not_diagProof_fairBotB_imp_A_lt_five N M hM⟩

/-- **Concrete 2-Agent Cooperation vs. Defection Phase Separation in `DiagProof`**:
In the exact same consistent, self-referential, unquotiented proof system `DiagProof`:
- At budgets `(4, 4)`: **both** bounded FairBots strictly **defect**
  (`¬ C_A.eval v ∧ ¬ C_B.eval v`).
- At budgets `(40, 50)`: **both** bounded FairBots provably **cooperate**
  (`C_A.eval v ∧ C_B.eval v`). -/
theorem diagProof_boundedFairBot_phase_separation (v : ℕ → Prop) :
    (¬ (boundedFairBotA 4 4).eval v ∧ ¬ (boundedFairBotB 4 4).eval v) ∧
    ((boundedFairBotA 40 50).eval v ∧ (boundedFairBotB 40 50).eval v) := by
  have hfail := diagProof_boundedFairBot_mutual_defection_below_five (N := 4) (M := 4)
    (by omega) (by omega) v
  have hcoop := diagProof_boundedFairBot_coop (N := 40) (M := 50) (by omega) (by omega)
  exact ⟨hfail, sound hcoop.1 v, sound hcoop.2 v⟩

end DiagProof

end Rati.Modal.Intensional
