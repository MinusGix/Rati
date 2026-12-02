/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.EffectiveDiagonal

/-!
# Resource-Bounded 5-and-10 Phase Transition & Capability Inversion

In `Rati.Modal.Decision`, an unbounded Löbian 5-and-10 agent checking `□(take10 ⇨ u0)` falls
into the **Spurious Proof Paradox** and provably takes `$5`. Here we analyze the resource-bounded
5-and-10 agent `boundedTake5 N` (`take5 ↔ □⟨N⟩ (take10 ⟶ ⊥)`) inside the concrete, consistent,
unquotiented self-referential proof system `DiagProof` (`Rati.Modal.EffectiveDiagonal`).

## Main results

1. **Guarded Bounded 5-and-10 Always Wins `$10` (`guardedBoundedTake5_always_takes_ten`)**:
   * For **every** proof budget `N : ℕ`, the guarded agent checking `□⟨N⟩ (take5 ⟶ ⊥)` never
     takes `$5` and always takes `$10`.
2. **Low-Budget Escape from Spurious Proofs (`boundedTake5_escapes_below_five`)**:
   * Whenever `N < 5`, the naive bounded agent **cannot** construct a spurious proof within budget
     `N`, so it **escapes the Spurious Proof Paradox and takes `$10`**!
3. **High-Budget Collapse into Spurious Proofs (`boundedTake5_falls_into_paradox`)**:
   * Once the proof budget `N` crosses the Bounded Löb threshold (`N ≥ 134`), effective Bounded
     Löb fires constructively—forcing the smarter naive agent to **provably take `$5`**!
4. **Capability Inversion Theorem (`capability_inversion_fairBot_vs_fiveTen`)**:
   * In the exact same consistent proof system `DiagProof`, increasing proof budget from `4` to
     `150` **improves** Bounded `FairBot` (`(D, D) → (C, C)`) while **harming** naive Bounded
     5-and-10 (`$10 → $5`), whereas Guarded Bounded 5-and-10 takes `$10` at every budget `N`.
-/

namespace Rati.Modal.Intensional

open IntensionalBoundedSystem

/-! ### 1. Constructive Resource-Bounded 5-and-10 Agents in `DiagForm` -/

/-- Guarded 1-variable template for the naive bounded 5-and-10 agent:
`x ↔ □⟨N⟩ ((x ⟶ ⊥) ⟶ ⊥)`, i.e., "take `$5` iff I can prove within budget `N` that taking `$10`
leads to the impossible `$0` outcome". -/
def boundedTake5Sys (N : ℕ) : Fin 1 → GuardedTmpl 1 :=
  fun _ => .box N (.imp (.imp (.var 0) .bot) .bot)

/-- Naive resource-bounded 5-and-10 agent's "take `$5`" sentence at budget `N`. -/
def boundedTake5 (N : ℕ) : DiagForm :=
  DiagForm.fix (boundedTake5Sys N) 0

/-- Naive resource-bounded 5-and-10 agent's "take `$10`" sentence (`¬ take5`). -/
def boundedTake10 (N : ℕ) : DiagForm :=
  .imp (boundedTake5 N) .bot

theorem boundedTake5_spec (N : ℕ) :
    DiagProof 1 (.imp (boundedTake5 N) (.box N (.imp (boundedTake10 N) .bot))) ∧
    DiagProof 1 (.imp (.box N (.imp (boundedTake10 N) .bot)) (boundedTake5 N)) :=
  ⟨DiagProof.fixElim (boundedTake5Sys N) 0, DiagProof.fixIntro (boundedTake5Sys N) 0⟩

/-- Guarded 1-variable template for the safe bounded 5-and-10 agent:
`x ↔ □⟨N⟩ (x ⟶ ⊥)`, i.e., "take `$5` iff I can prove within budget `N` that taking `$5` yields
the impossible `$10`-is-`$5` contradiction". -/
def guardedBoundedTake5Sys (N : ℕ) : Fin 1 → GuardedTmpl 1 :=
  fun _ => .box N (.imp (.var 0) .bot)

/-- Safe/guarded resource-bounded 5-and-10 agent's "take `$5`" sentence at budget `N`. -/
def guardedBoundedTake5 (N : ℕ) : DiagForm :=
  DiagForm.fix (guardedBoundedTake5Sys N) 0

/-- Safe/guarded resource-bounded 5-and-10 agent's "take `$10`" sentence (`¬ take5`). -/
def guardedBoundedTake10 (N : ℕ) : DiagForm :=
  .imp (guardedBoundedTake5 N) .bot

/-- **Guarded Bounded 5-and-10 Never Falls for Spurious Proofs**:
For **every** proof budget `N : ℕ` (no matter how large), the guarded agent never takes `$5`
and always takes `$10` in the standard reflective model! -/
theorem guardedBoundedTake5_always_takes_ten (N : ℕ) (v : ℕ → Prop) :
    ¬ (guardedBoundedTake5 N).eval v ∧ (guardedBoundedTake10 N).eval v := by
  have hnot : ¬ (guardedBoundedTake5 N).eval v := by
    intro h
    have hproof : DiagProof N (.imp (guardedBoundedTake5 N) .bot) := h
    exact DiagProof.sound hproof v h
  exact ⟨hnot, fun h => False.elim (hnot h)⟩

/-! ### 2. Intuitionistic Double-Negation Introduction Combinator in `DiagProof` -/

/-- Exact cost of intuitionistic double-negation introduction `φ ⟶ ((φ ⟶ ⊥) ⟶ ⊥)` via
`B (S I) K` in `DiagProof` (`cost = 13`). -/
theorem diagProof_dneIntro (φ : DiagForm) :
    DiagProof 13 (.imp φ (.imp (.imp φ .bot) .bot)) := by
  have hId : DiagProof 5 (.imp (.imp φ .bot) (.imp φ .bot)) :=
    prov_id (DiagForm.imp φ .bot)
  have hS : DiagProof 7 (.imp (.imp (.imp φ .bot) φ) (.imp (.imp φ .bot) .bot)) :=
    DiagProof.mp (DiagProof.sAx (.imp φ .bot) φ .bot) hId
  have hK : DiagProof 1 (.imp φ (.imp (.imp φ .bot) φ)) :=
    DiagProof.kAx φ (.imp φ .bot)
  have hComp : DiagProof (compCost DiagForm 7 1) (.imp φ (.imp (.imp φ .bot) .bot)) :=
    prov_comp (Form := DiagForm) hS hK
  refine DiagProof.mono ?_ hComp
  simp only [compCost, sAppCost]
  change 1 + (1 + 7 + 1) + 1 + 1 + 1 ≤ 13
  omega

/-! ### 3. High-Budget Regime: Naive Bounded 5-and-10 Falls into Spurious Proof Paradox -/

/-- Whenever the naive bounded 5-and-10 agent has budget `N ≥ M + 14`, `DiagProof` proves the
bounded reflection principle `□⟨M⟩ (boundedTake5 N) ⟶ boundedTake5 N` at fixed cost `28`! -/
theorem boundedTake5_reflection {N M : ℕ} (hNM : M + 14 ≤ N) :
    DiagProof 28 (.imp (.box M (boundedTake5 N)) (boundedTake5 N)) := by
  let φ := boundedTake5 N
  have hdne : DiagProof 13 (.imp φ (.imp (boundedTake10 N) .bot)) :=
    diagProof_dneIntro φ
  have hnec : DiagProof 14 (.box 13 (.imp φ (.imp (boundedTake10 N) .bot))) :=
    DiagProof.nec hdne
  have hstep1 :
      DiagProof 16 (.imp (.box M φ) (.box (13 + M + 1) (.imp (boundedTake10 N) .bot))) :=
    DiagProof.mp (DiagProof.boxMp 13 M φ (.imp (boundedTake10 N) .bot)) hnec
  have hmono :
      DiagProof 1 (.imp (.box (13 + M + 1) (.imp (boundedTake10 N) .bot))
        (.box N (.imp (boundedTake10 N) .bot))) :=
    DiagProof.boxMono (.imp (boundedTake10 N) .bot) (by omega)
  have hfold :
      DiagProof 1 (.imp (.box N (.imp (boundedTake10 N) .bot)) φ) :=
    (boundedTake5_spec N).2
  have h2 : DiagProof 7 (.imp (.box (13 + M + 1) (.imp (boundedTake10 N) .bot)) φ) := by
    have h2' : DiagProof (compCost DiagForm 1 1)
        (.imp (.box (13 + M + 1) (.imp (boundedTake10 N) .bot)) φ) :=
      prov_comp (Form := DiagForm) hfold hmono
    refine DiagProof.mono ?_ h2'
    simp only [compCost, sAppCost]
    change 1 + (1 + 1 + 1) + 1 + 1 + 1 ≤ 7
    omega
  have h3 : DiagProof (compCost DiagForm 7 16) (.imp (.box M φ) φ) :=
    prov_comp (Form := DiagForm) h2 hstep1
  refine DiagProof.mono ?_ h3
  simp only [compCost, sAppCost]
  change 1 + (1 + 7 + 1) + 1 + 16 + 1 ≤ 28
  omega

/-- **High-Budget Collapse into the Spurious Proof Paradox**:
Whenever the naive bounded 5-and-10 agent's proof budget satisfies `N ≥ 128`, effective Bounded
Löb fires constructively inside `DiagProof`—forcing the agent to **provably take `$5`**! -/
theorem boundedTake5_falls_into_paradox {N : ℕ} (hN : 128 ≤ N) :
    DiagProof 164 (boundedTake5 N) := by
  have hrefl : DiagProof 28 (.imp (.box 114 (boundedTake5 N)) (boundedTake5 N)) :=
    boundedTake5_reflection (M := 114) (by omega)
  exact DiagProof.diagProof_bounded_lob (r := 28) (N := 55) (M := 114)
    hrefl (by omega) (by omega)

/-- In the high-budget regime (`N ≥ 128`), the naive bounded 5-and-10 agent evaluates to
**taking `$5`** (and NOT taking `$10`) in the standard reflective model! -/
theorem boundedTake5_takes_five_of_ge {N : ℕ} (hN : 128 ≤ N) (v : ℕ → Prop) :
    (boundedTake5 N).eval v ∧ ¬ (boundedTake10 N).eval v := by
  have h5 : (boundedTake5 N).eval v := DiagProof.sound (boundedTake5_falls_into_paradox hN) v
  exact ⟨h5, fun h10 => h10 h5⟩

/-! ### 4. Low-Budget Regime: Naive Bounded 5-and-10 Escapes the Spurious Proof Paradox -/

/-- Helper: if `d₁ : DiagProof k₁ (.imp A (.imp (.imp φ .bot) .bot))` and `d₂ : DiagProof k₂ A`,
then `k₁ + k₂ + 1 ≥ 5`! -/
private theorem mp_imp_dne_cost_ge_five {k₁ k₂ : ℕ} {A φ : DiagForm}
    (d₁ : DiagProof k₁ (.imp A (.imp (.imp φ .bot) .bot)))
    (d₂ : DiagProof k₂ A) :
    5 ≤ k₁ + k₂ + 1 := by
  generalize hψ : DiagForm.imp A (.imp (.imp φ .bot) .bot) = ψ at d₁
  induction d₁ generalizing A with
  | mono hle _ ih =>
    have := ih d₂ hψ
    omega
  | topIntro => cases hψ
  | kAx φ₁ ψ₁ =>
    injection hψ with hA h2
    injection h2 with _ hφ₁
    subst hA
    subst hφ₁
    exact False.elim (DiagProof.consistent _ d₂)
  | sAx _ _ _ =>
    injection hψ with _ h2
    injection h2 with _ h3
    cases h3
  | mp p₁ p₂ _ _ =>
    have hp₁ := DiagProof.pos p₁
    have hp₂ := DiagProof.pos p₂
    have hd₂ := DiagProof.pos d₂
    omega
  | nec _ _ => cases hψ
  | boxMono _ _ =>
    injection hψ with _ h2
    cases h2
  | boxMp _ _ _ _ =>
    injection hψ with _ h2
    injection h2 with _ h3
    cases h3
  | boxFour _ _ =>
    injection hψ with _ h2
    cases h2
  | fixElim sys j =>
    injection hψ with hA _
    subst hA
    have h2' := DiagProof.cost_ge_three_of_fix d₂
    omega
  | fixIntro _ _ =>
    injection hψ with _ h2
    cases h2

/-- **Exact Lower Bound on Spurious Double-Negation Proofs**:
For *every* formula `φ : DiagForm`, proving `(φ ⟶ ⊥) ⟶ ⊥` requires proof cost at least `5`! -/
theorem not_diagProof_dne_lt_five {k : ℕ} (φ : DiagForm) (hk : k < 5) :
    ¬ DiagProof k (.imp (.imp φ .bot) .bot) := by
  intro h
  have hge : 5 ≤ k := by
    clear hk
    generalize hψ : DiagForm.imp (.imp φ .bot) .bot = ψ at h
    induction h with
    | mono hle _ ih => exact (ih hψ).trans hle
    | topIntro => cases hψ
    | kAx _ _ =>
      injection hψ with _ h2
      cases h2
    | sAx _ _ _ =>
      injection hψ with _ h2
      cases h2
    | mp d₁ d₂ _ _ =>
      subst hψ
      exact mp_imp_dne_cost_ge_five d₁ d₂
    | nec _ _ => cases hψ
    | boxMono _ _ =>
      injection hψ with _ h2
      cases h2
    | boxMp _ _ _ _ =>
      injection hψ with _ h2
      cases h2
    | boxFour _ _ =>
      injection hψ with _ h2
      cases h2
    | fixElim _ _ =>
      injection hψ with h1 _
      cases h1
    | fixIntro _ _ =>
      injection hψ with _ h2
      cases h2
  omega

/-- **Low-Budget Escape from the Spurious Proof Paradox**:
Whenever `N < 5`, the naive bounded 5-and-10 agent **cannot** construct the spurious proof, so
it strictly **takes `$10`** (and NOT `$5`) in the standard reflective model! -/
theorem boundedTake5_escapes_below_five {N : ℕ} (hN : N < 5) (v : ℕ → Prop) :
    ¬ (boundedTake5 N).eval v ∧ (boundedTake10 N).eval v := by
  have hnot : ¬ (boundedTake5 N).eval v :=
    not_diagProof_dne_lt_five (boundedTake5 N) hN
  exact ⟨hnot, fun h => False.elim (hnot h)⟩

/-! ### 5. Capability Inversion: FairBot Cooperation vs. Naive 5-and-10 Spurious Proofs -/

/-- **Capability Inversion Theorem (in `DiagProof`)**:
In the exact same consistent, self-referential, unquotiented proof system `DiagProof`,
increasing proof budget from `4` to `150` produces **opposite** phase transitions:

1. **Low budget (`N = 4`)**:
   * Naive Bounded 5-and-10 **escapes** the Spurious Proof Paradox and takes **`$10`**.
   * Bounded `FairBot`s **fail** to cooperate and mutually **defect** `(D, D)`.
2. **High budget (`N = 150`)**:
   * Bounded `FairBot`s (`150, 160`) **succeed** and mutually **cooperate** `(C, C)`.
   * Naive Bounded 5-and-10 **falls into** the Spurious Proof Paradox and drops to **`$5`**.
3. **Always-safe control**:
   * Guarded Bounded 5-and-10 takes **`$10`** at **both** `N = 4` and `N = 150` (and every `N`). -/
theorem capability_inversion_fairBot_vs_fiveTen (v : ℕ → Prop) :
    ((boundedTake10 4).eval v ∧ ¬ (boundedTake5 4).eval v) ∧
    (¬ (DiagProof.boundedFairBotA 4 4).eval v ∧ ¬ (DiagProof.boundedFairBotB 4 4).eval v) ∧
    ((DiagProof.boundedFairBotA 150 160).eval v ∧ (DiagProof.boundedFairBotB 150 160).eval v) ∧
    ((boundedTake5 150).eval v ∧ ¬ (boundedTake10 150).eval v) ∧
    ((guardedBoundedTake10 4).eval v ∧ (guardedBoundedTake10 150).eval v) := by
  have h510_low := boundedTake5_escapes_below_five (N := 4) (by omega) v
  have hfb_low := DiagProof.diagProof_boundedFairBot_mutual_defection_below_five
    (N := 4) (M := 4) (by omega) (by omega) v
  have hfb_high := DiagProof.diagProof_boundedFairBot_coop (N := 150) (M := 160)
    (by omega) (by omega)
  have h510_high := boundedTake5_takes_five_of_ge (N := 150) (by omega) v
  have hguard_low := guardedBoundedTake5_always_takes_ten 4 v
  have hguard_high := guardedBoundedTake5_always_takes_ten 150 v
  exact ⟨⟨h510_low.2, h510_low.1⟩,
    hfb_low,
    ⟨DiagProof.sound hfb_high.1 v, DiagProof.sound hfb_high.2 v⟩,
    h510_high,
    ⟨hguard_low.2, hguard_high.2⟩⟩

end Rati.Modal.Intensional
