/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.BoundedLob

/-!
# Intensional / Syntactic Bounded Löb & Resource-Bounded Cooperation (Critch 2016)

In `Rati.Modal.BoundedLob`, any quotiented `HeytingAlgebra` identifies provably equivalent
propositions (`a ≤ b` forces `a ⇨ b = ⊤`), collapsing proof length of `a ⇨ b` to `0` once
semantic entailment holds. This module removes the quotient and formalizes **genuine intensional
resource-bounded provability**, inspired by Andrew Critch's *Parametric Bounded Löb's Theorem
and Robust Cooperation of Bounded Agents* (arXiv:1602.04184).

## Main definitions & results

1. **Unquotiented Resource-Graded Systems (`IntensionalBoundedSystem`)**:
   * A type of unquotiented sentences `Form` with `imp` (`⟶`), `top`, `bot`, and resource-bounded
     provability syntax `box k φ` (`□[k] φ`), together with an intensional derivation judgment
     `Prov k φ` ("`φ` has a proof of cost/length `≤ k`") tracking exact costs for Modus Ponens
     (`mpCost`), proof verification (`verif k`), propositional combinators (`kAxCost`, `sAxCost`),
     budget monotonicity (`monoCost`), internalized bounded K (`boxMpCost`), and internalized
     bounded Axiom 4 (`boxFourCost`).
2. **Exact Intensional Bounded Löb (`intensional_bounded_lob`)**:
   * Tracks every single proof-length cost through the diagonal sentence `ψ ↔ (□[N] ψ ⟶ φ)` and
     bounded reflection `□[M] φ ⟶ φ`, producing exact closed-form threshold inequalities
     `lobInnerBudget ≤ M` and `lobDiagThreshold ≤ N` yielding `Prov (lobConclusionCost ...) φ`.
3. **Parametric Bounded Löb Theorem (`parametric_bounded_lob_at`,
   `parametric_bounded_lob_eventually`, `parametric_bounded_lob_const_schema`)**:
   * Lifts the exact bound to parametric sentence families `φ : ℕ → Form` with growing budgets
     `N, f : ℕ → ℕ`, including an explicit threshold `k̂` whenever schema costs are uniformly
     bounded.
4. **Intensional Bounded `FairBot` Cooperation (`intensional_boundedFairBot_coop`,
   `parametric_boundedFairBot_coop`)**:
   * Proves mutual cooperation of two intensional bounded `FairBot`s with budgets `(N, M)` under
     explicit asymmetric verification inequalities—with zero unbounded Löb and zero quotienting.
5. **Concrete Unquotiented Hilbert Proof-Tree Model (`SynForm`, `SynProof`)**:
   * Proves soundness (`SynProof.sound`), consistency (`SynProof.consistent`), **genuine
     intensional non-collapse** (`intensional_non_collapse`: `⊤` has proof cost `1` while the
     semantically equivalent tautology `atom 0 ⟶ atom 0` has **exact minimum proof cost `5`**,
     separating `□[4] ⊤` from `□[4] (atom 0 ⟶ atom 0)`!), a **sharp phase transition at `N = 5`**
     (`selfFairBot_phase_transition`), and an explicit numeric instantiation for bounded FairBots
     (`synProof_boundedFairBot_coop`).
-/

namespace Rati.Modal.Intensional

/-! ### 1. Abstract Unquotiented Resource-Bounded Provability Systems -/

/-- An unquotiented, resource-graded provability system tracking exact proof-length/cost budgets
for Modus Ponens, proof verification (`Σ₁`-completeness), and internalized Hilbert–Bernays–Löb
principles—without collapsing provably equivalent formulas. -/
class IntensionalBoundedSystem (Form : Type*) where
  /-- Syntactic implication `φ ⟶ ψ`. -/
  imp : Form → Form → Form
  /-- Syntactic truth `⊤`. -/
  top : Form
  /-- Syntactic falsity `⊥`. -/
  bot : Form
  /-- Syntactic resource-bounded provability `□[k] φ` ("provable with cost ≤ k"). -/
  box : ℕ → Form → Form
  /-- Intensional bounded provability judgment: `Prov k φ` means `φ` has a proof of cost `≤ k`. -/
  Prov : ℕ → Form → Prop
  /-- Overhead cost of applying Modus Ponens. -/
  mpCost : ℕ
  /-- Verification overhead: a proof of cost `k` yields a proof of `□[k] φ` of cost `verif k`. -/
  verif : ℕ → ℕ
  /-- Cost of the propositional K axiom `φ ⟶ (ψ ⟶ φ)`. -/
  kAxCost : ℕ
  /-- Cost of the propositional S axiom `(φ ⟶ (ψ ⟶ χ)) ⟶ ((φ ⟶ ψ) ⟶ (φ ⟶ χ))`. -/
  sAxCost : ℕ
  /-- Cost of proving budget monotonicity `□[m] φ ⟶ □[n] φ` for `m ≤ n`. -/
  monoCost : ℕ → ℕ → ℕ
  /-- Cost of proving internalized bounded K:
  `□[m] (φ ⟶ ψ) ⟶ (□[n] φ ⟶ □[m + n + mpCost] ψ)`. -/
  boxMpCost : ℕ → ℕ → ℕ
  /-- Cost of proving internalized bounded Axiom 4: `□[k] φ ⟶ □[verif k] (□[k] φ)`. -/
  boxFourCost : ℕ → ℕ
  /-- Increasing the proof budget preserves provability. -/
  prov_mono : ∀ {k₁ k₂ : ℕ} {φ : Form}, k₁ ≤ k₂ → Prov k₁ φ → Prov k₂ φ
  /-- Resource-tracked Modus Ponens. -/
  prov_mp : ∀ {k₁ k₂ : ℕ} {φ ψ : Form},
    Prov k₁ (imp φ ψ) → Prov k₂ φ → Prov (k₁ + k₂ + mpCost) ψ
  /-- Propositional K axiom. -/
  prov_kAx : ∀ φ ψ : Form, Prov kAxCost (imp φ (imp ψ φ))
  /-- Propositional S axiom. -/
  prov_sAx : ∀ φ ψ χ : Form,
    Prov sAxCost (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  /-- Resource-tracked necessitation (bounded `Σ₁`-completeness). -/
  prov_nec : ∀ {k : ℕ} {φ : Form}, Prov k φ → Prov (verif k) (box k φ)
  /-- Internalized budget monotonicity. -/
  prov_box_mono : ∀ {m n : ℕ} (φ : Form), m ≤ n → Prov (monoCost m n) (imp (box m φ) (box n φ))
  /-- Internalized bounded Axiom K. -/
  prov_box_mp : ∀ (m n : ℕ) (φ ψ : Form),
    Prov (boxMpCost m n) (imp (box m (imp φ ψ)) (imp (box n φ) (box (m + n + mpCost) ψ)))
  /-- Internalized bounded Axiom 4. -/
  prov_box_four : ∀ (k : ℕ) (φ : Form),
    Prov (boxFourCost k) (imp (box k φ) (box (verif k) (box k φ)))

namespace IntensionalBoundedSystem

scoped[IntensionalLob] infixr:25 " ⟶ " =>
  Rati.Modal.Intensional.IntensionalBoundedSystem.imp
scoped[IntensionalLob] notation:75 "□⟨" k "⟩ " φ:75 =>
  Rati.Modal.Intensional.IntensionalBoundedSystem.box k φ

open scoped IntensionalLob

variable {Form : Type*} [IntensionalBoundedSystem Form]

/-! ### Resource-Tracked Intuitionistic SK Combinators -/

/-- Exact cost of proving `φ ⟶ φ` via `S K K`. -/
def idCost (Form : Type*) [IntensionalBoundedSystem Form] : ℕ :=
  sAxCost (Form := Form) + kAxCost (Form := Form) + mpCost (Form := Form) +
    kAxCost (Form := Form) + mpCost (Form := Form)

/-- `⊢_{idCost} (φ ⟶ φ)` via `S K K` in any `IntensionalBoundedSystem`. -/
theorem prov_id (φ : Form) : Prov (idCost Form) (φ ⟶ φ) := by
  have h1 := prov_mp (prov_sAx φ (φ ⟶ φ) φ) (prov_kAx φ (φ ⟶ φ))
  have h2 := prov_mp h1 (prov_kAx φ φ)
  exact h2

/-- Exact cost of applying the `S`-combinator to `⊢_{c₁} (φ ⟶ (ψ ⟶ χ))` and `⊢_{c₂} (φ ⟶ ψ)`. -/
def sAppCost (Form : Type*) [IntensionalBoundedSystem Form] (c₁ c₂ : ℕ) : ℕ :=
  sAxCost (Form := Form) + c₁ + mpCost (Form := Form) + c₂ + mpCost (Form := Form)

/-- Resource-tracked `S`-application: from `⊢_{c₁} (φ ⟶ (ψ ⟶ χ))` and `⊢_{c₂} (φ ⟶ ψ)`,
derive `⊢_{sAppCost c₁ c₂} (φ ⟶ χ)`. -/
theorem prov_sApp {c₁ c₂ : ℕ} {φ ψ χ : Form}
    (h₁ : Prov c₁ (φ ⟶ (ψ ⟶ χ))) (h₂ : Prov c₂ (φ ⟶ ψ)) :
    Prov (sAppCost Form c₁ c₂) (φ ⟶ χ) :=
  prov_mp (prov_mp (prov_sAx φ ψ χ) h₁) h₂

/-- Exact cost of composing `⊢_{c₁} (ψ ⟶ χ)` and `⊢_{c₂} (φ ⟶ ψ)` via the `B`-combinator. -/
def compCost (Form : Type*) [IntensionalBoundedSystem Form] (c₁ c₂ : ℕ) : ℕ :=
  sAppCost Form (kAxCost (Form := Form) + c₁ + mpCost (Form := Form)) c₂

/-- Resource-tracked implication composition (`B`-combinator): from `⊢_{c₁} (ψ ⟶ χ)` and
`⊢_{c₂} (φ ⟶ ψ)`, derive `⊢_{compCost c₁ c₂} (φ ⟶ χ)`. -/
theorem prov_comp {c₁ c₂ : ℕ} {φ ψ χ : Form}
    (h₁ : Prov c₁ (ψ ⟶ χ)) (h₂ : Prov c₂ (φ ⟶ ψ)) :
    Prov (compCost Form c₁ c₂) (φ ⟶ χ) :=
  prov_sApp (prov_mp (prov_kAx (ψ ⟶ χ) φ) h₁) h₂

/-! ### 2. Exact Intensional Bounded Löb's Theorem -/

/-- The inner provability budget produced by chaining internalized K and Axiom 4 on a diagonal
sentence at budget `N` with diagonalization cost `d`:
`lobInnerBudget d N = d + N + mpCost + verif N + mpCost`. -/
def lobInnerBudget (Form : Type*) [IntensionalBoundedSystem Form] (d N : ℕ) : ℕ :=
  (d + N + mpCost (Form := Form)) + verif (Form := Form) N + mpCost (Form := Form)

/-- Cost of deriving `□⟨N⟩ ψ ⟶ □⟨lobInnerBudget d N⟩ φ` from `⊢_d (ψ ⟶ (□⟨N⟩ ψ ⟶ φ))`. -/
def lobStepCost (Form : Type*) [IntensionalBoundedSystem Form] (d N : ℕ) : ℕ :=
  let n₁ := d + N + mpCost (Form := Form)
  let c₁ := boxMpCost (Form := Form) d N + verif (Form := Form) d + mpCost (Form := Form)
  let c₂ := compCost Form (boxMpCost (Form := Form) n₁ (verif (Form := Form) N)) c₁
  sAppCost Form c₂ (boxFourCost (Form := Form) N)

/-- Cost of deriving `□⟨N⟩ ψ ⟶ φ` given reflection `⊢_r (□⟨M⟩ φ ⟶ φ)` with
`lobInnerBudget d N ≤ M`. -/
def lobImpliesCost (Form : Type*) [IntensionalBoundedSystem Form] (d r N M : ℕ) : ℕ :=
  let n₂ := lobInnerBudget Form d N
  let c₃ := lobStepCost Form d N
  let c₄ := compCost Form (monoCost (Form := Form) n₂ M) c₃
  compCost Form r c₄

/-- Exact minimum diagonal budget `N` required to close the bounded Löb proof:
`lobDiagThreshold d r N M = d + lobImpliesCost d r N M + mpCost`. -/
def lobDiagThreshold (Form : Type*) [IntensionalBoundedSystem Form] (d r N M : ℕ) : ℕ :=
  d + lobImpliesCost Form d r N M + mpCost (Form := Form)

/-- Exact cost of the resulting proof of `φ` from `intensional_bounded_lob`. -/
def lobConclusionCost (Form : Type*) [IntensionalBoundedSystem Form] (d r N M : ℕ) : ℕ :=
  lobImpliesCost Form d r N M + verif (Form := Form) N + mpCost (Form := Form)

/-- Core bounded Löb lifting lemma: from `⊢_d (ψ ⟶ (□⟨N⟩ ψ ⟶ φ))`, derive
`⊢_{lobStepCost d N} (□⟨N⟩ ψ ⟶ □⟨lobInnerBudget d N⟩ φ)` with zero unguarded self-reference. -/
theorem prov_lob_step {d N : ℕ} {ψ φ : Form}
    (hdiag₁ : Prov d (ψ ⟶ (□⟨N⟩ ψ ⟶ φ))) :
    Prov (lobStepCost Form d N) (□⟨N⟩ ψ ⟶ □⟨lobInnerBudget Form d N⟩ φ) := by
  have h1 := prov_nec hdiag₁
  have h2 := prov_mp (prov_box_mp d N ψ (□⟨N⟩ ψ ⟶ φ)) h1
  have h3 := prov_comp (prov_box_mp (d + N + mpCost (Form := Form)) (verif (Form := Form) N)
    (□⟨N⟩ ψ) φ) h2
  exact prov_sApp h3 (prov_box_four N ψ)

/-- **Exact Intensional Bounded Löb's Theorem**:
Given a bounded diagonal sentence `ψ` with
`⊢_d (ψ ⟶ (□⟨N⟩ ψ ⟶ φ))` and `⊢_d ((□⟨N⟩ ψ ⟶ φ) ⟶ ψ)`,
and a bounded reflection proof `⊢_r (□⟨M⟩ φ ⟶ φ)`, if:
1. `lobInnerBudget d N ≤ M` (the reflection budget covers verification-inflated proof length), and
2. `lobDiagThreshold d r N M ≤ N` (the diagonal budget covers the assembly proof cost),

then `φ` is provable with exact finite cost `lobConclusionCost d r N M`! -/
theorem intensional_bounded_lob {d r N M : ℕ} {ψ φ : Form}
    (hdiag₁ : Prov d (ψ ⟶ (□⟨N⟩ ψ ⟶ φ)))
    (hdiag₂ : Prov d ((□⟨N⟩ ψ ⟶ φ) ⟶ ψ))
    (hrefl : Prov r (□⟨M⟩ φ ⟶ φ))
    (hM : lobInnerBudget Form d N ≤ M)
    (hN : lobDiagThreshold Form d r N M ≤ N) :
    Prov (lobConclusionCost Form d r N M) φ := by
  have hstep := prov_lob_step hdiag₁
  have hmono := prov_comp (prov_box_mono φ hM) hstep
  have himp : Prov (lobImpliesCost Form d r N M) (□⟨N⟩ ψ ⟶ φ) :=
    prov_comp hrefl hmono
  have hpsi_raw : Prov (lobDiagThreshold Form d r N M) ψ :=
    prov_mp hdiag₂ himp
  have hpsi : Prov N ψ := prov_mono hN hpsi_raw
  have hbox_psi : Prov (verif (Form := Form) N) (□⟨N⟩ ψ) := prov_nec hpsi
  exact prov_mp himp hbox_psi

/-! ### 3. Critch's Parametric Bounded Löb Theorem -/

/-- **Pointwise Effective Parametric Bounded Löb Theorem**:
For any parametric family `φ : ℕ → Form` with reflection budgets `f : ℕ → ℕ`, diagonal budgets
`N : ℕ → ℕ`, and diagonal/reflection costs `d, r : ℕ → ℕ`, at every parameter `k` satisfying the
two explicit resource inequalities, `φ k` is provable within `lobConclusionCost`. -/
theorem parametric_bounded_lob_at
    {φ ψ : ℕ → Form} {d r N f : ℕ → ℕ}
    (hdiag₁ : ∀ k, Prov (d k) (ψ k ⟶ (□⟨N k⟩ (ψ k) ⟶ φ k)))
    (hdiag₂ : ∀ k, Prov (d k) ((□⟨N k⟩ (ψ k) ⟶ φ k) ⟶ ψ k))
    (hrefl : ∀ k, Prov (r k) (□⟨f k⟩ (φ k) ⟶ φ k))
    {k : ℕ}
    (hf : lobInnerBudget Form (d k) (N k) ≤ f k)
    (hN : lobDiagThreshold Form (d k) (r k) (N k) (f k) ≤ N k) :
    Prov (lobConclusionCost Form (d k) (r k) (N k) (f k)) (φ k) :=
  intensional_bounded_lob (hdiag₁ k) (hdiag₂ k) (hrefl k) hf hN

/-- **Asymptotic Critch Parametric Bounded Löb Theorem**:
If the diagonal budget `N k` eventually exceeds the assembly cost `lobDiagThreshold` and the
reflection budget `f k` eventually exceeds `lobInnerBudget`, then there exists an explicit
threshold `k̂` such that for all `k ≥ k̂`, `φ k` is provable within `lobConclusionCost`. -/
theorem parametric_bounded_lob_eventually
    {φ ψ : ℕ → Form} {d r N f : ℕ → ℕ}
    (hdiag₁ : ∀ k, Prov (d k) (ψ k ⟶ (□⟨N k⟩ (ψ k) ⟶ φ k)))
    (hdiag₂ : ∀ k, Prov (d k) ((□⟨N k⟩ (ψ k) ⟶ φ k) ⟶ ψ k))
    (hrefl : ∀ k, Prov (r k) (□⟨f k⟩ (φ k) ⟶ φ k))
    (hgrow : ∃ k₀, ∀ k ≥ k₀,
      lobInnerBudget Form (d k) (N k) ≤ f k ∧
      lobDiagThreshold Form (d k) (r k) (N k) (f k) ≤ N k) :
    ∃ k₀, ∀ k ≥ k₀, Prov (lobConclusionCost Form (d k) (r k) (N k) (f k)) (φ k) := by
  rcases hgrow with ⟨k₀, hk₀⟩
  exact ⟨k₀, fun k hk => parametric_bounded_lob_at hdiag₁ hdiag₂ hrefl (hk₀ k hk).1 (hk₀ k hk).2⟩

/-- **Explicit Threshold under Uniformly Bounded Schema Overhead**:
Whenever the internalized schema costs `monoCost`, `boxMpCost`, `boxFourCost` are uniformly
bounded by a constant `C` (e.g., schematic Hilbert systems or uniformly quantified schemas) and
`d, r` are constants, `lobDiagThreshold d r N M` is bounded by an explicit constant `k̂`
independent of `(N, M)`! Hence for *any* `k ≥ k̂` with `N k ≥ k` and
`f k ≥ d + N k + verif (N k) + 2 * mpCost`, `φ k` is provable! -/
theorem parametric_bounded_lob_const_schema
    {C : ℕ}
    (hmonoC : ∀ m n, monoCost (Form := Form) m n ≤ C)
    (hmpC : ∀ m n, boxMpCost (Form := Form) m n ≤ C)
    (hfourC : ∀ k, boxFourCost (Form := Form) k ≤ C)
    {d r : ℕ} {φ ψ : ℕ → Form} {N f : ℕ → ℕ}
    (hdiag₁ : ∀ k, Prov d (ψ k ⟶ (□⟨N k⟩ (ψ k) ⟶ φ k)))
    (hdiag₂ : ∀ k, Prov d ((□⟨N k⟩ (ψ k) ⟶ φ k) ⟶ ψ k))
    (hrefl : ∀ k, Prov r (□⟨f k⟩ (φ k) ⟶ φ k))
    (hN_ge : ∀ k, k ≤ N k)
    (hf_ge : ∀ k, lobInnerBudget Form d (N k) ≤ f k) :
    let kHat := d + r + verif (Form := Form) d + 4 * C +
      4 * sAxCost (Form := Form) + 3 * kAxCost (Form := Form) + 13 * mpCost (Form := Form)
    ∀ k ≥ kHat, Prov (lobConclusionCost Form d r (N k) (f k)) (φ k) := by
  intro kHat k hk
  refine parametric_bounded_lob_at hdiag₁ hdiag₂ hrefl (hf_ge k) ?_
  have hle_kHat : lobDiagThreshold Form d r (N k) (f k) ≤ kHat := by
    simp only [lobDiagThreshold, lobImpliesCost, lobStepCost, compCost, sAppCost, kHat]
    have h1 := hmpC d (N k)
    have h2 := hmpC (d + N k + mpCost (Form := Form)) (verif (Form := Form) (N k))
    have h3 := hfourC (N k)
    have h4 := hmonoC (lobInnerBudget Form d (N k)) (f k)
    omega
  exact hle_kHat.trans (hk.trans (hN_ge k))

/-! ### Critch's Full `O(log k)` Schema-Overhead Parametric Bounded Löb Theorem -/

private theorem sq_add_one_le_pow_two (m : ℕ) : m * m + 1 ≤ 2 ^ (m + 2) := by
  induction m with
  | zero => decide
  | succ m ih =>
    match m with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have hpow : 2 ^ (m + 2 + 1 + 2) = 2 * 2 ^ (m + 2 + 2) := by
        have heq : m + 2 + 1 + 2 = (m + 2 + 2) + 1 := by omega
        rw [heq, Nat.pow_succ, Nat.mul_comm]
      have hstep : (m + 2 + 1) * (m + 2 + 1) + 1 ≤ 2 * ((m + 2) * (m + 2) + 1) := by
        have h1 : (m + 2 + 1) * (m + 2 + 1) = m * m + 6 * m + 9 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        have h2 : (m + 2) * (m + 2) = m * m + 4 * m + 4 := by
          simp [Nat.mul_add, Nat.add_mul]; omega
        omega
      omega

private theorem log2_le_of_le_pow {n k : ℕ} (h : 2 ^ k ≤ n) : k ≤ Nat.log2 n := by
  by_contra hlt
  have hk : Nat.log2 n + 1 ≤ k := by omega
  have h1 : n < 2 ^ (Nat.log2 n + 1) := by
    have hne : n ≠ 0 := by
      have hp : 0 < 2 ^ k := Nat.two_pow_pos k
      omega
    exact (Nat.log2_lt hne).mp (Nat.lt_succ_self _)
  have h2 : 2 ^ (Nat.log2 n + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

private theorem linear_dominates_log2 (A B : ℕ) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, A * (Nat.log2 n + 1) + B ≤ n := by
  let L := 8 * A + 8
  refine ⟨max (2 ^ L) (2 * B + 1), fun n hn => ?_⟩
  have hn_pow : 2 ^ L ≤ n := (le_max_left _ _).trans hn
  have hn_B : 2 * B + 1 ≤ n := (le_max_right _ _).trans hn
  have hne : n ≠ 0 := by omega
  have hlog_ge : L ≤ Nat.log2 n := log2_le_of_le_pow hn_pow
  have hpow_le : 2 ^ (Nat.log2 n) ≤ n := Nat.log2_self_le hne
  have hsq : Nat.log2 n * Nat.log2 n + 1 ≤ 4 * n := by
    have h1 := sq_add_one_le_pow_two (Nat.log2 n)
    have h2 : 2 ^ (Nat.log2 n + 2) = 4 * 2 ^ (Nat.log2 n) := by
      rw [Nat.pow_add]; omega
    omega
  have hA : 2 * (A * (Nat.log2 n + 1)) ≤ n := by
    have hmul : 8 * A * (Nat.log2 n + 1) ≤ Nat.log2 n * Nat.log2 n := by
      have hL : 8 * A + 8 ≤ Nat.log2 n := hlog_ge
      have hstep : 8 * A * (Nat.log2 n + 1) = 8 * A * Nat.log2 n + 8 * A := by
        rw [Nat.mul_add, Nat.mul_one]
      have hsq_lb : (8 * A + 8) * Nat.log2 n ≤ Nat.log2 n * Nat.log2 n :=
        Nat.mul_le_mul_right _ hL
      have hdist : (8 * A + 8) * Nat.log2 n = 8 * A * Nat.log2 n + 8 * Nat.log2 n := by
        rw [Nat.add_mul]
      omega
    have hassoc : 8 * A * (Nat.log2 n + 1) = 8 * (A * (Nat.log2 n + 1)) := Nat.mul_assoc 8 A _
    omega
  omega

private theorem log2_mul_add_le (K n : ℕ) :
    Nat.log2 (K * n + K) ≤ Nat.log2 (K + 1) + Nat.log2 (n + 1) + 2 := by
  have h1 : K * n + K ≤ (K + 1) * (n + 1) := by
    have : (K + 1) * (n + 1) = K * n + K + n + 1 := by
      simp [Nat.mul_add, Nat.add_mul]; omega
    omega
  have h2 : K + 1 < 2 ^ (Nat.log2 (K + 1) + 1) :=
    (Nat.log2_lt (Nat.succ_ne_zero K)).mp (Nat.lt_succ_self _)
  have h3 : n + 1 < 2 ^ (Nat.log2 (n + 1) + 1) :=
    (Nat.log2_lt (Nat.succ_ne_zero n)).mp (Nat.lt_succ_self _)
  have hprod : (K + 1) * (n + 1) < 2 ^ (Nat.log2 (K + 1) + Nat.log2 (n + 1) + 2) := by
    calc
      (K + 1) * (n + 1)
          < 2 ^ (Nat.log2 (K + 1) + 1) * 2 ^ (Nat.log2 (n + 1) + 1) :=
            Nat.mul_lt_mul'' h2 h3
      _ = 2 ^ ((Nat.log2 (K + 1) + 1) + (Nat.log2 (n + 1) + 1)) := (Nat.pow_add 2 _ _).symm
      _ = 2 ^ (Nat.log2 (K + 1) + Nat.log2 (n + 1) + 2) := by
            congr 1; omega
  have hlt : K * n + K < 2 ^ (Nat.log2 (K + 1) + Nat.log2 (n + 1) + 2) :=
    Nat.lt_of_le_of_lt h1 hprod
  by_cases hz : K * n + K = 0
  · simp [hz]
  · have hlt2 := (Nat.log2_lt hz).mpr hlt
    omega

/-- **Critch's Full `O(log n)` Parametric Bounded Löb Theorem**:
Even when the internalized schema costs `monoCost`, `boxMpCost`, `boxFourCost` grow
**logarithmically** with the proof-length numeral (`≤ C * (Nat.log2 (max m n) + 1)` — matching
Peano Arithmetic's binary numeral encoding!) and `verif`, `f` grow linearly in `N k`,
there exists a threshold `k̂` above which `φ k` is provable for every `k ≥ k̂`! -/
theorem parametric_bounded_lob_log_schema
    {C V F : ℕ}
    (hmonoLog : ∀ m n, monoCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hmpLog : ∀ m n, boxMpCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hfourLog : ∀ k, boxFourCost (Form := Form) k ≤ C * (Nat.log2 k + 1))
    (hverifLin : ∀ n, verif (Form := Form) n ≤ V * n + V)
    {d r : ℕ} {φ ψ : ℕ → Form} {N f : ℕ → ℕ}
    (hdiag₁ : ∀ k, Prov d (ψ k ⟶ (□⟨N k⟩ (ψ k) ⟶ φ k)))
    (hdiag₂ : ∀ k, Prov d ((□⟨N k⟩ (ψ k) ⟶ φ k) ⟶ ψ k))
    (hrefl : ∀ k, Prov r (□⟨f k⟩ (φ k) ⟶ φ k))
    (hN_ge : ∀ k, k ≤ N k)
    (hf_ge : ∀ k, lobInnerBudget Form d (N k) ≤ f k)
    (hf_le : ∀ k, f k ≤ F * N k + F) :
    ∃ kHat : ℕ, ∀ k ≥ kHat, Prov (lobConclusionCost Form d r (N k) (f k)) (φ k) := by
  let K := max (max d (V + 1)) (max F (2 * mpCost (Form := Form) + d + V + 1))
  let baseConst := d + r + verif (Form := Form) d +
    4 * sAxCost (Form := Form) + 3 * kAxCost (Form := Form) + 13 * mpCost (Form := Form)
  let A := 4 * C
  let B := baseConst + 4 * C * (Nat.log2 (K + 1) + 4)
  obtain ⟨n₀, hn₀⟩ := linear_dominates_log2 A B
  refine ⟨n₀, fun k hk => parametric_bounded_lob_at hdiag₁ hdiag₂ hrefl (hf_ge k) ?_⟩
  have hNk_ge : n₀ ≤ N k := hk.trans (hN_ge k)
  have hlog_mono : ∀ {a b : ℕ}, a ≤ b → Nat.log2 a ≤ Nat.log2 b := by
    intro a b hab
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · omega
      · by_contra hlt
        have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
        have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
        have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
          Nat.pow_le_pow_right (by decide) (by omega)
        omega
  have hK_bound : ∀ x : ℕ, x ≤ K * N k + K →
      Nat.log2 x + 1 ≤ Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4) := by
    intro x hx
    have h1 := hlog_mono hx
    have h2 := log2_mul_add_le K (N k)
    have h3 : Nat.log2 (N k + 1) ≤ Nat.log2 (N k) + 1 := by
      have hsucc : N k + 1 ≤ 2 * N k + 2 := by omega
      by_cases hz : N k = 0
      · simp [hz]
      · have hlt : N k + 1 < 2 ^ (Nat.log2 (N k) + 2) := by
          have hlt0 : N k < 2 ^ (Nat.log2 (N k) + 1) :=
            (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
          have hp : 2 ^ (Nat.log2 (N k) + 2) = 2 * 2 ^ (Nat.log2 (N k) + 1) := by
            rw [Nat.pow_succ]; omega
          omega
        have hlt2 : Nat.log2 (N k + 1) < Nat.log2 (N k) + 2 :=
          (Nat.log2_lt (Nat.succ_ne_zero (N k))).mpr hlt
        omega
    omega
  have h1 : boxMpCost (Form := Form) d (N k) ≤
      C * (Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4)) := by
    refine (hmpLog d (N k)).trans (Nat.mul_le_mul_left C (hK_bound _ ?_))
    have : d ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have : 1 ≤ K := by
      have : V + 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hmul : N k ≤ K * N k := Nat.le_mul_of_pos_left (N k) (by omega)
    omega
  have h2 : boxMpCost (Form := Form) (d + N k + mpCost (Form := Form))
      (verif (Form := Form) (N k)) ≤
      C * (Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4)) := by
    refine (hmpLog _ _).trans (Nat.mul_le_mul_left C (hK_bound _ ?_))
    have hV : verif (Form := Form) (N k) ≤ V * N k + V := hverifLin (N k)
    have hVK : V ≤ K := by
      have : V + 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have h1K : 1 ≤ K := by
      have : V + 1 ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
      omega
    have hdmK : d + mpCost (Form := Form) ≤ K := by
      have : 2 * mpCost (Form := Form) + d + V + 1 ≤ K :=
        le_trans (le_max_right _ _) (le_max_right _ _)
      omega
    have hmul1 : N k ≤ K * N k := Nat.le_mul_of_pos_left (N k) (by omega)
    have hmulV : V * N k ≤ K * N k := Nat.mul_le_mul_right (N k) hVK
    omega
  have h3 : boxFourCost (Form := Form) (N k) ≤
      C * (Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4)) := by
    refine (hfourLog (N k)).trans (Nat.mul_le_mul_left C ?_)
    omega
  have h4 : monoCost (Form := Form) (lobInnerBudget Form d (N k)) (f k) ≤
      C * (Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4)) := by
    refine (hmonoLog _ _).trans (Nat.mul_le_mul_left C (hK_bound _ ?_))
    have hle_f : max (lobInnerBudget Form d (N k)) (f k) = f k := max_eq_right (hf_ge k)
    rw [hle_f]
    have hFK : F ≤ K := le_trans (le_max_left _ _) (le_max_right _ _)
    have hmulF : F * N k ≤ K * N k := Nat.mul_le_mul_right (N k) hFK
    have := hf_le k
    omega
  have htot : lobDiagThreshold Form d r (N k) (f k) ≤ A * (Nat.log2 (N k) + 1) + B := by
    simp only [lobDiagThreshold, lobImpliesCost, lobStepCost, compCost, sAppCost,
      A, B, baseConst]
    have hdist : 4 * (C * (Nat.log2 (N k) + 1 + (Nat.log2 (K + 1) + 4))) =
        4 * C * (Nat.log2 (N k) + 1) + 4 * C * (Nat.log2 (K + 1) + 4) := by
      rw [← Nat.mul_assoc, Nat.mul_add]
    omega
  exact htot.trans (hn₀ (N k) hNk_ge)

private theorem log2_mono {a b : ℕ} (hab : a ≤ b) : Nat.log2 a ≤ Nat.log2 b := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · omega
    · by_contra hlt
      have h1 : 2 ^ Nat.log2 a ≤ a := Nat.log2_self_le ha
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have h3 : 2 ^ (Nat.log2 b + 1) ≤ 2 ^ Nat.log2 a :=
        Nat.pow_le_pow_right (by decide) (by omega)
      omega

private theorem log2_mul_le (a b : ℕ) : Nat.log2 (a * b) ≤ Nat.log2 a + Nat.log2 b + 1 := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hab : a * b ≠ 0 := Nat.mul_ne_zero ha hb
      have h1 : a < 2 ^ (Nat.log2 a + 1) := (Nat.log2_lt ha).mp (Nat.lt_succ_self _)
      have h2 : b < 2 ^ (Nat.log2 b + 1) := (Nat.log2_lt hb).mp (Nat.lt_succ_self _)
      have hprod : a * b < 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by
        calc
          a * b < 2 ^ (Nat.log2 a + 1) * 2 ^ (Nat.log2 b + 1) := Nat.mul_lt_mul'' h1 h2
          _ = 2 ^ ((Nat.log2 a + 1) + (Nat.log2 b + 1)) := (Nat.pow_add 2 _ _).symm
          _ = 2 ^ (Nat.log2 a + Nat.log2 b + 2) := by congr 1; omega
      have hlt := (Nat.log2_lt hab).mpr hprod
      omega

private theorem log2_pow_le (a p : ℕ) : Nat.log2 (a ^ p) ≤ p * (Nat.log2 a + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Nat.pow_succ]
    have hmul := log2_mul_le (a ^ p) a
    have hstep : (p + 1) * (Nat.log2 a + 1) = p * (Nat.log2 a + 1) + (Nat.log2 a + 1) := by
      rw [Nat.add_mul, Nat.one_mul]
    omega

private theorem log2_succ_le (n : ℕ) : Nat.log2 (n + 1) ≤ Nat.log2 n + 1 := by
  by_cases hz : n = 0
  · simp [hz]
  · have hlt : n + 1 < 2 ^ (Nat.log2 n + 2) := by
      have hlt0 : n < 2 ^ (Nat.log2 n + 1) := (Nat.log2_lt hz).mp (Nat.lt_succ_self _)
      have hp : 2 ^ (Nat.log2 n + 2) = 2 * 2 ^ (Nat.log2 n + 1) := by
        rw [Nat.pow_succ, Nat.mul_comm]
      omega
    have hlt2 : Nat.log2 (n + 1) < Nat.log2 n + 2 :=
      (Nat.log2_lt (Nat.succ_ne_zero n)).mpr hlt
    omega

private theorem log2_mul_pow_succ_le (K n p : ℕ) :
    Nat.log2 (K * (n + 1) ^ p) ≤ p * Nat.log2 n + (Nat.log2 K + 2 * p + 1) := by
  have h1 := log2_mul_le K ((n + 1) ^ p)
  have h2 := log2_pow_le (n + 1) p
  have h3 := log2_succ_le n
  have h4 : p * (Nat.log2 (n + 1) + 1) ≤ p * (Nat.log2 n + 2) :=
    Nat.mul_le_mul_left p (by omega)
  have h5 : p * (Nat.log2 n + 2) = p * Nat.log2 n + 2 * p := by
    rw [Nat.mul_add, Nat.mul_comm p 2]
  omega

/-- **Critch's Full Polynomial-Verification Parametric Bounded Löb Theorem**:
Generalizes `parametric_bounded_lob_log_schema` to **arbitrary polynomial** verification
overhead `verif n ≤ V * (n + 1) ^ p` and **arbitrary polynomial** reflection budget growth
`f k ≤ F * (N k + 1) ^ q` (for any degrees `p, q : ℕ`), under `O(log n)` schema overhead!
Matches real Turing/PA proof-checking complexity in Critch (2016). -/
theorem parametric_bounded_lob_poly
    {C V F p q : ℕ}
    (hmonoLog : ∀ m n, monoCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hmpLog : ∀ m n, boxMpCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hfourLog : ∀ k, boxFourCost (Form := Form) k ≤ C * (Nat.log2 k + 1))
    (hverifPoly : ∀ n, verif (Form := Form) n ≤ V * (n + 1) ^ p)
    {d r : ℕ} {φ ψ : ℕ → Form} {N f : ℕ → ℕ}
    (hdiag₁ : ∀ k, Prov d (ψ k ⟶ (□⟨N k⟩ (ψ k) ⟶ φ k)))
    (hdiag₂ : ∀ k, Prov d ((□⟨N k⟩ (ψ k) ⟶ φ k) ⟶ ψ k))
    (hrefl : ∀ k, Prov r (□⟨f k⟩ (φ k) ⟶ φ k))
    (hN_ge : ∀ k, k ≤ N k)
    (hf_ge : ∀ k, lobInnerBudget Form d (N k) ≤ f k)
    (hf_poly : ∀ k, f k ≤ F * (N k + 1) ^ q) :
    ∃ kHat : ℕ, ∀ k ≥ kHat, Prov (lobConclusionCost Form d r (N k) (f k)) (φ k) := by
  let deg := max (max p q) 1
  let K := max (max V F) (d + mpCost (Form := Form) + 1)
  let baseConst := d + r + verif (Form := Form) d +
    4 * sAxCost (Form := Form) + 3 * kAxCost (Form := Form) + 13 * mpCost (Form := Form)
  let A := 4 * C * deg
  let B := baseConst + 4 * C * (Nat.log2 K + 2 * deg + 2)
  obtain ⟨n₀, hn₀⟩ := linear_dominates_log2 A B
  refine ⟨n₀, fun k hk => parametric_bounded_lob_at hdiag₁ hdiag₂ hrefl (hf_ge k) ?_⟩
  have hNk_ge : n₀ ≤ N k := hk.trans (hN_ge k)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (N k + 1) ^ a ≤ (N k + 1) ^ b :=
    fun hab => Nat.pow_le_pow_right (Nat.succ_pos _) hab
  have hbound : ∀ x : ℕ, x ≤ K * (N k + 1) ^ deg →
      Nat.log2 x + 1 ≤ deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2) := by
    intro x hx
    have h1 := log2_mono hx
    have h2 := log2_mul_pow_succ_le K (N k) deg
    have h3 : deg * (Nat.log2 (N k) + 1) = deg * Nat.log2 (N k) + deg := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have h1deg : N k + 1 ≤ (N k + 1) ^ deg := by
    calc
      N k + 1 = (N k + 1) ^ 1 := (Nat.pow_one _).symm
      _ ≤ (N k + 1) ^ deg := hpow_mono (le_max_right _ _)
  have h1 : boxMpCost (Form := Form) d (N k) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hmpLog d (N k)).trans (Nat.mul_le_mul_left C (hbound _ ?_))
    have hdm : d + mpCost (Form := Form) + 1 ≤ K := le_max_right _ _
    have hpos : 1 ≤ (N k + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hle1 : d ≤ K * (N k + 1) ^ deg :=
      (by omega : d ≤ K).trans (Nat.le_mul_of_pos_right K hpos)
    have hle2 : N k ≤ K * (N k + 1) ^ deg :=
      (by omega : N k ≤ N k + 1).trans (h1deg.trans (Nat.le_mul_of_pos_left _ (by omega)))
    omega
  have h2 : boxMpCost (Form := Form) (d + N k + mpCost (Form := Form))
      (verif (Form := Form) (N k)) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hmpLog _ _).trans (Nat.mul_le_mul_left C (hbound _ ?_))
    have hV : verif (Form := Form) (N k) ≤ V * (N k + 1) ^ p := hverifPoly (N k)
    have hVK : V ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hpdeg : p ≤ deg := le_trans (le_max_left _ _) (le_max_left _ _)
    have hleV : verif (Form := Form) (N k) ≤ K * (N k + 1) ^ deg :=
      hV.trans (Nat.mul_le_mul hVK (hpow_mono hpdeg))
    have hdm : d + mpCost (Form := Form) + 1 ≤ K := le_max_right _ _
    have hleL : d + N k + mpCost (Form := Form) ≤ K * (N k + 1) ^ deg := by
      have hmul1 : K * (N k + 1) ≤ K * (N k + 1) ^ deg := Nat.mul_le_mul_left K h1deg
      have hmul2 : (d + mpCost (Form := Form) + 1) * (N k + 1) ≤ K * (N k + 1) :=
        Nat.mul_le_mul_right _ hdm
      have hexp : (d + mpCost (Form := Form) + 1) * (N k + 1) =
          (d + mpCost (Form := Form)) * N k + (d + mpCost (Form := Form)) + N k + 1 := by
        simp [Nat.mul_add, Nat.add_mul]; omega
      omega
    omega
  have h3 : boxFourCost (Form := Form) (N k) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hfourLog (N k)).trans (Nat.mul_le_mul_left C ?_)
    have hdeg1 : 1 ≤ deg := le_max_right _ _
    have hmul : Nat.log2 (N k) + 1 ≤ deg * (Nat.log2 (N k) + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h4 : monoCost (Form := Form) (lobInnerBudget Form d (N k)) (f k) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hmonoLog _ _).trans (Nat.mul_le_mul_left C (hbound _ ?_))
    rw [max_eq_right (hf_ge k)]
    have hFK : F ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    have hqdeg : q ≤ deg := le_trans (le_max_right _ _) (le_max_left _ _)
    exact (hf_poly k).trans (Nat.mul_le_mul hFK (hpow_mono hqdeg))
  have htot : lobDiagThreshold Form d r (N k) (f k) ≤ A * (Nat.log2 (N k) + 1) + B := by
    simp only [lobDiagThreshold, lobImpliesCost, lobStepCost, compCost, sAppCost,
      A, B, baseConst]
    have hdist :
        4 * (C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2))) =
        4 * C * deg * (Nat.log2 (N k) + 1) + 4 * C * (Nat.log2 K + 2 * deg + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
    omega
  exact htot.trans (hn₀ (N k) hNk_ge)

/-! ### 4. Intensional Bounded `FairBot` Cooperation -/

/-- Exact cost of proving `□⟨N⟩ (C_A ⟶ C_B) ⟶ (C_B ⟶ C_A)` from A's spec `sA` and K-weakening. -/
def fbWeakenCost (Form : Type*) [IntensionalBoundedSystem Form] (sA : ℕ) : ℕ :=
  compCost Form (kAxCost (Form := Form)) sA

/-- Minimum budget `M` required for `FairBot_B` to verify `FairBot_A`'s `N`-bounded proof. -/
def fbRequiredM (Form : Type*) [IntensionalBoundedSystem Form] (sA N : ℕ) : ℕ :=
  fbWeakenCost Form sA + verif (Form := Form) N + mpCost (Form := Form)

/-- Cost of proving `C_A ⟶ C_B` given specs `(sA, sB)` and budgets `(N, M)` with
`fbRequiredM sA N ≤ M`. -/
def fbImpCost (Form : Type*) [IntensionalBoundedSystem Form] (sA sB N M : ℕ) : ℕ :=
  let q₀ := fbWeakenCost Form sA
  let mReq := fbRequiredM Form sA N
  let p₁ := compCost Form (boxFourCost (Form := Form) N) sA
  let p₂ := boxMpCost (Form := Form) q₀ (verif (Form := Form) N) +
    verif (Form := Form) q₀ + mpCost (Form := Form)
  let p₃ := compCost Form p₂ p₁
  let p₄ := compCost Form (monoCost (Form := Form) mReq M) p₃
  compCost Form sB p₄

/-- **Intensional Bounded `FairBot` Mutual Cooperation (No Unbounded Löb, No Quotienting!)**:
Suppose `A` is an intensional bounded `FairBot` at budget `N` (spec cost `sA`) and `B` is an
intensional bounded `FairBot` at budget `M` (spec cost `sB`):
- `⊢_{sA} (C_A ⟶ □⟨N⟩ (C_A ⟶ C_B))` and `⊢_{sA} (□⟨N⟩ (C_A ⟶ C_B) ⟶ C_A)`
- `⊢_{sB} (□⟨M⟩ (C_B ⟶ C_A) ⟶ C_B)`

If:
1. `fbRequiredM sA N ≤ M` (`B`'s budget suffices to verify `A`'s `N`-bounded proof), and
2. `fbImpCost sA sB N M ≤ N` (`A`'s budget suffices to execute the implication proof),

then **both** bounded FairBots provably cooperate with explicit finite proof costs! -/
theorem intensional_boundedFairBot_coop {sA sB N M : ℕ} {C_A C_B : Form}
    (hA₁ : Prov sA (C_A ⟶ □⟨N⟩ (C_A ⟶ C_B)))
    (hA₂ : Prov sA (□⟨N⟩ (C_A ⟶ C_B) ⟶ C_A))
    (hB₂ : Prov sB (□⟨M⟩ (C_B ⟶ C_A) ⟶ C_B))
    (hM : fbRequiredM Form sA N ≤ M)
    (hN : fbImpCost Form sA sB N M ≤ N) :
    Prov (sA + verif (Form := Form) N + mpCost (Form := Form)) C_A ∧
    Prov (fbImpCost Form sA sB N M +
      (sA + verif (Form := Form) N + mpCost (Form := Form)) + mpCost (Form := Form)) C_B := by
  have hp₁ := prov_comp (prov_box_four N (C_A ⟶ C_B)) hA₁
  have hq₀ : Prov (fbWeakenCost Form sA) (□⟨N⟩ (C_A ⟶ C_B) ⟶ (C_B ⟶ C_A)) :=
    prov_comp (prov_kAx C_A C_B) hA₂
  have hp₂ := prov_mp
    (prov_box_mp (fbWeakenCost Form sA) (verif (Form := Form) N) (□⟨N⟩ (C_A ⟶ C_B)) (C_B ⟶ C_A))
    (prov_nec hq₀)
  have hp₃ := prov_comp hp₂ hp₁
  have hp₄ := prov_comp (prov_box_mono (C_B ⟶ C_A) hM) hp₃
  have hAB : Prov (fbImpCost Form sA sB N M) (C_A ⟶ C_B) := prov_comp hB₂ hp₄
  have hAB_N : Prov N (C_A ⟶ C_B) := prov_mono hN hAB
  have hA_coop : Prov (sA + verif (Form := Form) N + mpCost (Form := Form)) C_A :=
    prov_mp hA₂ (prov_nec hAB_N)
  have hB_coop := prov_mp hAB hA_coop
  exact ⟨hA_coop, hB_coop⟩

/-- **Parametric Bounded `FairBot` Cooperation**:
Under uniformly bounded schema costs `≤ C`, for any parametric bounded FairBot family with
`k ≤ N k` and `fbRequiredM sA (N k) ≤ M k`, there is an explicit threshold `k̂` above which
every pair `(FairBot_{N k}, FairBot_{M k})` provably mutually cooperates! -/
theorem parametric_boundedFairBot_coop
    {C : ℕ}
    (hmonoC : ∀ m n, monoCost (Form := Form) m n ≤ C)
    (hmpC : ∀ m n, boxMpCost (Form := Form) m n ≤ C)
    (hfourC : ∀ k, boxFourCost (Form := Form) k ≤ C)
    {sA sB : ℕ} {C_A C_B : ℕ → Form} {N M : ℕ → ℕ}
    (hA₁ : ∀ k, Prov sA (C_A k ⟶ □⟨N k⟩ (C_A k ⟶ C_B k)))
    (hA₂ : ∀ k, Prov sA (□⟨N k⟩ (C_A k ⟶ C_B k) ⟶ C_A k))
    (hB₂ : ∀ k, Prov sB (□⟨M k⟩ (C_B k ⟶ C_A k) ⟶ C_B k))
    (hN_ge : ∀ k, k ≤ N k)
    (hM_ge : ∀ k, fbRequiredM Form sA (N k) ≤ M k) :
    let kHat := sA + sB + verif (Form := Form) (fbWeakenCost Form sA) + 3 * C +
      4 * sAxCost (Form := Form) + 4 * kAxCost (Form := Form) + 13 * mpCost (Form := Form)
    ∀ k ≥ kHat,
      Prov (sA + verif (Form := Form) (N k) + mpCost (Form := Form)) (C_A k) ∧
      Prov (fbImpCost Form sA sB (N k) (M k) +
        (sA + verif (Form := Form) (N k) + mpCost (Form := Form)) + mpCost (Form := Form))
        (C_B k) := by
  intro kHat k hk
  refine intensional_boundedFairBot_coop (hA₁ k) (hA₂ k) (hB₂ k) (hM_ge k) ?_
  have hle : fbImpCost Form sA sB (N k) (M k) ≤ kHat := by
    simp only [fbImpCost, compCost, sAppCost, kHat]
    have h1 := hfourC (N k)
    have h2 := hmpC (fbWeakenCost Form sA) (verif (Form := Form) (N k))
    have h3 := hmonoC (fbRequiredM Form sA (N k)) (M k)
    omega
  exact hle.trans (hk.trans (hN_ge k))

/-- **Critch-Style `O(log n)` + Polynomial-Verification Parametric Bounded `FairBot` Cooperation**:
Even when internalized schema costs grow logarithmically (`≤ C * (Nat.log2 (max m n) + 1)`) and
`verif` and `M k` grow polynomially (`verif n ≤ V * (n + 1) ^ p`, `M k ≤ F * (N k + 1) ^ q`),
there exists a threshold `k̂` above which `FairBot_{N k}` and `FairBot_{M k}` mutually cooperate! -/
theorem parametric_boundedFairBot_coop_log
    {C V F p q : ℕ}
    (hmonoLog : ∀ m n, monoCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hmpLog : ∀ m n, boxMpCost (Form := Form) m n ≤ C * (Nat.log2 (max m n) + 1))
    (hfourLog : ∀ k, boxFourCost (Form := Form) k ≤ C * (Nat.log2 k + 1))
    (hverifPoly : ∀ n, verif (Form := Form) n ≤ V * (n + 1) ^ p)
    {sA sB : ℕ} {C_A C_B : ℕ → Form} {N M : ℕ → ℕ}
    (hA₁ : ∀ k, Prov sA (C_A k ⟶ □⟨N k⟩ (C_A k ⟶ C_B k)))
    (hA₂ : ∀ k, Prov sA (□⟨N k⟩ (C_A k ⟶ C_B k) ⟶ C_A k))
    (hB₂ : ∀ k, Prov sB (□⟨M k⟩ (C_B k ⟶ C_A k) ⟶ C_B k))
    (hN_ge : ∀ k, k ≤ N k)
    (hM_ge : ∀ k, fbRequiredM Form sA (N k) ≤ M k)
    (hM_poly : ∀ k, M k ≤ F * (N k + 1) ^ q) :
    ∃ kHat : ℕ, ∀ k ≥ kHat,
      Prov (sA + verif (Form := Form) (N k) + mpCost (Form := Form)) (C_A k) ∧
      Prov (fbImpCost Form sA sB (N k) (M k) +
        (sA + verif (Form := Form) (N k) + mpCost (Form := Form)) + mpCost (Form := Form))
        (C_B k) := by
  let deg := max (max p q) 1
  let q₀ := fbWeakenCost Form sA
  let K := max (max V F) (q₀ + 1)
  let baseConst := sA + sB + verif (Form := Form) q₀ +
    4 * sAxCost (Form := Form) + 4 * kAxCost (Form := Form) + 13 * mpCost (Form := Form)
  let A := 3 * C * deg
  let B := baseConst + 3 * C * (Nat.log2 K + 2 * deg + 2)
  obtain ⟨n₀, hn₀⟩ := linear_dominates_log2 A B
  refine ⟨n₀, fun k hk => intensional_boundedFairBot_coop (hA₁ k) (hA₂ k) (hB₂ k) (hM_ge k) ?_⟩
  have hNk_ge : n₀ ≤ N k := hk.trans (hN_ge k)
  have hpow_mono : ∀ {a b : ℕ}, a ≤ b → (N k + 1) ^ a ≤ (N k + 1) ^ b :=
    fun hab => Nat.pow_le_pow_right (Nat.succ_pos _) hab
  have hbound : ∀ x : ℕ, x ≤ K * (N k + 1) ^ deg →
      Nat.log2 x + 1 ≤ deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2) := by
    intro x hx
    have h1 := log2_mono hx
    have h2 := log2_mul_pow_succ_le K (N k) deg
    have h3 : deg * (Nat.log2 (N k) + 1) = deg * Nat.log2 (N k) + deg := by
      rw [Nat.mul_add, Nat.mul_one]
    omega
  have h1 : boxFourCost (Form := Form) (N k) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hfourLog (N k)).trans (Nat.mul_le_mul_left C ?_)
    have hdeg1 : 1 ≤ deg := le_max_right _ _
    have hmul : Nat.log2 (N k) + 1 ≤ deg * (Nat.log2 (N k) + 1) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  have h2 : boxMpCost (Form := Form) q₀ (verif (Form := Form) (N k)) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hmpLog _ _).trans (Nat.mul_le_mul_left C (hbound _ ?_))
    have hpos : 1 ≤ (N k + 1) ^ deg := Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hqK : q₀ ≤ K * (N k + 1) ^ deg :=
      (by have : q₀ + 1 ≤ K := le_max_right _ _; omega : q₀ ≤ K).trans
        (Nat.le_mul_of_pos_right K hpos)
    have hVK : V ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
    have hpdeg : p ≤ deg := le_trans (le_max_left _ _) (le_max_left _ _)
    have hV : verif (Form := Form) (N k) ≤ K * (N k + 1) ^ deg :=
      (hverifPoly (N k)).trans (Nat.mul_le_mul hVK (hpow_mono hpdeg))
    omega
  have h3 : monoCost (Form := Form) (fbRequiredM Form sA (N k)) (M k) ≤
      C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2)) := by
    refine (hmonoLog _ _).trans (Nat.mul_le_mul_left C (hbound _ ?_))
    rw [max_eq_right (hM_ge k)]
    have hFK : F ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    have hqdeg : q ≤ deg := le_trans (le_max_right _ _) (le_max_left _ _)
    exact (hM_poly k).trans (Nat.mul_le_mul hFK (hpow_mono hqdeg))
  have htot : fbImpCost Form sA sB (N k) (M k) ≤ A * (Nat.log2 (N k) + 1) + B := by
    simp only [fbImpCost, compCost, sAppCost, A, B, baseConst]
    dsimp only [q₀] at h2 ⊢
    have hdist :
        3 * (C * (deg * (Nat.log2 (N k) + 1) + (Nat.log2 K + 2 * deg + 2))) =
        3 * C * deg * (Nat.log2 (N k) + 1) + 3 * C * (Nat.log2 K + 2 * deg + 2) := by
      rw [← Nat.mul_assoc, Nat.mul_add, ← Nat.mul_assoc]
    omega
  exact htot.trans (hn₀ (N k) hNk_ge)

/-! ### 4b. Single-Verification-Level `(m + 2)`-Player Bounded Cyclic `FairBot` Ring -/

/-- One backward propagation step along a bounded `FairBot` ring: given a proof of cost `c` that
Player `0`'s trigger `P₀ := □⟨N₀⟩ (C 0 ⟶ C 1)` implies `C j`, and Player `i`'s FairBot spec
`⊢_s (□⟨Ni⟩ (C i ⟶ C j) ⟶ C i)` with budget `Ni ≥ compCost kAxCost c + verif N₀ + mpCost`,
derives `P₀ ⟶ C i` **without** increasing verification depth beyond a single `verif N₀`! -/
def ringStepReqM (Form : Type*) [IntensionalBoundedSystem Form] (N₀ c : ℕ) : ℕ :=
  compCost Form (kAxCost (Form := Form)) c + verif (Form := Form) N₀ + mpCost (Form := Form)

def ringStepCost (Form : Type*) [IntensionalBoundedSystem Form] (s N₀ Ni c : ℕ) : ℕ :=
  let q := compCost Form (kAxCost (Form := Form)) c
  let mReq := ringStepReqM Form N₀ c
  let p₂ := boxMpCost (Form := Form) q (verif (Form := Form) N₀) +
    verif (Form := Form) q + mpCost (Form := Form)
  let p₃ := compCost Form p₂ (boxFourCost (Form := Form) N₀)
  let p₄ := compCost Form (monoCost (Form := Form) mReq Ni) p₃
  compCost Form s p₄

theorem prov_ring_step {s N₀ Ni c : ℕ} {P₀_inner C_i C_j : Form}
    (hprev : Prov c (□⟨N₀⟩ P₀_inner ⟶ C_j))
    (hspec : Prov s (□⟨Ni⟩ (C_i ⟶ C_j) ⟶ C_i))
    (hNi : ringStepReqM Form N₀ c ≤ Ni) :
    Prov (ringStepCost Form s N₀ Ni c) (□⟨N₀⟩ P₀_inner ⟶ C_i) := by
  have hq : Prov (compCost Form (kAxCost (Form := Form)) c) (□⟨N₀⟩ P₀_inner ⟶ (C_i ⟶ C_j)) :=
    prov_comp (prov_kAx C_j C_i) hprev
  have hp₂ := prov_mp
    (prov_box_mp (compCost Form (kAxCost (Form := Form)) c) (verif (Form := Form) N₀)
      (□⟨N₀⟩ P₀_inner) (C_i ⟶ C_j))
    (prov_nec hq)
  have hp₃ := prov_comp hp₂ (prov_box_four N₀ P₀_inner)
  have hp₄ := prov_comp (prov_box_mono (C_i ⟶ C_j) hNi) hp₃
  exact prov_comp hspec hp₄

/-- **Intensional 3-Player Bounded Cyclic `FairBot` Ring (Single Verification Level!)**:
Three bounded FairBots arranged in a cycle (`A₀ → A₁ → A₂ → A₀`) mutually cooperate whenever
`N₂` and `N₁` exceed a **single** verification level `verif N₀ + overhead` (NOT iterated
`verif (verif N₀)`!) and `N₀` covers the implication assembly cost! -/
theorem intensional_bounded_cyclic3_coop {s N₀ N₁ N₂ : ℕ} {C₀ C₁ C₂ : Form}
    (h0₁ : Prov s (C₀ ⟶ □⟨N₀⟩ (C₀ ⟶ C₁)))
    (h0₂ : Prov s (□⟨N₀⟩ (C₀ ⟶ C₁) ⟶ C₀))
    (h1₂ : Prov s (□⟨N₁⟩ (C₁ ⟶ C₂) ⟶ C₁))
    (h2₂ : Prov s (□⟨N₂⟩ (C₂ ⟶ C₀) ⟶ C₂))
    (hN₂ : ringStepReqM Form N₀ s ≤ N₂)
    (hN₁ : ringStepReqM Form N₀ (ringStepCost Form s N₀ N₂ s) ≤ N₁)
    (hN₀ : compCost Form (ringStepCost Form s N₀ N₁ (ringStepCost Form s N₀ N₂ s)) s ≤ N₀) :
    (∃ k₀, Prov k₀ C₀) ∧ (∃ k₁, Prov k₁ C₁) ∧ (∃ k₂, Prov k₂ C₂) := by
  have hP0_to_2 : Prov (ringStepCost Form s N₀ N₂ s) (□⟨N₀⟩ (C₀ ⟶ C₁) ⟶ C₂) :=
    prov_ring_step h0₂ h2₂ hN₂
  have hP0_to_1 :
      Prov (ringStepCost Form s N₀ N₁ (ringStepCost Form s N₀ N₂ s)) (□⟨N₀⟩ (C₀ ⟶ C₁) ⟶ C₁) :=
    prov_ring_step hP0_to_2 h1₂ hN₁
  have h01 : Prov (compCost Form (ringStepCost Form s N₀ N₁ (ringStepCost Form s N₀ N₂ s)) s)
      (C₀ ⟶ C₁) :=
    prov_comp hP0_to_1 h0₁
  have hP0 : Prov (verif (Form := Form) N₀) (□⟨N₀⟩ (C₀ ⟶ C₁)) :=
    prov_nec (prov_mono hN₀ h01)
  exact ⟨⟨_, prov_mp h0₂ hP0⟩, ⟨_, prov_mp hP0_to_1 hP0⟩, ⟨_, prov_mp hP0_to_2 hP0⟩⟩

/-- Cyclic successor on `Fin (m + 2)`. -/
def ringNext {m : ℕ} (i : Fin (m + 2)) : Fin (m + 2) :=
  ⟨(i.val + 1) % (m + 2), Nat.mod_lt _ (by omega)⟩

/-- Backward-propagated cost of proving `□⟨N 0⟩ (C 0 ⟶ C 1) ⟶ C (m + 2 - r)` around an
`(m + 2)`-player bounded FairBot ring (starting at `r = 0` with `P₀ ⟶ C 0` of cost `s`). -/
def ringCostBack (Form : Type*) [IntensionalBoundedSystem Form] {m : ℕ}
    (s : ℕ) (N : Fin (m + 2) → ℕ) : ℕ → ℕ
  | 0 => s
  | r + 1 =>
    if h : r + 1 ≤ m + 1 then
      ringStepCost Form s (N 0) (N ⟨m + 2 - (r + 1), by omega⟩) (ringCostBack Form s N r)
    else s

/-- **General `(m + 2)`-Player Intensional Bounded Cyclic `FairBot` Ring (Single Verification
Level!)**:
For *any* `m : ℕ`, `m + 2` bounded FairBots in a directed cycle (`C i ↔ □⟨N i⟩ (C i ⟶ C (i+1))`)
provably all cooperate with only a **single** verification level `verif (N 0)` (every other
player `i ≠ 0` only needs `N i ≥ verif (N 0) + overhead`, never iterated `verif^[m]`)! -/
theorem intensional_bounded_ring_coop {m s : ℕ}
    {C : Fin (m + 2) → Form} {N : Fin (m + 2) → ℕ}
    (h0₁ : Prov s (C 0 ⟶ □⟨N 0⟩ (C 0 ⟶ C (ringNext 0))))
    (h0₂ : Prov s (□⟨N 0⟩ (C 0 ⟶ C (ringNext 0)) ⟶ C 0))
    (hspec : ∀ i : Fin (m + 2), Prov s (□⟨N i⟩ (C i ⟶ C (ringNext i)) ⟶ C i))
    (hNi : ∀ (r : ℕ) (hr : r ≤ m),
      ringStepReqM Form (N 0) (ringCostBack Form s N r) ≤ N ⟨m + 1 - r, by omega⟩)
    (hN₀ : compCost Form (ringCostBack Form s N (m + 1)) s ≤ N 0) :
    ∀ i : Fin (m + 2), ∃ k, Prov k (C i) := by
  have hback : ∀ (r : ℕ) (hr : r ≤ m + 1),
      Prov (ringCostBack Form s N r)
        (□⟨N 0⟩ (C 0 ⟶ C (ringNext 0)) ⟶
          C ⟨(m + 2 - r) % (m + 2), Nat.mod_lt _ (by omega)⟩) := by
    intro r
    induction r with
    | zero =>
      intro _
      have hidx : (⟨(m + 2 - 0) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = 0 := by
        ext; simp
      rw [hidx]
      exact h0₂
    | succ r ih =>
      intro hr
      have hr' : r ≤ m := by omega
      have hprev := ih (by omega)
      let i : Fin (m + 2) := ⟨m + 1 - r, by omega⟩
      have hnext_eq : ringNext i = ⟨(m + 2 - r) % (m + 2), Nat.mod_lt _ (by omega)⟩ := by
        ext
        change (m + 1 - r + 1) % (m + 2) = (m + 2 - r) % (m + 2)
        congr 1; omega
      have hcur_eq :
          (⟨(m + 2 - (r + 1)) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) = i := by
        ext
        change (m + 2 - (r + 1)) % (m + 2) = m + 1 - r
        have hlt : m + 2 - (r + 1) < m + 2 := by omega
        rw [Nat.mod_eq_of_lt hlt]
        omega
      have hstep := prov_ring_step (hnext_eq ▸ hprev) (hspec i) (hNi r hr')
      rw [hcur_eq]
      have hdef : ringCostBack Form s N (r + 1) =
          ringStepCost Form s (N 0) (N i) (ringCostBack Form s N r) := by
        simp only [ringCostBack, hr, ↓reduceDIte]
        have hi : (⟨m + 2 - (r + 1), by omega⟩ : Fin (m + 2)) = i := by
          ext; change m + 2 - (r + 1) = m + 1 - r; omega
        rw [hi]
      rw [hdef]
      exact hstep
  have hP0_to_1 : Prov (ringCostBack Form s N (m + 1))
      (□⟨N 0⟩ (C 0 ⟶ C (ringNext 0)) ⟶ C (ringNext 0)) := by
    have h := hback (m + 1) le_rfl
    have hidx : (⟨(m + 2 - (m + 1)) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
        ringNext 0 := by
      ext
      change (m + 2 - (m + 1)) % (m + 2) = (0 + 1) % (m + 2)
      congr 1; omega
    rwa [hidx] at h
  have h01 : Prov (compCost Form (ringCostBack Form s N (m + 1)) s) (C 0 ⟶ C (ringNext 0)) :=
    prov_comp hP0_to_1 h0₁
  have hP0 : Prov (verif (Form := Form) (N 0)) (□⟨N 0⟩ (C 0 ⟶ C (ringNext 0))) :=
    prov_nec (prov_mono hN₀ h01)
  intro i
  by_cases hi0 : i.val = 0
  · have : i = 0 := Fin.ext hi0
    rw [this]
    exact ⟨_, prov_mp h0₂ hP0⟩
  · have hr : m + 2 - i.val ≤ m + 1 := by omega
    have h := hback (m + 2 - i.val) hr
    have hidx : (⟨(m + 2 - (m + 2 - i.val)) % (m + 2), Nat.mod_lt _ (by omega)⟩ : Fin (m + 2)) =
        i := by
      ext
      change (m + 2 - (m + 2 - i.val)) % (m + 2) = i.val
      have h1 : m + 2 - (m + 2 - i.val) = i.val := by omega
      rw [h1, Nat.mod_eq_of_lt i.isLt]
    rw [hidx] at h
    exact ⟨_, prov_mp h hP0⟩

end IntensionalBoundedSystem

/-! ### 5. Concrete Unquotiented Proof-Tree Model (`SynForm`, `SynProof`) -/

/-- Unquotiented syntactic formulas for bounded provability logic. Provably equivalent formulas
(such as `top` and `imp (atom 0) (atom 0)`) remain strictly distinct syntactic objects. -/
inductive SynForm : Type
  | atom : ℕ → SynForm
  | top : SynForm
  | bot : SynForm
  | imp : SynForm → SynForm → SynForm
  | box : ℕ → SynForm → SynForm
deriving DecidableEq, Repr

/-- Explicit resource-graded Hilbert derivation judgment on unquotiented `SynForm`:
`SynProof k φ` holds iff `φ` admits a proof tree of cost at most `k`, where each axiom costs `1`,
Modus Ponens costs `k₁ + k₂ + 1`, and necessitation costs `k + 1`. -/
inductive SynProof : ℕ → SynForm → Prop
  | mono {k₁ k₂ : ℕ} {φ : SynForm} : k₁ ≤ k₂ → SynProof k₁ φ → SynProof k₂ φ
  | topIntro : SynProof 1 .top
  | kAx (φ ψ : SynForm) : SynProof 1 (.imp φ (.imp ψ φ))
  | sAx (φ ψ χ : SynForm) :
      SynProof 1 (.imp (.imp φ (.imp ψ χ)) (.imp (.imp φ ψ) (.imp φ χ)))
  | mp {k₁ k₂ : ℕ} {φ ψ : SynForm} :
      SynProof k₁ (.imp φ ψ) → SynProof k₂ φ → SynProof (k₁ + k₂ + 1) ψ
  | nec {k : ℕ} {φ : SynForm} : SynProof k φ → SynProof (k + 1) (.box k φ)
  | boxMono {m n : ℕ} (φ : SynForm) : m ≤ n → SynProof 1 (.imp (.box m φ) (.box n φ))
  | boxMp (m n : ℕ) (φ ψ : SynForm) :
      SynProof 1 (.imp (.box m (.imp φ ψ)) (.imp (.box n φ) (.box (m + n + 1) ψ)))
  | boxFour (k : ℕ) (φ : SynForm) :
      SynProof 1 (.imp (.box k φ) (.box (k + 1) (.box k φ)))

/-- Concrete `IntensionalBoundedSystem` instance on unquotiented `SynForm`. -/
instance : IntensionalBoundedSystem SynForm where
  imp := SynForm.imp
  top := SynForm.top
  bot := SynForm.bot
  box := SynForm.box
  Prov := SynProof
  mpCost := 1
  verif k := k + 1
  kAxCost := 1
  sAxCost := 1
  monoCost _ _ := 1
  boxMpCost _ _ := 1
  boxFourCost _ := 1
  prov_mono := SynProof.mono
  prov_mp := SynProof.mp
  prov_kAx := SynProof.kAx
  prov_sAx := SynProof.sAx
  prov_nec := SynProof.nec
  prov_box_mono := SynProof.boxMono
  prov_box_mp := SynProof.boxMp
  prov_box_four := SynProof.boxFour

namespace SynForm

/-- Standard reflective semantics of `SynForm` under an atomic valuation `v : ℕ → Prop`, where
`.box k φ` evaluates directly to `SynProof k φ`. -/
def eval (v : ℕ → Prop) : SynForm → Prop
  | .atom n => v n
  | .top => True
  | .bot => False
  | .imp φ ψ => eval v φ → eval v ψ
  | .box k φ => SynProof k φ

end SynForm

namespace SynProof

/-- **Soundness of `SynProof`**: Every provable formula is true under every atomic valuation `v`
in the standard reflective semantics. -/
theorem sound {k : ℕ} {φ : SynForm} (h : SynProof k φ) (v : ℕ → Prop) : φ.eval v := by
  induction h with
  | mono _ _ ih => exact ih
  | topIntro => trivial
  | kAx _ _ => exact fun a _ => a
  | sAx _ _ _ => exact fun f g a => f a (g a)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
  | nec hp _ => exact hp
  | boxMono _ hmn => exact fun hp => SynProof.mono hmn hp
  | boxMp _ _ _ _ => exact fun h₁ h₂ => SynProof.mp h₁ h₂
  | boxFour _ _ => exact fun hp => SynProof.nec hp

/-- **Consistency of `SynProof`**: `.bot` is unprovable at every budget `k`. -/
theorem consistent (k : ℕ) : ¬ SynProof k .bot :=
  fun h => sound h (fun _ => True)

/-- Every `SynProof` requires strictly positive cost (`1 ≤ k`). -/
theorem pos {k : ℕ} {φ : SynForm} (h : SynProof k φ) : 1 ≤ k := by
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

/-- An unguarded atomic sentence `.atom n` is unprovable at every budget `k`. -/
theorem not_atom (k n : ℕ) : ¬ SynProof k (.atom n) :=
  fun h => sound h (fun _ => False)

/-- Any proof of `α ⟶ (atom n ⟶ atom n)` has cost at least `3` whenever `α` is provable
(so it cannot be an axiom!). -/
private theorem cost_ge_three_of_imp_atom_self {k kα n : ℕ} {α : SynForm}
    (h₁ : SynProof k (.imp α (.imp (.atom n) (.atom n)))) (hα : SynProof kα α) :
    3 ≤ k := by
  generalize hφ : SynForm.imp α (.imp (.atom n) (.atom n)) = φ at h₁
  induction h₁ generalizing α with
  | mono hle _ ih => exact (ih hα hφ).trans hle
  | topIntro => cases hφ
  | kAx φ₁ ψ₁ =>
    injection hφ with hα_eq h2
    injection h2 with _ hφ₁_eq
    subst hα_eq
    subst hφ₁_eq
    exact False.elim (not_atom kα n hα)
  | sAx _ _ _ =>
    injection hφ with _ h2
    injection h2 with h3 _
    cases h3
  | mp d₁ d₂ _ _ =>
    have hp₁ := pos d₁
    have hp₂ := pos d₂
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

/-- **Exact Proof-Cost Lower Bound**: In the unquotiented Hilbert system `SynProof`, the
tautology `atom n ⟶ atom n` admits **no** proof of cost `< 5`! -/
theorem not_atom_imp_self_of_lt_five {k : ℕ} (n : ℕ) (hk : k < 5) :
    ¬ SynProof k (.imp (.atom n) (.atom n)) := by
  intro h
  have hge : 5 ≤ k := by
    clear hk
    generalize hφ : SynForm.imp (.atom n) (.atom n) = φ at h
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
      have h1 := cost_ge_three_of_imp_atom_self d₁ d₂
      have h2 := pos d₂
      omega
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
  omega

/-- **Exact Proof-Cost Upper Bound**: `atom n ⟶ atom n` is provable via `S K K` at cost `5`. -/
theorem atom_imp_self_five (n : ℕ) : SynProof 5 (.imp (.atom n) (.atom n)) :=
  IntensionalBoundedSystem.prov_id (SynForm.atom n)

/-- **Genuine Intensional Non-Collapse (Separating Unquotiented `SynProof` from Quotiented
`BoundedProvabilityAlgebra`)**:
Although `.top` and `.imp (.atom 0) (.atom 0)` are semantically equivalent under every valuation
`v`, at compute budget `N = 4`:
1. `□⟨4⟩ ⊤` is provable (and true), while
2. `□⟨4⟩ (atom 0 ⟶ atom 0)` is **unprovable at EVERY budget `m`** (and false)! -/
theorem intensional_non_collapse :
    (∀ v : ℕ → Prop, (SynForm.top).eval v ↔ (SynForm.imp (.atom 0) (.atom 0)).eval v) ∧
    SynProof 5 (.box 4 .top) ∧
    (∀ m : ℕ, ¬ SynProof m (.box 4 (.imp (.atom 0) (.atom 0)))) := by
  refine ⟨fun _ => by simp [SynForm.eval], ?_, ?_⟩
  · exact SynProof.nec (SynProof.mono (by omega) SynProof.topIntro)
  · intro m hm
    exact not_atom_imp_self_of_lt_five 0 (by omega) (sound hm (fun _ => True))

/-- **Sharp Compute-Budget Phase Transition at `N = 5`**:
A resource-bounded self-verifying agent checking `□⟨N⟩ (atom 0 ⟶ atom 0)` **fails (defects)**
for every budget `N < 5` and **succeeds (cooperates)** for every budget `N ≥ 5`! -/
theorem selfFairBot_phase_transition (N : ℕ) (v : ℕ → Prop) :
    (SynForm.box N (.imp (.atom 0) (.atom 0))).eval v ↔ 5 ≤ N := by
  change SynProof N (.imp (.atom 0) (.atom 0)) ↔ 5 ≤ N
  constructor
  · intro h
    by_contra hlt
    exact not_atom_imp_self_of_lt_five 0 (by omega) h
  · intro hge
    exact SynProof.mono hge (atom_imp_self_five 0)

/-- **Concrete Numeric Bounded `FairBot` Cooperation in `SynProof`**:
Instantiating `intensional_boundedFairBot_coop` on `SynProof` gives an explicit numeric
threshold: for two intensional bounded `FairBot`s with spec costs `(sA, sB)` and budgets `(N, M)`,
whenever `M ≥ sA + N + 8` and `N ≥ 2 * sA + sB + 33`, both bounded FairBots provably cooperate! -/
theorem synProof_boundedFairBot_coop {sA sB N M : ℕ} {C_A C_B : SynForm}
    (hA₁ : SynProof sA (.imp C_A (.box N (.imp C_A C_B))))
    (hA₂ : SynProof sA (.imp (.box N (.imp C_A C_B)) C_A))
    (hB₂ : SynProof sB (.imp (.box M (.imp C_B C_A)) C_B))
    (hM : sA + N + 8 ≤ M)
    (hN : 2 * sA + sB + 33 ≤ N) :
    SynProof (sA + N + 2) C_A ∧
    SynProof (IntensionalBoundedSystem.fbImpCost SynForm sA sB N M + (sA + N + 2) + 1) C_B := by
  have hM' : IntensionalBoundedSystem.fbRequiredM SynForm sA N ≤ M := by
    simp only [IntensionalBoundedSystem.fbRequiredM, IntensionalBoundedSystem.fbWeakenCost,
      IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
    change (1 + (1 + 1 + 1) + 1 + sA + 1) + (N + 1) + 1 ≤ M
    omega
  have hN' : IntensionalBoundedSystem.fbImpCost SynForm sA sB N M ≤ N := by
    simp only [IntensionalBoundedSystem.fbImpCost, IntensionalBoundedSystem.fbWeakenCost,
      IntensionalBoundedSystem.compCost, IntensionalBoundedSystem.sAppCost]
    change 1 + (1 + sB + 1) + 1 +
      (1 + (1 + 1 + 1) + 1 +
        (1 + (1 + (1 + ((1 + (1 + 1 + 1) + 1 + sA + 1) + 1) + 1) + 1) + 1 +
          (1 + (1 + 1 + 1) + 1 + sA + 1) + 1) + 1) + 1 ≤ N
    omega
  rcases IntensionalBoundedSystem.intensional_boundedFairBot_coop hA₁ hA₂ hB₂ hM' hN'
    with ⟨hA, hB⟩
  exact ⟨SynProof.mono (by change sA + (N + 1) + 1 ≤ _; omega) hA,
    SynProof.mono (by change _ + (sA + (N + 1) + 1) + 1 ≤ _; omega) hB⟩

end SynProof

end Rati.Modal.Intensional
