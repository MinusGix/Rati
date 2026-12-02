/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Modal.DecidableBoundedBridge

/-!
# Payor's Lemma, Bounded Payor Cooperation, & Probabilistic Payor Analysis

This module formalizes **Payor's Lemma** (James Payor; Andrew Critch, *Modal Fixpoint Cooperation
without Löb's Theorem*, 2023) and **Probabilistic Payor's Lemma** (Abram Demski, *Probabilistic
Payor Lemma?*, 2023), connecting both directly to `ProvabilityAlgebra`, unquotiented `DiagProof` /
`DiagDecProof`, and Logical Induction (`Rati/LogicalInduction/`).

## Main definitions & results

1. **Part 1 — Abstract Monotone-Heyting Payor's Lemma & Heterogeneous Group Cooperation**:
   * `MonotoneModalOp α`: Only requires `op ⊤ = ⊤` (Necessitation) and `Monotone op` (Weak
     Distributivity)—**no** Axiom K (`box_inf`), **no** Axiom 4 (`box_box`), **no** Löb, **no**
     Diagonal Lemma!
   * `payor_lemma`: `B.op (B.op x ⇨ x) ≤ x → x = ⊤` in 5 lines.
   * `payor_group_coop`: Critch's heterogeneous group cooperation for any finite family `ι` of
     possibly different monotone modal operators `B : ι → MonotoneModalOp α`.
   * `payorBot_vs_defectBot_gl`: In any `ProvabilityAlgebra α` with `StandardModel M`, proof-based
     `PayorBot` (`A = □(□(A ⊓ B) ⇨ (A ⊓ B))`) strictly **defects** against `DefectBot` (`B = ⊥`)—
     relying crucially on Gödel's Second Incompleteness Theorem (`□(□⊥)ᶜ = □⊥`)!
2. **Part 2 — Intensional Bounded Payor & Sharp `DefectBot` Phase Transition**:
   * `diagProof_bounded_payor`: Bounded Payor in `DiagProof` requires **zero** `boxFour` and
     **zero** `lobDiag`, succeeding for *any* inner budget `N` once `M ≥ max (N + 2) (r + 17)`
     at conclusion cost `2 * r + 21` (`23` vs. `83+` for Bounded Löb—roughly **3.6× cheaper**!).
   * `boundedPayorVsDefect_safe_in_diagProof`: In `Σ₁`-only `DiagProof`, `PayorBot` is safe
     against `DefectBot` at every `(N, M)` (via `diagProof_sound_allBoxTrue`).
   * `boundedPayor_defectBot_capability_inversion`: In `Δ₁`-decidable `DiagDecProof` at `N = 0`,
     there is a **1-step sharp phase transition**: `M = 7` strictly **defects** against `DefectBot`
     (safe), whereas `M = 8` (`refuteCost 0`) provably **cooperates** with `DefectBot` (exploited)!
3. **Part 3 — Probabilistic Payor Lemma (Deductive & LIA) & The `DefectBot` Catch**:
   * `ProbBeliefSystem` & `probabilistic_payor_lemma`: Formalizes Demski's Axioms 1–2 (`B_c(s) :=
     p(s) > c`), proving `Prov (B_c(B_c(x) ⟶ x) ⟶ x) → Prov x` without Distributivity K.
   * `prob_modus_ponens_threshold_drop`: Algebraic verification of Demski's threshold degradation
     (`p(a → b) > c ∧ p(a) > c → p(b) > 2 * c - 1`).
   * `probabilistic_payor_exploited_by_defectBot`: Adding Demski's Axiom 0 (`⊢ ¬a ⇒ ⊢ p(a) = 0`,
     so `⊢ ¬ B_c(⊥)`) forces **every** Probabilistic Payor agent to **provably cooperate with
     `DefectBot`**!
   * `lia_probabilistic_payor_unique_one`: In pure calibrated LIA, unlike `probabilistic_anti_lob`,
     the Payor sentence `x ↔ B_c(B_c(x) → x)` uniquely pins `P(x) = 1` (ruling out every `r < 1`).
   * `lia_probabilistic_payor_exploited_by_defectBot`: Yet in **every** Logical Inductor over any
     `WorldStream`, `P_n(E) → 0 ≤ c` makes `B_c(E) → E` vacuously `1`, forcing Probabilistic
     `PayorBot` to cooperate with `DefectBot` (`P_n(A) → 1`)!
-/

namespace Rati.Modal.Payor

open Rati.LogicalInduction
open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Intensional
open Rati.Modal.LogicalInductionBridge
open Rati.Modal.DecidableBoundedBridge
open scoped Provability

/-! ### Part 1: Abstract Monotone-Heyting Payor's Lemma & Group Cooperation -/

/-- A minimal modal operator over a `HeytingAlgebra` satisfying ONLY Necessitation (`op ⊤ = ⊤`)
and Monotonicity / Weak Distributivity (`a ≤ b → op a ≤ op b`).
Notice: NO Distributivity K (`op_inf`), NO Axiom 4 (`op_op`), NO Löb's Axiom! -/
structure MonotoneModalOp (α : Type*) [HeytingAlgebra α] where
  /-- The modal operator `B`. -/
  op : α → α
  /-- Necessitation: `B ⊤ = ⊤`. -/
  op_top : op ⊤ = ⊤
  /-- Monotonicity (Weak Distributivity): `a ≤ b → B a ≤ B b`. -/
  mono : Monotone op

namespace MonotoneModalOp

variable {α : Type*} [HeytingAlgebra α]

/-- Any `ProvabilityAlgebra` box `□` is a `MonotoneModalOp`. -/
def ofProvabilityAlgebra (α : Type*) [ProvabilityAlgebra α] : MonotoneModalOp α where
  op := ProvabilityAlgebra.box
  op_top := box_top
  mono := box_mono

/-- **Payor's Lemma (Minimal Monotone-Heyting Form)**:
For *any* monotone operator `B` with `B ⊤ = ⊤` on *any* `HeytingAlgebra α`,
`B (B x ⇨ x) ≤ x` implies `x = ⊤`—with zero Löb, zero Axiom 4, zero Axiom K, and zero
diagonal lemma! -/
theorem payor_lemma (B : MonotoneModalOp α) {x : α} (h : B.op (B.op x ⇨ x) ≤ x) : x = ⊤ := by
  have h1 : x ≤ B.op x ⇨ x := le_himp_iff.mpr inf_le_left
  have h2 : B.op x ≤ B.op (B.op x ⇨ x) := B.mono h1
  have h3 : B.op x ≤ x := h2.trans h
  have h4 : B.op x ⇨ x = ⊤ := himp_eq_top_iff.mpr h3
  have h5 : (⊤ : α) ≤ x := by
    calc (⊤ : α) = B.op ⊤ := B.op_top.symm
      _ = B.op (B.op x ⇨ x) := by rw [h4]
      _ ≤ x := h
  exact eq_top_iff.mpr h5

/-- Pointwise meet of any finite family of (possibly distinct!) `MonotoneModalOp`s:
`B_E x := ⋀_{i ∈ ι} B_i x` ("everyone proves/believes `x`"). -/
def finInf {ι : Type*} [Fintype ι] (B : ι → MonotoneModalOp α) : MonotoneModalOp α where
  op x := Finset.univ.inf (fun i => (B i).op x)
  op_top := by
    rw [eq_top_iff, Finset.le_inf_iff]
    intro i _
    rw [(B i).op_top]
  mono a b hab := by
    rw [Finset.le_inf_iff]
    intro i hi
    exact (Finset.inf_le hi).trans ((B i).mono hab)

/-- **Critch's Heterogeneous Group Cooperation Theorem (Without Löb's Theorem!)**:
For any finite group `ι` of agents `A : ι → α` with *possibly different* monotone operators
`B : ι → MonotoneModalOp α`, let `E := ⋀ i, A i` ("everyone cooperates") and `B_E := finInf B`.
If each agent `i` satisfies `(B i).op (B_E.op E ⇨ E) ≤ A i`, then **everyone cooperates**
(`E = ⊤` and `∀ i, A i = ⊤`)! -/
theorem payor_group_coop {ι : Type*} [Fintype ι]
    (B : ι → MonotoneModalOp α) (A : ι → α)
    (hspec : ∀ i : ι, (B i).op ((finInf B).op (Finset.univ.inf A) ⇨ Finset.univ.inf A) ≤ A i) :
    Finset.univ.inf A = ⊤ ∧ ∀ i : ι, A i = ⊤ := by
  let E : α := Finset.univ.inf A
  have hE_le : (finInf B).op ((finInf B).op E ⇨ E) ≤ E := by
    rw [Finset.le_inf_iff]
    intro i hi
    exact (Finset.inf_le hi).trans (hspec i)
  have hE : E = ⊤ := (finInf B).payor_lemma hE_le
  refine ⟨hE, fun i => eq_top_iff.mpr ?_⟩
  rw [← hE]
  exact Finset.inf_le (Finset.mem_univ i)

end MonotoneModalOp

/-- **Why Proof-Based `PayorBot` Is Unexploitable by `DefectBot` in `GL` (Gödel II!)**:
In any `ProvabilityAlgebra α` with `StandardModel M`, if a `PayorBot` `A = □(□(A ⊓ B) ⇨ (A ⊓ B))`
faces `DefectBot` (`B = ⊥`), then `A = □⊥`—so `¬ M.eval A` (`PayorBot` strictly defects!).
Crucially, this non-exploitability proof relies on **Gödel's Second Incompleteness Theorem**
(`□(□⊥)ᶜ = □⊥`), absent from bare monotone modal logic and broken in Probabilistic Payor! -/
theorem payorBot_vs_defectBot_gl {α : Type*} [ProvabilityAlgebra α] (M : StandardModel α)
    {A B : α} (hA : A = □(□(A ⊓ B) ⇨ (A ⊓ B))) (hB : B = ⊥) :
    A = □⊥ ∧ ¬ M.eval A := by
  have hAB : A ⊓ B = ⊥ := by rw [hB, inf_bot_eq]
  have hA_eq : A = □⊥ := by
    rw [hAB, himp_bot, godel_second_incompleteness] at hA
    exact hA
  refine ⟨hA_eq, ?_⟩
  rw [hA_eq, M.eval_box]
  intro htop
  exact M.eval_bot (M.sound htop)

/-! ### Part 2: Intensional Bounded Payor & Sharp `DefectBot` Phase Transition -/

/-- **Intensional Bounded Payor's Lemma in `DiagProof` (Zero `boxFour`, Zero `lobDiag`!)**:
Given `DiagProof r (□⟨M⟩ (□⟨N⟩ x ⟶ x) ⟶ x)`, for **any** inner budget `N` (even `N = 0` or `4`!)
whenever `N + 2 ≤ M` and `r + 17 ≤ M`, we derive `DiagProof (2 * r + 21) x`!
Compare with `diagProof_bounded_lob` (`N ≥ r + 27`, `M ≥ 2 * N + 4`, cost `r + 2 * N + 26`):
for `r = 1, N = 4`, Bounded Payor succeeds at `M = 18` with proof cost `23` (~3.6× cheaper)! -/
theorem diagProof_bounded_payor {r N M : ℕ} {x : DiagForm}
    (h : DiagProof r (.imp (.box M (.imp (.box N x) x)) x))
    (hNM : N + 2 ≤ M)
    (hrM : r + 17 ≤ M) :
    DiagProof (2 * r + 21) x := by
  have hcomp : ∀ {k₁ k₂ : ℕ} {φ ψ χ : DiagForm},
      DiagProof k₁ (.imp ψ χ) → DiagProof k₂ (.imp φ ψ) →
      DiagProof (k₁ + k₂ + 6) (.imp φ χ) := by
    intro k₁ k₂ φ ψ χ d1 d2
    have hk : DiagProof (1 + k₁ + 1) (.imp φ (.imp ψ χ)) :=
      DiagProof.mp (DiagProof.kAx (.imp ψ χ) φ) d1
    have hs : DiagProof (1 + (1 + k₁ + 1) + 1) (.imp (.imp φ ψ) (.imp φ χ)) :=
      DiagProof.mp (DiagProof.sAx φ ψ χ) hk
    exact DiagProof.mono (by omega) (DiagProof.mp hs d2)
  -- Step 1: `⊢_1 x ⟶ (□⟨N⟩ x ⟶ x)`
  have hk : DiagProof 1 (.imp x (.imp (.box N x) x)) := DiagProof.kAx x (.box N x)
  -- Step 2: `⊢_2 □⟨1⟩ (x ⟶ (□⟨N⟩ x ⟶ x))`
  have hnec1 : DiagProof 2 (.box 1 (.imp x (.imp (.box N x) x))) := DiagProof.nec hk
  -- Step 3: `⊢_4 □⟨N⟩ x ⟶ □⟨1 + N + 1⟩ (□⟨N⟩ x ⟶ x)`
  have hmp1 : DiagProof 4 (.imp (.box N x) (.box (1 + N + 1) (.imp (.box N x) x))) :=
    DiagProof.mp (DiagProof.boxMp 1 N x (.imp (.box N x) x)) hnec1
  -- Step 4: weaken `1 + N + 1 ≤ M` and compose with `h` to obtain `⊢_{r + 17} □⟨N⟩ x ⟶ x`
  have hmono1 : DiagProof 1
      (.imp (.box (1 + N + 1) (.imp (.box N x) x)) (.box M (.imp (.box N x) x))) :=
    DiagProof.boxMono (.imp (.box N x) x) (by omega)
  have hstep1 : DiagProof (r + 1 + 6) (.imp (.box (1 + N + 1) (.imp (.box N x) x)) x) :=
    hcomp h hmono1
  have hrefl : DiagProof (r + 17) (.imp (.box N x) x) :=
    DiagProof.mono (by omega) (hcomp hstep1 hmp1)
  -- Step 5: necessitate `hrefl`, weaken `r + 17 ≤ M`, and apply `h`!
  have hnec2 : DiagProof (r + 18) (.box (r + 17) (.imp (.box N x) x)) := DiagProof.nec hrefl
  have hmono2 : DiagProof 1
      (.imp (.box (r + 17) (.imp (.box N x) x)) (.box M (.imp (.box N x) x))) :=
    DiagProof.boxMono (.imp (.box N x) x) hrM
  have hboxM : DiagProof (r + 20) (.box M (.imp (.box N x) x)) :=
    DiagProof.mono (by omega) (DiagProof.mp hmono2 hnec2)
  exact DiagProof.mono (by omega) (DiagProof.mp h hboxM)

/-- Constructive 1-agent self-validating Bounded `PayorBot` (`x ↔ □⟨M⟩ (□⟨N⟩ x ⟶ x)`). -/
def boundedPayorBot (N M : ℕ) : DiagForm :=
  DiagForm.fix (n := 1) (fun _ => .box M (.imp (.box N (.var 0)) (.var 0))) 0

/-- **Bounded `PayorBot` Self-Validation**:
For ANY inner budget `N` (even `N = 0` or `4`) and outer budget `M ≥ max (N + 2) 18`,
`boundedPayorBot N M` provably cooperates within **23 steps** (vs. `≥ 36`/`83+` for Bounded Löb)! -/
theorem diagProof_boundedPayorBot_coop {N M : ℕ} (hNM : N + 2 ≤ M) (hM18 : 18 ≤ M) :
    DiagProof 23 (boundedPayorBot N M) := by
  have hfold : DiagProof 1 (.imp (.box M (.imp (.box N (boundedPayorBot N M))
      (boundedPayorBot N M))) (boundedPayorBot N M)) :=
    DiagProof.fixIntro (n := 1) (fun _ => .box M (.imp (.box N (.var 0)) (.var 0))) 0
  exact diagProof_bounded_payor hfold hNM (by omega)

/-- Bounded `PayorBot` facing `DefectBot` (`E = ⊥`): cooperates iff `□⟨M⟩ (□⟨N⟩ ⊥ ⟶ ⊥)`. -/
def boundedPayorVsDefect (N M : ℕ) : DiagForm :=
  .box M (.imp (.box N .bot) .bot)

/-- In `Σ₁`-only `DiagProof`, `boundedPayorVsDefect N M` is **never** provable (and strictly false
in the standard reflective model) for ANY `(N, M)`—because `allBoxTrueEval` validates all of
`DiagProof` while falsifying `□⟨N⟩ ⊥ ⟶ ⊥`! -/
theorem boundedPayorVsDefect_safe_in_diagProof (N M : ℕ) (v : ℕ → Prop) :
    ¬ (boundedPayorVsDefect N M).eval v := by
  intro hproof
  have hfalse : allBoxTrueEval (.imp (.box N .bot) .bot) :=
    diagProof_sound_allBoxTrue hproof
  exact hfalse trivial

/-- **Sharp 1-Step Capability Inversion for `Δ₁`-Decidable Bounded `PayorBot` vs. `DefectBot`**:
Inside `Δ₁`-decidable `DiagDecProof`, fix inner budget `N = 0` (`refuteCost 0 = 8`):
1. At **`M = 7`**: `boundedPayorVsDefect 0 7` strictly **defects** against `DefectBot`
   (`¬ evalDec v (boundedPayorVsDefect 0 7)` — SAFE!).
2. At **`M = 8`**: exhaustive bounded refutation proves `□⟨0⟩ ⊥ ⟶ ⊥` at cost `8`, so
   `boundedPayorVsDefect 0 8` **provably cooperates with `DefectBot`** (`evalDec` = `True` —
   EXPLOITED!)! -/
theorem boundedPayor_defectBot_capability_inversion (v : ℕ → Prop) :
    ¬ evalDec v (boundedPayorVsDefect 0 7) ∧
    evalDec v (boundedPayorVsDefect 0 8) ∧
    DiagDecProof 9 (boundedPayorVsDefect 0 8) := by
  have hsafe : ¬ evalDec v (boundedPayorVsDefect 0 7) := by
    intro hdec
    have hdiag : DiagProof 7 (.imp (.box 0 .bot) .bot) :=
      (DiagDecProof.iff_diagProof_of_lt_eight (by omega)).mp hdec
    exact boundedPayorVsDefect_safe_in_diagProof 0 7 v hdiag
  have hexploit_inner : DiagDecProof 8 (.imp (.box 0 .bot) .bot) :=
    DiagDecProof.refute (DiagDecProof.consistent 0)
  have hexploit_proof : DiagDecProof 9 (boundedPayorVsDefect 0 8) :=
    DiagDecProof.nec hexploit_inner
  exact ⟨hsafe, hexploit_inner, hexploit_proof⟩

/-! ### Part 3: Abram Demski's Probabilistic Payor Lemma & The `DefectBot` Catch -/

/-- **Algebraic Threshold-Degradation Lemma (Demski's Footnote)**:
In any `[0, 1]`-probability satisfying subadditivity `p(a → b) ≤ p(b) + (1 - p(a))`, having both
`p(a → b) > c` and `p(a) > c` only guarantees `p(b) > 2 * c - 1`—which degrades the threshold
`c` and obstructs full Distributivity K! -/
theorem prob_modus_ponens_threshold_drop {R : Type*} [CommRing R] [LinearOrder R]
    [IsStrictOrderedRing R] {p_ab p_a p_b c : R}
    (hsub : p_ab ≤ p_b + (1 - p_a)) (hab : c < p_ab) (ha : c < p_a) :
    2 * c - 1 < p_b := by
  linarith

/-- Minimal deductive system formalizing Abram Demski's *Probabilistic Payor Lemma?* setup:
propositional deduction (`Prov`, closed under MP, K, S) plus a threshold belief operator
`probGt φ c` (`"p(⌜φ⌝) > c"`) satisfying ONLY:
- **Axiom 1 (Probabilistic Necessitation)**: `Prov φ → Prov (probGt φ c)` (for `c < 1`),
- **Axiom 2 (Probabilistic Monotonicity / Weak Distributivity)**:
  `Prov (φ ⟶ ψ) → Prov (probGt φ c ⟶ probGt ψ c)`. -/
structure ProbBeliefSystem (Form : Type*) (R : Type*) [Zero R] [One R] [LT R] where
  imp : Form → Form → Form
  bot : Form
  probGt : Form → R → Form
  Prov : Form → Prop
  prov_mp : ∀ {φ ψ}, Prov (imp φ ψ) → Prov φ → Prov ψ
  prov_kAx : ∀ φ ψ, Prov (imp φ (imp ψ φ))
  prov_sAx : ∀ φ ψ χ, Prov (imp (imp φ (imp ψ χ)) (imp (imp φ ψ) (imp φ χ)))
  /-- Demski Axiom 1 (from `⊢ a ⇒ ⊢ p(⌜a⌝) = 1` and `c < 1`). -/
  prov_prob_nec : ∀ {φ} {c : R}, c < 1 → Prov φ → Prov (probGt φ c)
  /-- Demski Axiom 2 (from `⊢ a → b ⇒ ⊢ p(⌜a⌝) ≤ p(⌜b⌝)`). -/
  prov_prob_mono : ∀ {φ ψ} (c : R), Prov (imp φ ψ) → Prov (imp (probGt φ c) (probGt ψ c))

namespace ProbBeliefSystem

variable {Form R : Type*} [Zero R] [One R] [LT R] (S : ProbBeliefSystem Form R)

theorem prov_comp {φ ψ χ : Form}
    (h1 : S.Prov (S.imp ψ χ))
    (h2 : S.Prov (S.imp φ ψ)) :
    S.Prov (S.imp φ χ) :=
  S.prov_mp (S.prov_mp (S.prov_sAx φ ψ χ) (S.prov_mp (S.prov_kAx (S.imp ψ χ) φ) h1)) h2

/-- **Abram Demski's Probabilistic Payor Lemma**:
Using ONLY Axioms 1 & 2 (zero Distributivity K, zero Axiom 4, zero Diagonal Lemma!), for any
threshold `c < 1`:
`S.Prov (B_c (B_c x ⟶ x) ⟶ x) → S.Prov x`! -/
theorem probabilistic_payor_lemma {c : R} (hc1 : c < 1) {x : Form}
    (h : S.Prov (S.imp (S.probGt (S.imp (S.probGt x c) x) c) x)) :
    S.Prov x := by
  have h1 : S.Prov (S.imp x (S.imp (S.probGt x c) x)) :=
    S.prov_kAx x (S.probGt x c)
  have h2 : S.Prov (S.imp (S.probGt x c) (S.probGt (S.imp (S.probGt x c) x) c)) :=
    S.prov_prob_mono c h1
  have h3 : S.Prov (S.imp (S.probGt x c) x) :=
    S.prov_comp h h2
  have h4 : S.Prov (S.probGt (S.imp (S.probGt x c) x) c) :=
    S.prov_prob_nec hc1 h3
  exact S.prov_mp h h4

/-- **The `DefectBot` Catch in Deductive Probabilistic Payor**:
As soon as we add Demski's **Axiom 0** (`S.Prov (φ ⟶ ⊥) → S.Prov (probGt φ c ⟶ ⊥)`, from
`⊢ ¬a ⇒ ⊢ p(⌜a⌝) = 0` for `0 < c`) and intuitionistic `⊥`-elimination (`S.Prov (⊥ ⟶ E)`),
**every** Probabilistic Payor agent `A` facing `DefectBot` (`S.Prov (E ⟶ ⊥)`) **provably cooperates
with `DefectBot`** (`S.Prov A`)—100% exploited! -/
theorem probabilistic_payor_exploited_by_defectBot {c : R} (hc1 : c < 1) {A E : Form}
    (hAx0 : S.Prov (S.imp E S.bot) → S.Prov (S.imp (S.probGt E c) S.bot))
    (hBotElim : S.Prov (S.imp S.bot E))
    (hPayor : S.Prov (S.imp (S.probGt (S.imp (S.probGt E c) E) c) A))
    (hDefect : S.Prov (S.imp E S.bot)) :
    S.Prov A := by
  have hnotB : S.Prov (S.imp (S.probGt E c) S.bot) := hAx0 hDefect
  have himp : S.Prov (S.imp (S.probGt E c) E) := S.prov_comp hBotElim hnotB
  have hBimp : S.Prov (S.probGt (S.imp (S.probGt E c) E) c) :=
    S.prov_prob_nec hc1 himp
  exact S.prov_mp hPayor hBimp

end ProbBeliefSystem

/-! #### Pure Logical Induction Analysis of Probabilistic Payor -/

section LIAProbabilisticPayor

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Claims for the pure-LIA Probabilistic Payor sentence (`x`, `Bx := P(x) > c`,
`impBx := Bx → x`). -/
inductive PayorLIAClaim : Type
  | x
  | impBx
deriving DecidableEq, Repr

/-- **Probabilistic Payor Escapes `probabilistic_anti_lob` (Unique Calibrated Fixed Point `1`)**:
In sharp contrast to `probabilistic_anti_lob` (where `P_n(phi) = 0` was unexploitable!), for any
threshold `c ∈ (0, 1)`, the Probabilistic Payor sentence `x ↔ (P(P(x) > c → x) > c)` has
**`P 0 x = 1` as its UNIQUE self-consistent calibrated value**—no `r < 1` is possible—and
`P ≡ 1` is a Logical Inductor against **`Set.univ`**! -/
theorem lia_probabilistic_payor_unique_one {c : R} (hc1 : c < 1) :
    (∀ P : Market PayorLIAClaim R,
      P 0 .impBx = (if c < P 0 .x then P 0 .x else 1) →
      P 0 .x = (if c < P 0 .impBx then 1 else 0) →
      P 0 .x = 1) ∧
    (let evalPayor (P : Market PayorLIAClaim R) : Unit → PayorLIAClaim → R :=
      fun _ cl => match cl with
        | .impBx => if c < P 0 .x then (if c < P 0 .impBx then 1 else 0) else 1
        | .x => if c < P 0 .impBx then 1 else 0
     ∃ P₁ : Market PayorLIAClaim R,
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Unit))
        (evalPayor P₁) Set.univ P₁ ∧
      ∀ n, P₁ n .x = 1) := by
  constructor
  · intro P himp hx
    by_cases hgt : c < P 0 .x
    · rw [ite_eq_left hgt] at himp
      rw [himp, ite_eq_left hgt] at hx
      exact hx
    · rw [ite_eq_right hgt] at himp
      rw [himp, ite_eq_left hc1] at hx
      exact hx
  · intro evalPayor
    let P₁ : Market PayorLIAClaim R := fun _ _ => 1
    refine ⟨P₁, ?_, fun _ => rfl⟩
    intro T _ ⟨_, hhi⟩
    obtain ⟨N, w, _, hgt⟩ := hhi 0
    have hzero : worldProfit P₁ (evalPayor P₁) T w N = 0 := by
      unfold worldProfit
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit Finsupp.sum
      refine Finset.sum_eq_zero fun cl _ => ?_
      cases cl <;> simp [P₁, evalPayor, hc1]
    linarith

/-- **Pure-LIA `DefectBot` Exploitation of Probabilistic `PayorBot`**:
Suppose a Probabilistic `PayorBot` `A` faces `DefectBot` (`eval w E = 0` on every plausible world)
over any `WorldStream W` with nonempty limit, where `impE` encodes `(P n E > c) → E` (so whenever
`P n E ≤ c`, `eval w impE = 1` vacuously!) and `A` cooperates whenever `P n impE > c`.
Then for **every** Logical Inductor `P` (with `0 < c < 1`), **eventually `P n E < c` AND
`P n impE > c`**—forcing Probabilistic `PayorBot` to **cooperate with `DefectBot` forever**! -/
theorem lia_probabilistic_payor_exploited_by_defectBot [Archimedean R]
    {Φ World : Type*} {W : WorldStream World} (hW : W.limit.Nonempty)
    {eval : World → Φ → R} {𝒯 : Set (Trader Φ R)} {P : Market Φ R}
    (hLI : IsLogicalInductorStream W eval 𝒯 P)
    {c : R} (hc0 : 0 < c) (hc1 : c < 1)
    (E impE : Φ)
    (hdefect : ∀ n, ∀ w ∈ W.atDay n, eval w E = 0)
    (himpE : ∀ n, ¬ c < P n E → ∀ w ∈ W.atDay n, eval w impE = 1)
    (hmemE : shiftTrader 0
      (scaledTrader
        (fun n => ctsIndGt (c / 2) ((Finsupp.single E (1 : R)).sum (fun χ q => q * P n χ))
          (0 + c / 2))
        (-(Finsupp.single E (1 : R)))) ∈ 𝒯)
    (hmemImp : ∀ N₁ : ℕ, shiftTrader N₁
      (scaledTrader
        (fun n => ctsIndLt ((1 - c) / 2)
          ((Finsupp.single impE (1 : R)).sum (fun χ q => q * P n χ))
          (1 - (1 - c) / 2))
        (Finsupp.single impE (1 : R))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, P n E < c ∧ c < P n impE := by
  have hworldE : ∀ n ≥ 0, ∀ w ∈ W.atDay n,
      (Finsupp.single E (1 : R)).sum (fun χ q => q * eval w χ) ≤ 0 := by
    intro n _ w hw
    simp [Finsupp.sum_single_index, hdefect n w hw]
  obtain ⟨N₁, hN₁⟩ := eventually_linear_le_cts hW hLI (Finsupp.single E 1) 0 0 hworldE hc0 hmemE
  have hE_lt : ∀ n ≥ N₁, P n E < c := fun n hn => by
    have := hN₁ n hn
    simpa [Finsupp.sum_single_index] using this
  have hworldImp : ∀ n ≥ N₁, ∀ w ∈ W.atDay n,
      (1 : R) ≤ (Finsupp.single impE (1 : R)).sum (fun χ q => q * eval w χ) := by
    intro n hn w hw
    have hnot : ¬ c < P n E := not_lt.mpr (hE_lt n hn).le
    simp [Finsupp.sum_single_index, himpE n hnot w hw]
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨N₂, hN₂⟩ := eventually_linear_ge_cts hW hLI
    (Finsupp.single impE 1) 1 N₁ hworldImp h1c (hmemImp N₁)
  refine ⟨max N₁ N₂, fun n hn => ⟨hE_lt n (le_trans (le_max_left _ _) hn), ?_⟩⟩
  have := hN₂ n (le_trans (le_max_right _ _) hn)
  simp only [Finsupp.sum_single_index, one_mul, zero_mul] at this
  linarith

end LIAProbabilisticPayor

end Rati.Modal.Payor
