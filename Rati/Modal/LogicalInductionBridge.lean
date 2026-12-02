/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.LogicalInduction.Decision
import Rati.Modal.BoolosNormalForm
import Rati.Modal.BoundedDecision

/-!
# Modal ↔ Logical Induction Bridge (`ProvabilityAlgebra` & `DiagProof` inside `WorldStream`)

This module connects the two core pillars of `Rati`—**Modal / Bounded-Löb Agency** (`Rati/Modal/`)
and **Generalized `ℝ`-Free Logical Induction** (`Rati/LogicalInduction/`)—by instantiating
`WorldStream` directly on both algebraic provability models (`NatKripke`) and unquotiented
self-referential deductive proof systems (`DiagForm` / `DiagProof`).

## Main definitions & results

1. **§1 Concrete Modal `WorldStream` Instantiations**:
   * `natKripkeCompactStream`: `World := Option ℕ` (`none` = `NatKripke.standardModel`,
     `some n` = rank-`n` world) with `atDay d := {none} ∪ {some n | d ≤ n}`—modeling `PC(D_n)`
     along the Gödel consistency hierarchy (`□^[d] ⊥` refuted on day `d + 1`, `limit = {none}`).
   * `DiagPropWorld` & `diagDeductiveStream`: literal `PC(D_n)` of our concrete, unquotiented,
     self-referential proof system `DiagProof` (`atDay n := {w | ∀ φ, DiagProof n φ → w φ = true}`).
   * Two canonical worlds in `diagDeductiveStream.limit`:
     - `trueDiagWorld v` (the standard reflective world via `DiagProof.sound`),
     - `allBoxTrueWorld` (the rank-0 / inconsistent-box world where every `□⟨k⟩ φ` holds, proving
       Gödel-style non-refutability of low-budget reflection inside `DiagProof`!).
2. **§2 Agreement Theorems (`Modal / Bounded Löb ⟹ LIA`)**:
   * `li_converges_of_diagProof`: Any `DiagProof k φ` forces every Logical Inductor over
     `diagDeductiveStream` to converge `1 - ε < P n φ`.
   * `li_timely_parametric_bounded_lob`: Combining `diagProof_parametric_bounded_lob` with
     `timely_provability_induction`, LIA **timely anticipates** parametric Bounded Löb conclusions
     on day `n` long before the `r + 2 * N n + 26`-step proof is derived!
   * `li_boundedFairBot_coop` & `li_timely_boundedFairBot_coop`: Both fixed `(N ≥ 36, M ≥ N + 9)`
     and growing families of bounded `FairBot`s force every Logical Inductor to price mutual
     cooperation `> 1 - ε` (timely, outpacing deduction).
   * `li_boundedTake5_spurious_persistence`: High-budget naive 5-and-10 (`N ≥ 128`) forces
     **every** Logical Inductor over `diagDeductiveStream` to price `take5` → `1` (showing LIA
     cannot rescue a naive proof-based agent from spurious proofs once embedded in `D_n`).
   * `li_natKripke_timely_consistency` & `li_natKripke_twoBox_disproof`: Over
     `natKripkeCompactStream`, LIA timely learns the infinite Gödel consistency hierarchy
     (`P n (□^[n + 1] ⊥) < ε`) and refutes the 2-box fixed point (`P n twoBox < ε`).
3. **§3 Fundamental Separation & Phase-Transition Theorems (`Modal vs. LIA`)**:
   * `diagProof_dogmatism_exploitation` (**Gödelian Non-Dogmatism in `diagDeductiveStream`**):
     Because `allBoxTrueWorld ∈ diagDeductiveStream.limit`, **no** Logical Inductor over
     `diagDeductiveStream` can dogmatically price `P n φ = 0` forever on any sentence true in
     `allBoxTrueWorld` (`□⟨0⟩ ⊥`, `boundedFairBotA 4 4`, `boundedTake5 4`,
     `guardedBoundedTake5 150`)—even though all four are strictly **false** in `trueDiagWorld`!
   * `twoWorld_diagProof_continuum_vs_forcing` (**Low-Budget Continuum vs. High-Budget Forcing**):
     On the consistent 2-world model `{trueDiagWorld v, allBoxTrueWorld}` (both in
     `diagDeductiveStream.limit`), for **every** `p ∈ (0, 1)` the weighted market `P_p` is a
     Logical Inductor against `Set.univ` pricing `(4, 4)` FairBot, budget-4 5-and-10, and
     guarded 5-and-10 at **arbitrary `p ∈ (0, 1)`**, while Bounded Löb collapses `(40, 50)`
     FairBot and budget-150 naive 5-and-10 uniquely to **`1`**!
   * `natKripke_finite_day_plausibility`: Every `rank k` (including `twoBox = rank 1`) is false
     in every `StandardModel` yet remains plausibly `1` in `natKripkeCompactStream.atDay d` for
     all `d ≤ k` before being eliminated on day `k + 1`.
-/

namespace Rati.Modal.LogicalInductionBridge

open Rati.LogicalInduction
open Rati.Modal
open Rati.Modal.ProvabilityAlgebra
open Rati.Modal.Semantics
open Rati.Modal.Boolos
open Rati.Modal.Intensional
open scoped Provability

/-! ### §1A. Algebraic Modal `WorldStream` (`natKripkeCompactStream`) -/

/-- `Option ℕ` compactification of `NatKripke`:
- `none` is the standard model `NatKripke.standardModel`,
- `some n` is the finite rank-`n` Kripke world. -/
noncomputable def natKripkeEval {R : Type*} [Zero R] [One R]
    (w : Option ℕ) (a : NatKripke) : R :=
  match w with
  | none => by classical exact if NatKripke.standardModel.eval a then 1 else 0
  | some n => by classical exact if n ∈ a.toSet then 1 else 0

/-- Shrinking `WorldStream` over `Option ℕ` along the Gödel consistency hierarchy:
day `d` keeps the standard model `none` and all worlds `some n` with `n ≥ d` (exactly those
surviving `¬ □^[d] ⊥`). -/
def natKripkeCompactStream : WorldStream (Option ℕ) where
  atDay d := {w : Option ℕ | match w with | none => True | some n => d ≤ n}
  anti _ _ hmn w hw := by
    cases w with
    | none => trivial
    | some n => exact le_trans hmn hw

theorem none_mem_natKripkeCompactStream_limit :
    (none : Option ℕ) ∈ natKripkeCompactStream.limit := by
  simp [WorldStream.limit, natKripkeCompactStream]

theorem natKripkeCompactStream_limit_nonempty :
    natKripkeCompactStream.limit.Nonempty :=
  ⟨none, none_mem_natKripkeCompactStream_limit⟩

theorem natKripkeEval_boxPow_zero {R : Type*} [Zero R] [One R]
    (k : ℕ) {w : Option ℕ} (hw : w ∈ natKripkeCompactStream.atDay (k + 1)) :
    natKripkeEval (R := R) w (boxPow (α := NatKripke) (k + 1)) = 0 := by
  cases w with
  | none =>
    simp only [natKripkeEval]
    exact ite_eq_right (FinCofin.standardModel_not_eval_boxPow NatKripke.standardModel (k + 1))
  | some n =>
    simp only [natKripkeEval]
    have hge : k + 1 ≤ n := hw
    have hset : (boxPow (α := NatKripke) (k + 1)).toSet = {m | m ≤ k} :=
      natKripke_box_iterate_bot k
    have hnot : n ∉ (boxPow (α := NatKripke) (k + 1)).toSet := by
      rw [hset]
      change ¬ (n ≤ k)
      omega
    exact ite_eq_right hnot

theorem natKripkeEval_rank_zero {R : Type*} [Zero R] [One R]
    (k : ℕ) {w : Option ℕ} (hw : w ∈ natKripkeCompactStream.atDay (k + 1)) :
    natKripkeEval (R := R) w (rank (α := NatKripke) k) = 0 := by
  cases w with
  | none =>
    simp only [natKripkeEval]
    have hnot : ¬ NatKripke.standardModel.eval (rank (α := NatKripke) k) := by
      intro h
      exact FinCofin.standardModel_not_eval_boxPow NatKripke.standardModel (k + 1)
        (NatKripke.standardModel.eval_mono (rank_le_boxPow_succ k) h)
    exact ite_eq_right hnot
  | some n =>
    simp only [natKripkeEval]
    have hge : k + 1 ≤ n := hw
    have hnot : n ∉ (rank (α := NatKripke) k).toSet := by
      intro hmem
      have hbox : n ∈ (ProvabilityAlgebra.box^[k + 1] (⊥ : NatKripke)).toSet :=
        (rank_le_boxPow_succ (α := NatKripke) k) hmem
      rw [natKripke_box_iterate_bot k] at hbox
      change n ≤ k at hbox
      omega
    exact ite_eq_right hnot

theorem natKripkeEval_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : Option ℕ) (a : NatKripke) : 0 ≤ natKripkeEval (R := R) w a := by
  cases w <;> simp only [natKripkeEval] <;> split_ifs <;> norm_num

theorem natKripkeEval_le_one {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : Option ℕ) (a : NatKripke) : natKripkeEval (R := R) w a ≤ 1 := by
  cases w <;> simp only [natKripkeEval] <;> split_ifs <;> norm_num

/-! ### §1B. Unquotiented Deductive `WorldStream` (`diagDeductiveStream` on `DiagProof`) -/

/-- A propositional truth assignment on `DiagForm` (matching propositional worlds in `PC(D_n)`
from Garrabrant et al. 2016): respects `top`, `bot`, and `imp`, while treating `box` and `fix`
as atomic propositions constrained only by what `DiagProof` deduces! -/
structure DiagPropWorld where
  val : DiagForm → Bool
  val_top : val .top = true
  val_bot : val .bot = false
  val_imp : ∀ φ ψ, val (.imp φ ψ) = (!val φ || val ψ)

/-- `{0, 1}`-valued claim evaluation for `DiagPropWorld` in any ring `R`. -/
def diagEval {R : Type*} [Zero R] [One R] (w : DiagPropWorld) (φ : DiagForm) : R :=
  if w.val φ then 1 else 0

theorem diagEval_nonneg {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : DiagPropWorld) (φ : DiagForm) : 0 ≤ diagEval (R := R) w φ := by
  unfold diagEval; split_ifs <;> norm_num

theorem diagEval_le_one {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (w : DiagPropWorld) (φ : DiagForm) : diagEval (R := R) w φ ≤ 1 := by
  unfold diagEval; split_ifs <;> norm_num

/-- **The Exact Deductive World Stream `PC(D_n)` of `DiagProof`**:
day `n` consists of all propositional worlds consistent with every theorem provable in `DiagProof`
at cost `≤ n`. -/
def diagDeductiveStream : WorldStream DiagPropWorld where
  atDay n := {w : DiagPropWorld | ∀ φ : DiagForm, DiagProof n φ → w.val φ = true}
  anti _ _ hmn _ hw φ hφ := hw φ (DiagProof.mono hmn hφ)

/-- **Canonical Standard Reflective World**: evaluates `DiagForm` via `DiagForm.eval v`. -/
noncomputable def trueDiagWorld (v : ℕ → Prop) : DiagPropWorld where
  val φ := by classical exact if φ.eval v then true else false
  val_top := by classical simp [DiagForm.eval]
  val_bot := by classical simp [DiagForm.eval]
  val_imp φ ψ := by
    classical
    simp only [DiagForm.eval]
    by_cases hφ : φ.eval v <;> by_cases hψ : ψ.eval v <;> simp [hφ, hψ]

theorem trueDiagWorld_mem_limit (v : ℕ → Prop) :
    trueDiagWorld v ∈ diagDeductiveStream.limit := by
  simp only [WorldStream.limit, Set.mem_iInter, diagDeductiveStream, Set.mem_ofPred_eq]
  intro n φ hp
  classical
  simp only [trueDiagWorld]
  exact ite_eq_left (DiagProof.sound hp v)

theorem diagDeductiveStream_limit_nonempty :
    diagDeductiveStream.limit.Nonempty :=
  ⟨trueDiagWorld (fun _ => True), trueDiagWorld_mem_limit _⟩

/-! #### The Rank-0 / All-Boxes-True World (`allBoxTrueWorld`) -/

mutual
  /-- Non-standard reflective semantics where every bounded provability box `□⟨k⟩ φ` evaluates to
  `True` (the exact unquotiented analogue of world `0` in `NatKripke` where `□⊥` holds!). -/
  def allBoxTrueEval : DiagForm → Prop
    | .atom _ => False
    | .top => True
    | .bot => False
    | .imp φ ψ => allBoxTrueEval φ → allBoxTrueEval ψ
    | .box _ _ => True
    | .fix sys i => allBoxTrueGuardedEval (sys i)

  /-- Evaluation of a `GuardedTmpl n` under the all-boxes-true interpretation. -/
  def allBoxTrueGuardedEval {n : ℕ} : GuardedTmpl n → Prop
    | .lit φ => allBoxTrueEval φ
    | .top => True
    | .bot => False
    | .imp t₁ t₂ => allBoxTrueGuardedEval t₁ → allBoxTrueGuardedEval t₂
    | .box _ _ => True
end

theorem allBoxTrueGuardedEval_inst {n : ℕ} (env : Fin n → DiagForm) :
    ∀ (t : GuardedTmpl n), allBoxTrueEval (t.inst env) ↔ allBoxTrueGuardedEval t
  | .lit _ => Iff.rfl
  | .top => Iff.rfl
  | .bot => Iff.rfl
  | .imp t₁ t₂ => imp_congr (allBoxTrueGuardedEval_inst env t₁) (allBoxTrueGuardedEval_inst env t₂)
  | .box _ _ => Iff.rfl

/-- **Non-Standard Soundness**: `allBoxTrueEval` validates **every** theorem of `DiagProof` at
**every** cost `k : ℕ` (including all `fixElim`/`fixIntro` axioms)! -/
theorem diagProof_sound_allBoxTrue {k : ℕ} {φ : DiagForm} (h : DiagProof k φ) :
    allBoxTrueEval φ := by
  induction h with
  | mono _ _ ih => exact ih
  | topIntro => trivial
  | kAx _ _ => exact fun a _ => a
  | sAx _ _ _ => exact fun f g a => f a (g a)
  | mp _ _ ih₁ ih₂ => exact ih₁ ih₂
  | nec _ _ => trivial
  | boxMono _ _ => exact fun _ => trivial
  | boxMp _ _ _ _ => exact fun _ _ => trivial
  | boxFour _ _ => exact fun _ => trivial
  | fixElim sys i =>
    intro hfix
    exact (allBoxTrueGuardedEval_inst (DiagForm.fix sys) (sys i)).mpr hfix
  | fixIntro sys i =>
    intro hunf
    exact (allBoxTrueGuardedEval_inst (DiagForm.fix sys) (sys i)).mp hunf

/-- The rank-0 / all-boxes-true `DiagPropWorld`. -/
noncomputable def allBoxTrueWorld : DiagPropWorld where
  val φ := by classical exact if allBoxTrueEval φ then true else false
  val_top := by classical simp [allBoxTrueEval]
  val_bot := by classical simp [allBoxTrueEval]
  val_imp φ ψ := by
    classical
    simp only [allBoxTrueEval]
    by_cases hφ : allBoxTrueEval φ <;> by_cases hψ : allBoxTrueEval ψ <;> simp [hφ, hψ]

/-- `allBoxTrueWorld` lies in `diagDeductiveStream.limit` (consistent with ALL of `DiagProof`)! -/
theorem allBoxTrueWorld_mem_limit :
    allBoxTrueWorld ∈ diagDeductiveStream.limit := by
  simp only [WorldStream.limit, Set.mem_iInter, diagDeductiveStream, Set.mem_ofPred_eq]
  intro n φ hp
  classical
  simp only [allBoxTrueWorld]
  exact ite_eq_left (diagProof_sound_allBoxTrue hp)

/-! ### §2. Agreement Theorems (`Modal / Bounded Löb ⟹ LIA`) -/

section Agreement

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- **Master Deductive Bridge (`DiagProof ⟹ LIA`)**:
If `DiagProof k φ`, then every Logical Inductor `P` over `diagDeductiveStream` (whose trader class
contains the day-`k` shifted ramp buyer) eventually prices `φ` above `1 - ε`! -/
theorem li_converges_of_diagProof
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {k : ℕ} {φ : DiagForm} (hproof : DiagProof k φ)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader k
      (scaledTrader
        (fun n => ctsIndLt (ε / 2) ((Finsupp.single φ (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single φ (1 : R))) ∈ 𝒯) :
    ∃ N : ℕ, ∀ n ≥ N, 1 - ε < P n φ := by
  have hworld : ∀ n ≥ k, ∀ w ∈ diagDeductiveStream.atDay n,
      (1 : R) ≤ (Finsupp.single φ (1 : R)).sum (fun χ q => q * diagEval w χ) := by
    intro n hnk w hw
    have hwφ : w.val φ = true := hw φ (DiagProof.mono hnk hproof)
    simp [Finsupp.sum_single_index, diagEval, hwφ]
  obtain ⟨N, hN⟩ := eventually_linear_ge_cts diagDeductiveStream_limit_nonempty hLI
    (Finsupp.single φ 1) 1 k hworld hε hmem
  refine ⟨N, fun n hn => ?_⟩
  have := hN n hn
  simpa [Finsupp.sum_single_index] using this

/-- **Timely Parametric Bounded Löb in Logical Induction**:
For any parametric family `φ : ℕ → DiagForm` satisfying the hypotheses of
`diagProof_parametric_bounded_lob`, even though the proof lengths `reveal n = r + 2 * N n + 26`
may grow arbitrarily fast, **every** Logical Inductor over `diagDeductiveStream` learns to price
`φ n` above `1 - ε` **on day `n`** (outpacing deduction by `reveal n - n`)! -/
theorem li_timely_parametric_bounded_lob
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {r : ℕ} {φ : ℕ → DiagForm} {N f : ℕ → ℕ}
    (hrefl : ∀ k, DiagProof r (.imp (.box (f k) (φ k)) (φ k)))
    (hN_ge : ∀ k, k ≤ N k)
    (hf_ge : ∀ k, 2 * N k + 4 ≤ f k)
    {ε : R} (hε : 0 < ε)
    (hmem : timelyBuyTrader P (fun k => φ (k + (r + 27)))
      (fun k => r + 2 * N (k + (r + 27)) + 26) (1 - ε) ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 - ε < P n (φ (n + (r + 27))) := by
  have hprov := DiagProof.diagProof_parametric_bounded_lob hrefl hN_ge hf_ge
  refine timely_provability_induction diagDeductiveStream_limit_nonempty hLI
    (fun k => φ (k + (r + 27))) (fun k => r + 2 * N (k + (r + 27)) + 26)
    (fun _ w _ => diagEval_nonneg w _)
    (fun k w hw => ?_) hε hmem
  have hp : DiagProof (r + 2 * N (k + (r + 27)) + 26) (φ (k + (r + 27))) :=
    hprov (k + (r + 27)) (by omega)
  simp [diagEval, hw _ hp]

/-- **Bounded `FairBot` Cooperation inside LIA (Fixed Budgets)**:
Whenever `N ≥ 36` and `M ≥ N + 9`, every Logical Inductor over `diagDeductiveStream` prices
mutual cooperation of `boundedFairBotA N M` and `boundedFairBotB N M` arbitrarily close to `1`! -/
theorem li_boundedFairBot_coop
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {N M : ℕ} (hN : 36 ≤ N) (hM : N + 9 ≤ M)
    {ε : R} (hε : 0 < ε)
    (hmemA : shiftTrader (N + M + 2)
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (DiagProof.boundedFairBotA N M) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (DiagProof.boundedFairBotA N M) (1 : R))) ∈ 𝒯)
    (hmemB : shiftTrader (N + M + 2)
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (DiagProof.boundedFairBotB N M) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (DiagProof.boundedFairBotB N M) (1 : R))) ∈ 𝒯) :
    (∃ N₁ : ℕ, ∀ n ≥ N₁, 1 - ε < P n (DiagProof.boundedFairBotA N M)) ∧
    (∃ N₂ : ℕ, ∀ n ≥ N₂, 1 - ε < P n (DiagProof.boundedFairBotB N M)) := by
  have hcoop := DiagProof.diagProof_boundedFairBot_coop hN hM
  have hA : DiagProof (N + M + 2) (DiagProof.boundedFairBotA N M) :=
    DiagProof.mono (by omega) hcoop.1
  have hB : DiagProof (N + M + 2) (DiagProof.boundedFairBotB N M) :=
    DiagProof.mono (by omega) hcoop.2
  exact ⟨li_converges_of_diagProof hLI hA hε hmemA,
    li_converges_of_diagProof hLI hB hε hmemB⟩

/-- **Timely Bounded `FairBot` Cooperation inside LIA**:
For the growing sequence of bounded FairBots `k ↦ boundedFairBotA (k + 36) (k + 45)`, every
Logical Inductor learns to price cooperation `> 1 - ε` **on day `k`**, long before the
`2 * k + 83`-step proof is derived! -/
theorem li_timely_boundedFairBot_coop
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {ε : R} (hε : 0 < ε)
    (hmem : timelyBuyTrader P (fun k => DiagProof.boundedFairBotA (k + 36) (k + 45))
      (fun k => 2 * k + 83) (1 - ε) ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 - ε < P n (DiagProof.boundedFairBotA (n + 36) (n + 45)) := by
  refine timely_provability_induction diagDeductiveStream_limit_nonempty hLI
    (fun k => DiagProof.boundedFairBotA (k + 36) (k + 45)) (fun k => 2 * k + 83)
    (fun _ w _ => diagEval_nonneg w _)
    (fun k w hw => ?_) hε hmem
  have hcoop := (DiagProof.diagProof_boundedFairBot_coop (N := k + 36) (M := k + 45)
    (by omega) (by omega)).1
  have hp : DiagProof (2 * k + 83) (DiagProof.boundedFairBotA (k + 36) (k + 45)) :=
    DiagProof.mono (by omega) hcoop
  simp [diagEval, hw _ hp]

/-- **Spurious Proof Persistence in Logical Induction**:
For any high-budget naive 5-and-10 agent (`N ≥ 128`), because `boundedTake5 N` is provable at
cost `164`, **every** Logical Inductor over `diagDeductiveStream` MUST eventually price
`boundedTake5 N` arbitrarily close to `1`!
Logical Induction alone does **not** shield a naive proof-based agent from the Spurious Proof
Paradox once its source code is embedded in the deductive stream. -/
theorem li_boundedTake5_spurious_persistence
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {N : ℕ} (hN : 128 ≤ N)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader 164
      (scaledTrader
        (fun n => ctsIndLt (ε / 2)
          ((Finsupp.single (boundedTake5 N) (1 : R)).sum (fun χ q => q * P n χ))
          (1 - ε / 2))
        (Finsupp.single (boundedTake5 N) (1 : R))) ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, 1 - ε < P n (boundedTake5 N) :=
  li_converges_of_diagProof hLI (boundedTake5_falls_into_paradox hN) hε hmem

/-- **Timely Consistency Hierarchy Disproof in LIA (over `natKripkeCompactStream`)**:
Every Logical Inductor over `natKripkeCompactStream` timely learns that `□^[n + 1] ⊥` is false
(`P n (□^[n + 1] ⊥) < ε` on day `n`, one step ahead of refutation on day `n + 1`)! -/
theorem li_natKripke_timely_consistency
    {𝒯 : Set (Trader NatKripke R)} {P : Market NatKripke R}
    (hLI : IsLogicalInductorStream natKripkeCompactStream (natKripkeEval (R := R)) 𝒯 P)
    {ε : R} (hε : 0 < ε)
    (hmem : timelySellTrader P (fun k => boxPow (α := NatKripke) (k + 1)) (fun k => k + 1) ε ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, P n (boxPow (α := NatKripke) (n + 1)) < ε :=
  timely_disproof_induction natKripkeCompactStream_limit_nonempty hLI
    (fun k => boxPow (α := NatKripke) (k + 1)) (fun k => k + 1)
    (fun _ w _ => natKripkeEval_le_one w _)
    (fun k _ hw => natKripkeEval_boxPow_zero k hw)
    hε hmem

/-- **Refutation of the 2-Box Fixed Point (`rank 1`) in LIA**:
Over `natKripkeCompactStream`, every Logical Inductor eventually prices the 2-box fixed point
(`rank 1 = ⟨{1}⟩`) below `ε`! -/
theorem li_natKripke_twoBox_disproof
    {𝒯 : Set (Trader NatKripke R)} {P : Market NatKripke R}
    (hLI : IsLogicalInductorStream natKripkeCompactStream (natKripkeEval (R := R)) 𝒯 P)
    {ε : R} (hε : 0 < ε)
    (hmem : shiftTrader 2
      (scaledTrader
        (fun n => ctsIndGt (ε / 2)
          ((Finsupp.single (rank (α := NatKripke) 1) (1 : R)).sum (fun χ q => q * P n χ))
          (0 + ε / 2))
        (-(Finsupp.single (rank (α := NatKripke) 1) (1 : R)))) ∈ 𝒯) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, P n (rank (α := NatKripke) 1) < ε := by
  have hworld : ∀ n ≥ 2, ∀ w ∈ natKripkeCompactStream.atDay n,
      (Finsupp.single (rank (α := NatKripke) 1) (1 : R)).sum
        (fun χ q => q * natKripkeEval w χ) ≤ 0 := by
    intro n hn w hw
    have hw2 : w ∈ natKripkeCompactStream.atDay 2 := natKripkeCompactStream.anti hn hw
    simp [Finsupp.sum_single_index, natKripkeEval_rank_zero 1 hw2]
  obtain ⟨N₀, hN₀⟩ := eventually_linear_le_cts natKripkeCompactStream_limit_nonempty hLI
    (Finsupp.single (rank (α := NatKripke) 1) 1) 0 2 hworld hε hmem
  refine ⟨N₀, fun n hn => ?_⟩
  have := hN₀ n hn
  simpa [Finsupp.sum_single_index] using this

end Agreement

/-! ### §3. Fundamental Separation & Phase-Transition Theorems (`Modal vs. LIA`) -/

section Separation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

/-- Constant `+1` share buyer on a single claim `φ : DiagForm`. -/
noncomputable def constBuyTrader (φ : DiagForm) : Trader DiagForm R :=
  fun _ => Finsupp.single φ 1

/-- **Gödelian Non-Dogmatism in `diagDeductiveStream`**:
If `allBoxTrueEval φ` holds (for example, `φ` is `□⟨0⟩ ⊥`, `boundedFairBotA 4 4`,
`boundedTake5 4`, or `guardedBoundedTake5 150`), then **no** Logical Inductor over
`diagDeductiveStream` (against `constBuyTrader φ`) can dogmatically price `P n φ = 0` for all `n`!
Buying `+1` share daily has zero downside on every plausible world and unbounded profit `N + 1`
on `allBoxTrueWorld ∈ diagDeductiveStream.limit`—even when `φ` is strictly **false** in the true
reflective model `trueDiagWorld`! -/
theorem diagProof_dogmatism_exploitation
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    {φ : DiagForm} (hallBox : allBoxTrueEval φ)
    (hmem : constBuyTrader (R := R) φ ∈ 𝒯) :
    ¬ (∀ n : ℕ, P n φ = 0) := by
  intro hzero
  apply hLI (constBuyTrader φ) hmem
  constructor
  · refine ⟨0, fun N w _ => ?_⟩
    rw [neg_zero]
    unfold worldProfit
    refine Finset.sum_nonneg fun n _ => ?_
    unfold dayProfit constBuyTrader
    rw [portfolioProfit_single, hzero n, sub_zero, one_mul]
    exact diagEval_nonneg w φ
  · intro M
    obtain ⟨N, hN⟩ := exists_nat_gt M
    refine ⟨N, allBoxTrueWorld, diagDeductiveStream.limit_subset N allBoxTrueWorld_mem_limit, ?_⟩
    have hval : diagEval (R := R) allBoxTrueWorld φ = 1 := by
      classical
      simp [diagEval, allBoxTrueWorld, hallBox]
    have hsum : worldProfit P (diagEval (R := R)) (constBuyTrader φ) allBoxTrueWorld N =
        ((N + 1 : ℕ) : R) := by
      unfold worldProfit
      have hday : ∀ n ∈ Finset.range (N + 1),
          dayProfit P (diagEval (R := R)) (constBuyTrader φ) allBoxTrueWorld n = 1 := by
        intro n _
        unfold dayProfit constBuyTrader
        rw [portfolioProfit_single, hval, hzero n, sub_zero, one_mul]
      rw [Finset.sum_congr rfl hday, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    rw [hsum]
    push_cast
    linarith

/-- **Concrete Non-Dogmatism Corollaries**:
In `diagDeductiveStream`, **no** Logical Inductor can dogmatically price `□⟨0⟩ ⊥`,
`boundedFairBotA 4 4`, `boundedTake5 4`, or `guardedBoundedTake5 150` at `0` forever—even
though all four are strictly **false** in the standard reflective model `trueDiagWorld`! -/
theorem li_lowBudget_cannot_dogmatically_reject
    {𝒯 : Set (Trader DiagForm R)} {P : Market DiagForm R}
    (hLI : IsLogicalInductorStream diagDeductiveStream (diagEval (R := R)) 𝒯 P)
    (hmem₀ : constBuyTrader (R := R) (.box 0 .bot) ∈ 𝒯)
    (hmemFB : constBuyTrader (R := R) (DiagProof.boundedFairBotA 4 4) ∈ 𝒯)
    (hmem5 : constBuyTrader (R := R) (boundedTake5 4) ∈ 𝒯)
    (hmemG : constBuyTrader (R := R) (guardedBoundedTake5 150) ∈ 𝒯) :
    (¬ ∀ n, P n (.box 0 .bot) = 0) ∧
    (¬ ∀ n, P n (DiagProof.boundedFairBotA 4 4) = 0) ∧
    (¬ ∀ n, P n (boundedTake5 4) = 0) ∧
    (¬ ∀ n, P n (guardedBoundedTake5 150) = 0) :=
  ⟨diagProof_dogmatism_exploitation hLI trivial hmem₀,
   diagProof_dogmatism_exploitation hLI trivial hmemFB,
   diagProof_dogmatism_exploitation hLI trivial hmem5,
   diagProof_dogmatism_exploitation hLI trivial hmemG⟩

omit [Archimedean R] in
/-- **Low-Budget Continuum Indeterminacy vs. High-Budget Löbian Forcing**:
Consider the canonical 2-world consistent sub-stream
`W_two := WorldStream.const ({trueDiagWorld v, allBoxTrueWorld} : Set DiagPropWorld)` (both of
whose worlds lie inside `diagDeductiveStream.limit`, validating **every** theorem of `DiagProof`!).

For **every** rational/field probability `p ∈ (0, 1)`, there exists a Logical Inductor `P_p` on
`W_two` unexploitable against **`Set.univ`** (every trader whatsoever!) such that:
1. **Below the Bounded Löb threshold**: `P_p` assigns the **arbitrary** probability `p` to
   `boundedFairBotA 4 4`, `boundedTake5 4`, and `guardedBoundedTake5 150` (showing pure
   unexploitability cannot uniquely select cooperation or defection below threshold!).
2. **Above the Bounded Löb threshold**: Bounded Löb collapses the entire continuum `(0, 1)` to
   the unique price **`1`** on `boundedFairBotA 40 50`, `boundedFairBotB 40 50`, and
   `boundedTake5 150`! -/
theorem twoWorld_diagProof_continuum_vs_forcing (v : ℕ → Prop)
    {p : R} (hp0 : 0 < p) (hp1 : p < 1) :
    let wT := trueDiagWorld v
    let wB := allBoxTrueWorld
    let S : Finset DiagPropWorld := by classical exact {wT, wB}
    ∃ P : Market DiagForm R,
      IsLogicalInductorStream (WorldStream.const (S : Set DiagPropWorld))
        (diagEval (R := R)) Set.univ P ∧
      (∀ n, P n (DiagProof.boundedFairBotA 4 4) = p) ∧
      (∀ n, P n (boundedTake5 4) = p) ∧
      (∀ n, P n (guardedBoundedTake5 150) = p) ∧
      (∀ n, P n (DiagProof.boundedFairBotA 40 50) = 1) ∧
      (∀ n, P n (DiagProof.boundedFairBotB 40 50) = 1) ∧
      (∀ n, P n (boundedTake5 150) = 1) := by
  classical
  intro wT wB S
  have hne : wT ≠ wB := by
    intro heq
    have h0 := congrArg (fun w : DiagPropWorld => w.val (.box 0 .bot)) heq
    have hT : wT.val (.box 0 .bot) = false := by
      simp only [wT, trueDiagWorld, DiagForm.eval]
      exact ite_eq_right (DiagProof.consistent 0)
    have hB : wB.val (.box 0 .bot) = true := by
      simp only [wB, allBoxTrueWorld, allBoxTrueEval]
      exact ite_eq_left trivial
    rw [hT, hB] at h0
    cases h0
  let μ : DiagPropWorld → R := fun w => if w = wB then p else 1 - p
  have hμ_pos : ∀ w ∈ S, 0 < μ w := by
    intro w hw
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · simp only [μ, hne, ↓reduceIte]; linarith
    · simp only [μ, ↓reduceIte]; exact hp0
  have hZ : ∑ w ∈ S, μ w = 1 := by
    have hnotin : wT ∉ ({wB} : Finset DiagPropWorld) := by
      simp [hne]
    rw [show S = insert wT {wB} from rfl, Finset.sum_insert hnotin, Finset.sum_singleton]
    simp only [μ, hne, ↓reduceIte]
    ring
  let P : Market DiagForm R :=
    fun _ φ => (∑ w ∈ S, μ w * diagEval (R := R) w φ) / (∑ w ∈ S, μ w)
  have hLI : IsLogicalInductorStream (WorldStream.const (S : Set DiagPropWorld))
      (diagEval (R := R)) Set.univ P :=
    probMeasure_isLogicalInductor S μ hμ_pos (diagEval (R := R))
  have hP_eval : ∀ n φ, P n φ = (1 - p) * diagEval (R := R) wT φ + p * diagEval (R := R) wB φ := by
    intro n φ
    have hnotin : wT ∉ ({wB} : Finset DiagPropWorld) := by simp [hne]
    simp only [P, hZ, div_one]
    rw [show S = insert wT {wB} from rfl, Finset.sum_insert hnotin, Finset.sum_singleton]
    simp only [μ, hne, ↓reduceIte]
  have heval_zero_one : ∀ φ, ¬ φ.eval v → allBoxTrueEval φ → ∀ n, P n φ = p := by
    intro φ hfalse htrue n
    rw [hP_eval n φ]
    have h1 : diagEval (R := R) wT φ = 0 := by
      simp [diagEval, wT, trueDiagWorld, hfalse]
    have h2 : diagEval (R := R) wB φ = 1 := by
      simp [diagEval, wB, allBoxTrueWorld, htrue]
    rw [h1, h2]; ring
  have heval_one_one : ∀ {k} φ, DiagProof k φ → ∀ n, P n φ = 1 := by
    intro k φ hproof n
    rw [hP_eval n φ]
    have h1 : diagEval (R := R) wT φ = 1 := by
      simp [diagEval, wT, trueDiagWorld, DiagProof.sound hproof v]
    have h2 : diagEval (R := R) wB φ = 1 := by
      simp [diagEval, wB, allBoxTrueWorld, diagProof_sound_allBoxTrue hproof]
    rw [h1, h2]; ring
  have hfb_low := DiagProof.diagProof_boundedFairBot_A_defects_below_five (N := 4) 4 (by omega) v
  have h5_low := (boundedTake5_escapes_below_five (N := 4) (by omega) v).1
  have hG_low := (guardedBoundedTake5_always_takes_ten 150 v).1
  have hfb_high := DiagProof.diagProof_boundedFairBot_coop (N := 40) (M := 50) (by omega) (by omega)
  have h5_high := boundedTake5_falls_into_paradox (N := 150) (by omega)
  exact ⟨P, hLI,
    heval_zero_one _ hfb_low trivial,
    heval_zero_one _ h5_low trivial,
    heval_zero_one _ hG_low trivial,
    heval_one_one _ hfb_high.1,
    heval_one_one _ hfb_high.2,
    heval_one_one _ h5_high⟩

omit [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R] in
/-- **Pre-Refutation Plausibility in `natKripkeCompactStream` vs. Standard-Model Falsity**:
For every rank `k : ℕ` (including the 2-box fixed point `rank 1 = ⟨{1}⟩`):
1. `rank k` is **strictly false** in `NatKripke.standardModel` (and in every `StandardModel` of
   every Boolean `ProvabilityAlgebra`),
2. **Yet** on every finite day `d ≤ k`, `natKripkeCompactStream.atDay d` STILL contains a plausible
   world (`some k`) where `rank k` evaluates to `1`,
3. And from day `k + 1` onward, every plausible world in `natKripkeCompactStream.atDay (k + 1)`
   forces `rank k` to `0`! -/
theorem natKripke_finite_day_plausibility (k : ℕ) :
    (natKripkeEval (R := R) none (rank (α := NatKripke) k) = 0) ∧
    (∀ d ≤ k, ∃ w ∈ natKripkeCompactStream.atDay d,
      natKripkeEval (R := R) w (rank (α := NatKripke) k) = 1) ∧
    (∀ w ∈ natKripkeCompactStream.atDay (k + 1),
      natKripkeEval (R := R) w (rank (α := NatKripke) k) = 0) := by
  refine ⟨natKripkeEval_rank_zero k trivial, ?_, fun w hw => natKripkeEval_rank_zero k hw⟩
  intro d hdk
  refine ⟨some k, hdk, ?_⟩
  simp only [natKripkeEval]
  have hmem : k ∈ (rank (α := NatKripke) k).toSet := by
    unfold rank
    have h1 : k ∈ (ProvabilityAlgebra.box^[k + 1] (⊥ : NatKripke)).toSet := by
      rw [natKripke_box_iterate_bot k]
      exact show k ≤ k from le_rfl
    have h2 : k ∉ (ProvabilityAlgebra.box^[k] (⊥ : NatKripke)).toSet := by
      cases k with
      | zero => exact id
      | succ k' =>
        rw [natKripke_box_iterate_bot k']
        change ¬ (k' + 1 ≤ k')
        omega
    exact ⟨h1, h2⟩
  exact ite_eq_left hmem

end Separation

end Rati.Modal.LogicalInductionBridge
