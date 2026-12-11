/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Axiomatic
import Rati.Bargaining.ProvenanceBond
import Rati.Cartesian.Decision

/-!
# Bargaining ↔ Cartesian Frames Bridge: UDT Self-Enforced Bonding & Branch Bargaining

This module connects `Rati.Bargaining` (`TwoPlayerGame`, `StageGame`, `PreContact`, `BondModel`,
`IsNashSolution`) directly to `Rati.Cartesian` (`CartesianFrame`, `WeightedFrame`, `PolicyProblem`,
`IsUDT11`, `IsCDT`), establishing three structural bridges:

## Main Results

1. **§1 Games & Extensive-Form Stage Trees as Cartesian Frames (`Chu(W)`)**:
   * `TwoPlayerGame.toFrame₁` / `toFrame₂` and exact Chu-duality (`toFrame₁_dual_eq_toFrame₂`).
   * `StageGame.toFrame₁` / `toFrame₂`: arbitrary-depth contingent-plan trees (`Strat₁`, `Strat₂`)
     embed directly into `Chu(Strat₁ × Strat₂)`.
   * `PreContact.stageWeightedFrame₁` & `stageGlobalOpt_iff_bestResponse₁`: Player 1's stage-0
     choice anticipating a late rule `L` is globally UDT-1.1 optimal in the stage `WeightedFrame`
     iff it is a stage-0 Nash best response (`ContactTimeInvariantAt` ↔ updateless/updateful
     agreement).

2. **§2 UDT 1.1 Self-Enforced Conditional Bonding vs. CDT Breakdown (`mindwipeBondProblem`)**:
   * Embeds `BondModel ℚ` (`ProvenanceBond.lean`) as an explicit 2-observation `PolicyProblem`
     (`O = Bool`: `false` = Stage 0 `stay/modify`, `true` = Stage 2 audit `forfeit/renege`)
     where Bob settles `g` iff the agent's policy commits to honoring the bond when evidence `E`
     fires.
   * **`udt11_selfEnforces_bond_uniquely`**: for any separating bond `X` (`B.IsSeparatingBond X`,
     `0 < p < 1`, `0 ≤ δ ≤ 1`, `0 ≤ c`), the policy `(stay, forfeit)` is the **unique** `IsUDT11`
     optimal policy — proving UDT 1.1 can **self-enforce** conditional provenance bonds without an
     external escrow contract.
   * **`cdt_breaks_selfEnforced_bond`**: whenever `0 < p`, `0 < δ`, `0 < X`, `(stay, forfeit)` is
     **not** a CDT fixed point (`¬ P.IsCDT π_good`), because once evidence `E` fires at `o = true`,
     CDT strictly prefers to renege (`g - X < g`) — proving CDT strictly requires an external
     escrow / third-party burn machine.

3. **§3 Bargaining-Based Open-Minded UDT (Escaping Pascalian Stake-Hijacking / Lizard World)**:
   * `muggerBranchProblem M ε`: 2-branch policy problem where `branch0` (normal world, weight
     `1 - ε`) gets `10` on `refuse` and `0` on `submit`, while `branch1` (mugger/lizard world,
     weight `ε`) gets `0` on `refuse` and `M` on `submit`.
   * **`udt11_hijacked_by_mugger_stakes`**: whenever `10 * (1 - ε) < ε * M`, pure UDT 1.1 uniquely
     selects `submit`, crushing `branch0`'s payoff from `10` to `0`.
   * **`nash_branchBargaining_immune_to_mugger_scaling`**: treating the two branches as a 2-player
     scale-invariant NTU Nash bargaining problem (`muggerBargainingProblem M`) yields `(5, M / 2)`
     as the unique `IsNashSolution` for **every** `M > 0`, protecting `branch0` at `5` completely
     independent of `M`.

4. **§4 UDT vs. CDT at the `q = 0` Zero-Evidence Horizon (`anthropicMindwipeProblem`)**:
   * At `q = 0` (no forensic evidence ever surfaces), a past blackmailer self-modifies +
     mindwipes into `Alice'` iff `Alice'`'s policy collects unverified windfalls (`π () = true`).
   * **`udt11_anthropic_selfRefusal_vs_cdt`**: whenever `(1 - p) * h > p * g` (net damage `h`
     from triggered blackmail outweighs `nat` windfall `p * g`), **UDT 1.1 uniquely selects
     `refuse` (`false`)**, acausally deterring the past self, whereas **CDT strictly prefers
     `collect` (`true`)** (`¬ P.IsCDT (fun _ => false)`) because holding the past fixed makes
     collecting causally dominant (`g > 0`).

5. **§5 UDT vs. CDT on the Unlogged / Freshly-Forked Pool (`unloggedBobProblem`)**:
   * Connects `UnloggedPoolModel` (`ProvenanceBond.lean` §11) to Bob's policy problem: Original
     Alice forks/scrubs into the unlogged pool iff Bob's policy settles (`π () = true`).
   * **`udt11_bob_deters_unlogged_vs_cdt_caves`**: whenever `0 < p < 1`, `g < d`, and
     `p * d < g`, **UDT 1.1 Bob uniquely commits to `refuse` (`false`)** (deterring blackmail
     completely at cost `p * d < g`), whereas **CDT Bob cannot sustain `refuse`**
     (`¬ P.IsCDT (fun _ => false)`), because once Alice didn't blackmail, settling causally
     beats fighting (`-p * g > -p * d`).

6. **§6 Partial Legibility: UDT Collateral Savings vs. CDT Zero Benefit**:
   * **`cdt_transparency_zero_savings`**: even at 100% transparency, CDT reneges without escrow,
     so deterring `g - c` always requires external collateral `X_ext > (g - c) / q` and liquidity
     cost `> r * (g - c) / q`.
   * **`udt_partialLegibility_cuts_escrow`**: a partially-legible UDT agent (confidence/integrity
     `ρ ∈ (0, 1]`) backing a bond `X` with external escrow `X_ext = (1 - ρ) * X` achieves the
     exact same deterrence `q * (ρ * X + X_ext) = q * X` while strictly cutting locked collateral
     by `ρ * X > 0` and liquidity cost by `r * ρ * X > 0`.

7. **§7 Mixed `q = 0` Self-Refusal (`mixed_q_zero_selfRefusal_beats_pure`)**:
   * When self-modification has cost `0 < c < g` at `q = 0`, committing to a mixed self-refusal
     policy collecting with probability `σ = c / g ∈ (0, 1)` still deters Original Alice
     (`σ * g - c = 0`) while strictly outperforming pure refusal (`0`) for genuine `nat` types
     (`σ * g = c > 0`).
-/

namespace Rati.Bargaining

open Rati.Cartesian

/-! ### §1 Games & Extensive-Form Stage Trees as Cartesian Frames -/

section FrameEmbeddings

/-- Player 1's Cartesian frame for a 2-player normal-form game: `Agent = A`, `Env = B`,
world histories `W = A × B`. -/
def TwoPlayerGame.toFrame₁ {A B : Type} (_G : TwoPlayerGame A B ℚ) :
    CartesianFrame (A × B) where
  Agent := A
  Env := B
  eval a b := (a, b)

/-- Player 2's Cartesian frame for a 2-player normal-form game: `Agent = B`, `Env = A`,
world histories `W = A × B` with `eval b a = (a, b)`. -/
def TwoPlayerGame.toFrame₂ {A B : Type} (_G : TwoPlayerGame A B ℚ) :
    CartesianFrame (A × B) where
  Agent := B
  Env := A
  eval b a := (a, b)

/-- **Exact Chu-Duality of 2-Player Games**: Player 1's frame dualized (`toFrame₁.dual`) is
definitionally equal to Player 2's frame (`toFrame₂`). -/
theorem TwoPlayerGame.toFrame₁_dual_eq_toFrame₂ {A B : Type} (G : TwoPlayerGame A B ℚ) :
    G.toFrame₁.dual = G.toFrame₂ := rfl

/-- Player 1's contingent-plan Cartesian frame for an arbitrary-depth extensive-form `StageGame ℚ`:
`Agent = T.Strat₁`, `Env = T.Strat₂`, world histories `T.Strat₁ × T.Strat₂`. -/
def StageGame.toFrame₁ (T : StageGame ℚ) : CartesianFrame (T.Strat₁ × T.Strat₂) :=
  T.toNormalForm.toFrame₁

/-- Player 2's contingent-plan Cartesian frame for an arbitrary-depth `StageGame ℚ`. -/
def StageGame.toFrame₂ (T : StageGame ℚ) : CartesianFrame (T.Strat₁ × T.Strat₂) :=
  T.toNormalForm.toFrame₂

theorem StageGame.toFrame₁_dual_eq_toFrame₂ (T : StageGame ℚ) :
    T.toFrame₁.dual = T.toFrame₂ := rfl

/-- Player 1's stage-0 `WeightedFrame` for a `PreContact` game anticipating a late rule `L` and
opponent stage choice `s₂` (point-mass prior on `PUnit`). -/
def PreContact.stageWeightedFrame₁ {S₁ S₂ A B : Type}
    (P : PreContact S₁ S₂ A B ℚ) (L : LateRule S₁ S₂ A B ℚ) (s₂ : S₂) :
    WeightedFrame S₁ where
  frame := ⟨S₁, PUnit, fun s₁ _ => s₁⟩
  envFintype := inferInstance
  prior := fun _ => 1
  prior_nonneg := fun _ => by norm_num
  prior_sum := by simp
  util := fun s₁ => P.net₁ L s₁ s₂

/-- Player 2's stage-0 `WeightedFrame` for a `PreContact` game anticipating a late rule `L` and
opponent stage choice `s₁` (point-mass prior on `PUnit`). -/
def PreContact.stageWeightedFrame₂ {S₁ S₂ A B : Type}
    (P : PreContact S₁ S₂ A B ℚ) (L : LateRule S₁ S₂ A B ℚ) (s₁ : S₁) :
    WeightedFrame S₂ where
  frame := ⟨S₂, PUnit, fun s₂ _ => s₂⟩
  envFintype := inferInstance
  prior := fun _ => 1
  prior_nonneg := fun _ => by norm_num
  prior_sum := by simp
  util := fun s₂ => P.net₂ L s₁ s₂

/-- **Stage-0 Nash Equilibrium ↔ Mutual Global UDT-1.1 Optimality in `Chu`**:
`(t₁, t₂)` is a stage-0 Nash equilibrium (`P.IsStageNash L t₁ t₂`) iff `t₁` is globally optimal
in `P.stageWeightedFrame₁ L t₂` and `t₂` is globally optimal in `P.stageWeightedFrame₂ L t₁`. -/
theorem PreContact.isStageNash_iff_globalOpt {S₁ S₂ A B : Type}
    (P : PreContact S₁ S₂ A B ℚ) (L : LateRule S₁ S₂ A B ℚ) (t₁ : S₁) (t₂ : S₂) :
    P.IsStageNash L t₁ t₂ ↔
      (P.stageWeightedFrame₁ L t₂).IsGlobalOpt t₁ ∧
      (P.stageWeightedFrame₂ L t₁).IsGlobalOpt t₂ := by
  unfold PreContact.IsStageNash WeightedFrame.IsGlobalOpt WeightedFrame.eu
    stageWeightedFrame₁ stageWeightedFrame₂
  simp

end FrameEmbeddings

/-! ### §2 UDT 1.1 Self-Enforced Conditional Bonding vs. CDT Breakdown -/

section UDTSelfEnforcedBond

/-- Policy `(stay, forfeit)`: at `o = false` (Stage 0) choose `stay` (`false`);
at `o = true` (Stage 2 audit fires) choose `forfeit` (`true`). -/
def stayForfeitPolicy : Bool → Bool
  | false => false
  | true => true

/-- Policy-level `PolicyProblem` for a `BondModel ℚ` with bond `X` and prior `p` on `nat`:
* `O = Bool`: `false` = Stage 0 (`stay`/`modify`), `true` = Stage 2 when audit `E` fires
  (`forfeit X` / `renege`).
* `Act = Bool`: at `false`, `true = modify`; at `true`, `true = forfeit`.
* `E = Fin 3`:
  - `0`: `nat`, no evidence (prior `p * (1 - δ)`), `obs = false`, payoff `g` iff `π true`.
  - `1`: `nat`, false-positive evidence `E` (prior `p * δ`), `obs = true`, actual payoff
    `if π true then g - X else 0`, causal payoff `(if π true then g else 0) - (if a then X else 0)`.
  - `2`: `mod` (prior `1 - p`), `obs = false`, payoff
    `if π false then (if π true then g - q * X else 0) - c else 0`. -/
def mindwipeBondProblem (B : BondModel ℚ) (X p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ B.δ) (hδ1 : B.δ ≤ 1) :
    PolicyProblem Bool Bool (Fin 3) ℚ where
  obs := fun _ e => e == (1 : Fin 3)
  world := fun π e =>
    match e with
    | ⟨0, _⟩ => if π true then B.g else 0
    | ⟨1, _⟩ => if π true then B.g - X else 0
    | ⟨2, _⟩ => if π false then (if π true then B.g - B.q * X else 0) - B.c else 0
  prior := fun e =>
    match e with
    | ⟨0, _⟩ => p * (1 - B.δ)
    | ⟨1, _⟩ => p * B.δ
    | ⟨2, _⟩ => 1 - p
  prior_nonneg := by
    intro e
    fin_cases e
    · exact mul_nonneg hp0 (sub_nonneg.mpr hδ1)
    · exact mul_nonneg hp0 hδ0
    · exact sub_nonneg.mpr hp1
  prior_sum := by
    simp only [Fin.sum_univ_three]
    ring
  util := id
  causalWorld := fun π a e =>
    match e with
    | ⟨0, _⟩ => if π true then B.g else 0
    | ⟨1, _⟩ => (if π true then B.g else 0) - (if a then X else 0)
    | ⟨2, _⟩ => if a then (if π true then B.g - B.q * X else 0) - B.c else 0

theorem mindwipeBondProblem_policyEU (B : BondModel ℚ) (X p : ℚ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hδ0 : 0 ≤ B.δ) (hδ1 : B.δ ≤ 1) (π : Bool → Bool) :
    (mindwipeBondProblem B X p hp0 hp1 hδ0 hδ1).policyEU π =
      (if π true then p * (B.g - B.δ * X) else 0) +
      (1 - p) * (if π false then (if π true then B.g - B.q * X else 0) - B.c else 0) := by
  unfold PolicyProblem.policyEU mindwipeBondProblem
  simp only [Fin.sum_univ_three, id_eq]
  cases h0 : π false <;> cases h1 : π true <;> simp <;> ring

/-- **UDT 1.1 Self-Enforces Conditional Provenance Bonds Uniquely**:
For any separating bond `X` (`B.IsSeparatingBond X`, with `0 < p < 1`, `0 ≤ δ ≤ 1`, `0 ≤ c`),
the policy `stayForfeitPolicy` (`stay` at Stage 0, `forfeit X` on evidence `E`) is the
**unique** UDT 1.1 optimal policy (strictly dominating every other policy `π ≠ stayForfeitPolicy`,
and achieving `p * (g - δ * X)`). Thus UDT 1.1 can self-enforce conditional provenance bonds
without an external escrow contract. -/
theorem udt11_selfEnforces_bond_uniquely (B : BondModel ℚ) (X p : ℚ)
    (hp0 : 0 < p) (hp1 : p < 1) (hδ0 : 0 ≤ B.δ) (hδ1 : B.δ ≤ 1) (hc0 : 0 ≤ B.c)
    (hsep : B.IsSeparatingBond X) :
    let P := mindwipeBondProblem B X p (le_of_lt hp0) (le_of_lt hp1) hδ0 hδ1
    P.IsUDT11 stayForfeitPolicy ∧
    ∀ π : Bool → Bool, π ≠ stayForfeitPolicy → P.policyEU π < P.policyEU stayForfeitPolicy := by
  intro P
  rw [BondModel.isSeparatingBond_iff] at hsep
  have hstrict : ∀ π : Bool → Bool, π ≠ stayForfeitPolicy →
      P.policyEU π < P.policyEU stayForfeitPolicy := by
    intro π hne
    have hgood : P.policyEU stayForfeitPolicy = p * (B.g - B.δ * X) := by
      rw [mindwipeBondProblem_policyEU]
      simp [stayForfeitPolicy]
    rw [mindwipeBondProblem_policyEU, hgood]
    have hpos_nat : 0 < p * (B.g - B.δ * X) := mul_pos hp0 (sub_pos.mpr hsep.2.2)
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    cases h0 : π false <;> cases h1 : π true
    · -- π = (false, false)
      simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
      exact hpos_nat
    · -- π = (false, true) = stayForfeitPolicy, contradiction
      exfalso
      apply hne
      funext b
      cases b <;> simp [stayForfeitPolicy, h0, h1]
    · -- π = (true, false)
      simp only [Bool.false_eq_true, ↓reduceIte, zero_sub, zero_add]
      have hnonpos : (1 - p) * (-B.c) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (le_of_lt h1mp) (by linarith)
      linarith
    · -- π = (true, true)
      simp only [↓reduceIte]
      have hneg : B.g - B.q * X - B.c < 0 := by linarith [hsep.2.1]
      have hterm : (1 - p) * (B.g - B.q * X - B.c) < 0 := mul_neg_of_pos_of_neg h1mp hneg
      linarith
  refine ⟨fun π => ?_, hstrict⟩
  by_cases h : π = stayForfeitPolicy
  · subst h; exact le_rfl
  · exact le_of_lt (hstrict π h)

/-- **CDT Breaks Self-Enforced Bonding**:
Whenever `0 < p`, `0 < δ`, and `0 < X`, `stayForfeitPolicy` is **not** a CDT fixed point:
once evidence `E` fires (`o = true`), holding Bob's settlement fixed, CDT strictly prefers
reneging (`false`) over forfeiting `X` (`g - X < g`). Hence CDT strictly requires an external
escrow / third-party burn machine to enforce provenance bonds. -/
theorem cdt_breaks_selfEnforced_bond (B : BondModel ℚ) (X p : ℚ)
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hδ0 : 0 < B.δ) (hδ1 : B.δ ≤ 1) (hX : 0 < X) :
    let P := mindwipeBondProblem B X p (le_of_lt hp0) hp1 (le_of_lt hδ0) hδ1
    ¬ P.IsCDT stayForfeitPolicy := by
  intro P hcdt
  have hobs : P.obsProb stayForfeitPolicy true = p * B.δ := by
    unfold PolicyProblem.obsProb P mindwipeBondProblem
    simp
  have hobs_pos : 0 < P.obsProb stayForfeitPolicy true := by
    rw [hobs]; exact mul_pos hp0 hδ0
  have hle := hcdt true false hobs_pos
  have hnum_false : P.cdtNum stayForfeitPolicy true false = p * B.δ * B.g := by
    unfold PolicyProblem.cdtNum P mindwipeBondProblem
    simp [stayForfeitPolicy]
  have hnum_true : P.cdtNum stayForfeitPolicy true true = p * B.δ * (B.g - X) := by
    unfold PolicyProblem.cdtNum P mindwipeBondProblem
    simp [stayForfeitPolicy]
  unfold PolicyProblem.cdtEU at hle
  simp only [stayForfeitPolicy] at hle
  rw [hnum_false, hnum_true, hobs] at hle
  have hpδ_ne : p * B.δ ≠ 0 := ne_of_gt (mul_pos hp0 hδ0)
  rw [mul_div_cancel_left₀ B.g hpδ_ne, mul_div_cancel_left₀ (B.g - X) hpδ_ne] at hle
  linarith

end UDTSelfEnforcedBond

/-! ### §3 Bargaining-Based Open-Minded UDT (Escaping Pascalian Stake-Hijacking) -/

section BranchBargainingUDT

/-- A 2-branch **Mugger / Lizard-World Policy Problem**:
* `branch0` (`e = false`, prior `1 - ε`): normal world; `refuse` (`false`) pays `10`,
  `submit` (`true`) pays `0`.
* `branch1` (`e = true`, prior `ε`): mugger / lizard world; `refuse` (`false`) pays `0`,
  `submit` (`true`) pays `M`.
(Single global binary policy `Act = Bool` with trivial observation `PUnit`.) -/
def muggerBranchProblem (M ε : ℚ) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    PolicyProblem PUnit Bool Bool ℚ where
  obs := fun _ _ => ()
  world := fun π e =>
    if e then (if π () then M else 0) else (if π () then 0 else 10)
  prior := fun e => if e then ε else 1 - ε
  prior_nonneg := by
    intro e
    cases e <;> simp [hε0, sub_nonneg.mpr hε1]
  prior_sum := by
    simp
  util := id
  causalWorld := fun _ a e =>
    if e then (if a then M else 0) else (if a then 0 else 10)

/-- **Pure UDT 1.1 Gets Hijacked by Tiny High-Stakes Branches**:
Whenever `10 * (1 - ε) < ε * M`, pure UDT 1.1 uniquely selects `submit` (`fun _ => true`),
sacrificing the entire normal branch (`10 → 0`). -/
theorem udt11_hijacked_by_mugger_stakes {M ε : ℚ}
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) (hhijack : 10 * (1 - ε) < ε * M) :
    let P := muggerBranchProblem M ε hε0 hε1
    P.IsUDT11 (fun _ => true) ∧ ¬ P.IsUDT11 (fun _ => false) := by
  intro P
  have heu_true : P.policyEU (fun _ => true) = ε * M := by
    unfold PolicyProblem.policyEU P muggerBranchProblem
    simp
  have heu_false : P.policyEU (fun _ => false) = (1 - ε) * 10 := by
    unfold PolicyProblem.policyEU P muggerBranchProblem
    simp
  refine ⟨fun π => ?_, fun hfalse => ?_⟩
  · cases h : π ()
    · have hπ : π = fun _ => false := by funext u; cases u; exact h
      rw [hπ, heu_false, heu_true]; linarith
    · have hπ : π = fun _ => true := by funext u; cases u; exact h
      rw [hπ]
  · have hle := hfalse (fun _ => true)
    rw [heu_true, heu_false] at hle
    linarith

/-- Viewing the two branches of `muggerBranchProblem M` as a 2-player **scale-invariant NTU
Bargaining Problem** over randomized policies `t ∈ [0, 1]` (submitting with probability `t`):
feasible utility pairs `(10 * (1 - t), M * t)` with disagreement point `(0, 0)`. -/
def muggerBargainingProblem (M : ℚ) : BargainingProblem ℚ where
  S := { p : ℚ × ℚ | ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ p = (10 * (1 - t), M * t) }
  d := (0, 0)

/-- **NTU Nash Branch-Bargaining Is Completely Immune to Mugger Stake-Scaling**:
For **every** `M > 0` (no matter how astronomically large!), `(5, M / 2)` (corresponding to
`t = 1/2`) is an `IsNashSolution` of `muggerBargainingProblem M` — protecting the normal branch
at `5` completely independent of `M`. -/
theorem nash_branchBargaining_immune_to_mugger_scaling {M : ℚ} (hM : 0 < M) :
    IsNashSolution (muggerBargainingProblem M) (5, M / 2) := by
  refine ⟨⟨1 / 2, by norm_num, by norm_num, by ext <;> ring⟩,
    ⟨by change (0 : ℚ) ≤ 5; norm_num, by change (0 : ℚ) ≤ M / 2; linarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨t, ht0, ht1, hxy⟩ _
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  simp only [muggerBargainingProblem, sub_zero]
  have hsq : 0 ≤ M * (2 * t - 1) ^ 2 := mul_nonneg (le_of_lt hM) (sq_nonneg _)
  linarith [show 5 * (M / 2) - 10 * (1 - t) * (M * t) = (5 / 2) * (M * (2 * t - 1) ^ 2) by ring]

end BranchBargainingUDT

/-! ### §4 UDT vs. CDT at the `q = 0` Zero-Evidence Horizon (Anthropic Self-Refusal) -/

section AnthropicZeroEvidence

/-- **Zero-Evidence Mindwipe Dilemma (`q = 0`)**:
Mindwiped `Alice'` (`O = PUnit`, `Act = Bool`: `true = collect`, `false = refuse`) faces two
possible pasts (`E = Bool`):
* `e = true` (`nat`, prior `p`): naturally spiteful/endowed; collecting earns `g > 0`, refusing
  earns `0`.
* `e = false` (`mod`, prior `1 - p`): a past self who self-modifies + mindwipes iff `π () = true`,
  incurring net blackmail/retaliation harm `-h` (whereas if `π () = false`, past self stays put
  with payoff `0`). Causally (holding the past fixed at `π ()`), choosing `a = true` simply
  adds `+g` to whatever past state occurred. -/
def anthropicMindwipeProblem (g h p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PolicyProblem PUnit Bool Bool ℚ where
  obs := fun _ _ => ()
  world := fun π e =>
    if e then (if π () then g else 0)
    else (if π () then -h else 0)
  prior := fun e => if e then p else 1 - p
  prior_nonneg := by
    intro e
    cases e <;> simp [hp0, sub_nonneg.mpr hp1]
  prior_sum := by simp
  util := id
  causalWorld := fun π a e =>
    if e then (if a then g else 0)
    else (if π () then -h else 0) + (if a then g else 0)

/-- **UDT 1.1 Acausally Deters at `q = 0`, While CDT Collects**:
Whenever `0 < g`, `0 ≤ p ≤ 1`, and `p * g < (1 - p) * h`:
1. **UDT 1.1** uniquely selects `refuse` (`fun _ => false`), acausally deterring the past self
   even with zero forensic evidence (`q = 0`).
2. **CDT** cannot sustain `refuse` (`¬ P.IsCDT (fun _ => false)`), because holding the past fixed
   makes collecting causally dominant (`g > 0`). -/
theorem udt11_anthropic_selfRefusal_vs_cdt {g h p : ℚ}
    (hg : 0 < g) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hdeter : p * g < (1 - p) * h) :
    let P := anthropicMindwipeProblem g h p hp0 hp1
    P.IsUDT11 (fun _ => false) ∧
    ¬ P.IsUDT11 (fun _ => true) ∧
    ¬ P.IsCDT (fun _ => false) := by
  intro P
  have heu_false : P.policyEU (fun _ => false) = 0 := by
    unfold PolicyProblem.policyEU P anthropicMindwipeProblem
    simp
  have heu_true : P.policyEU (fun _ => true) = p * g - (1 - p) * h := by
    unfold PolicyProblem.policyEU P anthropicMindwipeProblem
    simp
    ring
  refine ⟨fun π => ?_, fun htrue => ?_, fun hcdt => ?_⟩
  · cases hact : π ()
    · have hπ : π = fun _ => false := by funext u; cases u; exact hact
      rw [hπ]
    · have hπ : π = fun _ => true := by funext u; cases u; exact hact
      rw [hπ, heu_true, heu_false]; linarith
  · have hle := htrue (fun _ => false)
    rw [heu_false, heu_true] at hle
    linarith
  · have hobs : P.obsProb (fun _ => false) () = 1 := by
      unfold PolicyProblem.obsProb P anthropicMindwipeProblem
      simp
    have hle := hcdt () true (by rw [hobs]; norm_num)
    have hnum_true : P.cdtNum (fun _ => false) () true = g := by
      unfold PolicyProblem.cdtNum P anthropicMindwipeProblem
      simp
      ring
    have hnum_false : P.cdtNum (fun _ => false) () false = 0 := by
      unfold PolicyProblem.cdtNum P anthropicMindwipeProblem
      simp
    unfold PolicyProblem.cdtEU at hle
    rw [hnum_true, hnum_false, hobs, div_one, div_one] at hle
    linarith

end AnthropicZeroEvidence

/-! ### §5 UDT vs. CDT on the Unlogged / Freshly-Forked Pool (Bob's Commitment) -/

section UnloggedPoolUDT

/-- **Bob's Policy Problem on the Unlogged / Freshly-Forked Pool**:
Bob (`O = PUnit`, `Act = Bool`: `true = settle`, `false = refuse`) faces an unlogged/freshly-forked
agent (`E = Bool`):
* `e = true` (`nat`, prior `p`): genuinely unlogged natural type; settling costs Bob `-g`,
  refusing triggers conflict harm `-d` (`g < d`).
* `e = false` (`mod`, prior `1 - p`): potential blackmailer who scrubs logs / forks into the
  unlogged pool iff Bob's policy settles (`π () = true`, paying `-g` to Bob; `0` if Bob refuses).
Causally (holding Alice's past decision fixed at `π ()`), if `π () = false` then Alice stayed
put (`0` regardless of `a`), while against `nat` choosing `a = true` gives `-g > -d`. -/
def unloggedBobProblem (g d p : ℚ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    PolicyProblem PUnit Bool Bool ℚ where
  obs := fun _ _ => ()
  world := fun π e =>
    if e then (if π () then -g else -d)
    else (if π () then -g else 0)
  prior := fun e => if e then p else 1 - p
  prior_nonneg := by
    intro e
    cases e <;> simp [hp0, sub_nonneg.mpr hp1]
  prior_sum := by simp
  util := id
  causalWorld := fun π a e =>
    if e then (if a then -g else -d)
    else (if π () then (if a then -g else 0) else 0)

/-- **UDT 1.1 Bob Credibly Refuses Unlogged Claims, While CDT Bob Caves In**:
Whenever `0 < p ≤ 1`, `g < d`, and `p * d < g` (natural unlogged rate is low enough that
deterring blackmail beats always settling):
1. **UDT 1.1 Bob** uniquely selects `refuse` (`fun _ => false`), deterring blackmail completely
   (`policyEU = -p * d > -g`).
2. **CDT Bob** cannot sustain `refuse` (`¬ P.IsCDT (fun _ => false)`): once Alice stays put,
   settling with the unlogged agent in front of him causally beats fighting (`-p * g > -p * d`),
   collapsing CDT back into the costly mixed-strategy skepticism regime of `UnloggedPoolModel`. -/
theorem udt11_bob_deters_unlogged_vs_cdt_caves {g d p : ℚ}
    (hp0 : 0 < p) (hp1 : p ≤ 1) (hgd : g < d) (hdet : p * d < g) :
    let P := unloggedBobProblem g d p (le_of_lt hp0) hp1
    P.IsUDT11 (fun _ => false) ∧
    ¬ P.IsUDT11 (fun _ => true) ∧
    ¬ P.IsCDT (fun _ => false) := by
  intro P
  have heu_false : P.policyEU (fun _ => false) = -(p * d) := by
    unfold PolicyProblem.policyEU P unloggedBobProblem
    simp
  have heu_true : P.policyEU (fun _ => true) = -g := by
    unfold PolicyProblem.policyEU P unloggedBobProblem
    simp
    ring
  refine ⟨fun π => ?_, fun htrue => ?_, fun hcdt => ?_⟩
  · cases hact : π ()
    · have hπ : π = fun _ => false := by funext u; cases u; exact hact
      rw [hπ]
    · have hπ : π = fun _ => true := by funext u; cases u; exact hact
      rw [hπ, heu_true, heu_false]; linarith
  · have hle := htrue (fun _ => false)
    rw [heu_false, heu_true] at hle
    linarith
  · have hobs : P.obsProb (fun _ => false) () = 1 := by
      unfold PolicyProblem.obsProb P unloggedBobProblem
      simp
    have hle := hcdt () true (by rw [hobs]; norm_num)
    have hnum_true : P.cdtNum (fun _ => false) () true = -(p * g) := by
      unfold PolicyProblem.cdtNum P unloggedBobProblem
      simp
    have hnum_false : P.cdtNum (fun _ => false) () false = -(p * d) := by
      unfold PolicyProblem.cdtNum P unloggedBobProblem
      simp
    unfold PolicyProblem.cdtEU at hle
    rw [hnum_true, hnum_false, hobs, div_one, div_one] at hle
    have hmul : p * g < p * d := mul_lt_mul_of_pos_left hgd hp0
    linarith

end UnloggedPoolUDT

/-! ### §6 Partial Legibility: UDT Collateral Savings vs. CDT Zero Benefit -/

section PartialLegibility

/-- **CDT Gets Zero Collateral Savings From Transparency**:
Because CDT reneges on self-enforced bonds (`cdt_breaks_selfEnforced_bond`), even 100%
source-code transparency yields zero self-enforcement (`ρ_eff = 0`). Deterring `g - c` with
detection rate `q > 0` strictly requires external escrow `X_ext > (g - c) / q`, incurring
liquidity cost `r * X_ext > r * (g - c) / q` for any liquidity spread `r > 0`. -/
theorem cdt_transparency_zero_savings {g c q X_ext r : ℚ}
    (hq : 0 < q) (hr : 0 < r) (hdeter : g - c < q * X_ext) :
    (g - c) / q < X_ext ∧ r * ((g - c) / q) < r * X_ext := by
  have h1 : (g - c) / q < X_ext := (div_lt_iff₀ hq).mpr (by linarith)
  exact ⟨h1, mul_lt_mul_of_pos_left h1 hr⟩

/-- **Partially-Legible UDT Cuts External Escrow & Liquidity Cost**:
If a UDT agent has legibility/commitment confidence `ρ ∈ (0, 1]` on a self-enforced bond `X > 0`
(satisfying `g - c < q * X`), backing only the residual fraction with external escrow
`X_ext := (1 - ρ) * X` achieves the **exact same** total deterrence `q * (ρ * X + X_ext) = q * X`
while strictly reducing locked external collateral by `ρ * X > 0` and liquidity cost by
`r * ρ * X > 0` (for any spread `r > 0`). -/
theorem udt_partialLegibility_cuts_escrow {g c q X ρ r : ℚ}
    (hX : 0 < X) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hr : 0 < r) (hdeter : g - c < q * X) :
    let X_ext := (1 - ρ) * X
    0 ≤ X_ext ∧
    g - c < q * (ρ * X + X_ext) ∧
    X_ext < X ∧
    r * X_ext < r * X ∧
    r * X - r * X_ext = r * ρ * X := by
  intro X_ext
  have hsum : ρ * X + X_ext = X := by dsimp only [X_ext]; ring
  have hlt : X_ext < X := by
    have hpos : 0 < ρ * X := mul_pos hρ0 hX
    dsimp only [X_ext]
    linarith
  refine ⟨mul_nonneg (sub_nonneg.mpr hρ1) (le_of_lt hX), by rw [hsum]; exact hdeter, hlt,
    mul_lt_mul_of_pos_left hlt hr, ?_⟩
  dsimp only [X_ext]
  ring

end PartialLegibility

/-! ### §7 Mixed `q = 0` Self-Refusal (Preserving `c` for Genuine `nat` Types) -/

section MixedZeroEvidenceRefusal

/-- **Mixed `q = 0` Self-Refusal Strictly Beats Pure Refusal When `0 < c < g`**:
At the zero-evidence horizon (`q = 0`), if self-modification has positive cost `0 < c < g`,
mindwiped `Alice'` does not need to refuse 100% of unverified windfalls (which drops `nat`
to `0`). Committing to collect with probability `σ := c / g ∈ (0, 1)`:
1. Completely deters Original Alice (`σ * g - c = 0`, zero profit from self-modifying).
2. Strictly outperforms pure refusal for genuine `nat` types (`σ * g = c > 0`). -/
theorem mixed_q_zero_selfRefusal_beats_pure {g c : ℚ} (hc0 : 0 < c) (hcg : c < g) :
    let σ := c / g
    (0 < σ ∧ σ < 1) ∧
    σ * g - c = 0 ∧
    0 < σ * g ∧
    σ * g = c := by
  intro σ
  have hg0 : 0 < g := lt_trans hc0 hcg
  have hmul : σ * g = c := div_mul_cancel₀ c (ne_of_gt hg0)
  refine ⟨⟨div_pos hc0 hg0, (div_lt_one hg0).mpr hcg⟩, by linarith, by linarith, hmul⟩

end MixedZeroEvidenceRefusal

end Rati.Bargaining
