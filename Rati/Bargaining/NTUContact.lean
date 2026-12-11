/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Axiomatic
import Rati.Math.FinExtrema

/-!
# Non-Transferable Utility (NTU) Contact-Time Invariance & Derived-Disagreement Nash

`ContactTime.lean` → `TwoSidedCarried.lean` developed contact-time invariance and derived
go-it-alone floors under **Transferable Utility (TU)**, where side-payments reimburse sunk costs
1-for-1. This module lifts contact-time invariance to **Non-Transferable Utility (NTU)** — where
agents cannot transfer cash 1-for-1 (covering non-monetary bargaining and cross-branch UDT
decisions where dollars cannot move across branches) and must instead negotiate along a feasible
utility frontier `S s₁ s₂ ⊆ R × R` — completely `ℝ`-free over any ordered field `R`.

## Main Results

1. **§1 NTU Pre-Contact Stages, Derived Disagreement, & Exact Supportability (`NTUPreContact`)**:
   * `NTUPreContact S₁ S₂ R`: stage-0 sunk costs `c₁, c₂`, continuation feasible sets
     `S : S₁ → S₂ → Set (R × R)`, and continuation security floors `f₁, f₂`.
   * Derived go-it-alone disagreement point `goAlone₁ t₂`, `goAlone₂ t₁`.
   * **`ntuSupports_iff`**: when each continuation feasible set contains a floor-achieving point,
     a net payoff `w ∈ netS t₁ t₂` is supported as a stage-0 Nash equilibrium by a feasible,
     secure NTU late rule **iff** `goAlone₁ t₂ ≤ w.1 ∧ goAlone₂ t₁ ≤ w.2`.
   * **`ntu_destructive_earns_nothing`**: acquired destructive capabilities (`c > 0`, no
     continuation payoff `> c` for Player 1) earn `0` in every feasible, secure NTU equilibrium.

2. **§2 Derived-Disagreement NTU Nash: Scale-Invariance & Convex-Frontier Merlin**:
   * **`ntuNash_scale_invariant`**: rescaling Player 2's utility by any `λ > 0` (e.g. Pascalian
     stake-inflation `M → ∞`) leaves Player 1's NTU Nash payoff identically invariant.
   * **`ntuMerlin_derivedNash_invests`**: when Merlin pays effort `0 < c < v₁` to unlock a convex
     NTU tradeoff frontier `{(v₁(1 - t), v₂ t) | t ∈ [0, 1]}`, history-aware NTU Nash anchored at
     the derived disagreement `(0, 0)` uniquely yields `((v₁ - c)/2, v₂(v₁ - c)/(2 v₁))` —
     strictly incentivizing investment for **all** `0 < c < v₁`, completely invariant to `v₂`,
     and supported by a feasible, secure NTU late rule.

3. **§3 Where NTU Creaks (Two Sharp Boundaries vs. TU)**:
   * **Pure-Benefactor Wall (`ntu_pureMerlin_unsupportable`)**: if a door *only* benefits Arthur
     (`∀ p ∈ S true, p.1 ≤ 0`) with no side-payments or tradeoff frontier, **no** feasible,
     secure NTU late rule can support building it at any cost `c > 0`.
   * **History-Blind NTU Nash Under-Investment (`ntu_historyBlind_nash_underinvests`)**: even on
     the convex frontier `{(v₁(1 - t), v₂ t)}`, a history-blind NTU Nash rule (solving on
     `S true` ignoring `c`) gives Merlin `v₁ / 2 - c < 0` whenever `v₁ / 2 < c < v₁`,
     reproducing the exact NTU analogue of sunk-cost blindness!
-/

namespace Rati.Bargaining

open Rati.Math

section NTUCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 NTU Pre-Contact Stages, Derived Disagreement, & Exact Supportability -/

/-- A 2-player **NTU Pre-Contact** stage:
* `c₁, c₂`: stage-0 sunk costs in each player's own utility units;
* `S s₁ s₂ ⊆ R × R`: feasible continuation utility pairs after `(s₁, s₂)` (no 1:1 cash transfers);
* `f₁, f₂`: continuation security floor (e.g. pure/mixed maximin or IESDS floor). -/
structure NTUPreContact (S₁ S₂ R : Type*) where
  c₁ : S₁ → R
  c₂ : S₂ → R
  S : S₁ → S₂ → Set (R × R)
  f₁ : S₁ → S₂ → R
  f₂ : S₁ → S₂ → R

/-- An NTU late rule selects a continuation payoff pair `(x, y)` for every stage history. -/
abbrev NTULateRule (S₁ S₂ R : Type*) := S₁ → S₂ → R × R

namespace NTUPreContact

variable {S₁ S₂ : Type*}

/-- Net feasible utility set achievable from stage profile `(s₁, s₂)` after subtracting sunk
costs `(c₁ s₁, c₂ s₂)`. -/
def netS (P : NTUPreContact S₁ S₂ R) (s₁ : S₁) (s₂ : S₂) : Set (R × R) :=
  { p | (p.1 + P.c₁ s₁, p.2 + P.c₂ s₂) ∈ P.S s₁ s₂ }

/-- Net payoffs under NTU late rule `L`. -/
def net₁ (P : NTUPreContact S₁ S₂ R) (L : NTULateRule S₁ S₂ R) (s₁ : S₁) (s₂ : S₂) : R :=
  (L s₁ s₂).1 - P.c₁ s₁

def net₂ (P : NTUPreContact S₁ S₂ R) (L : NTULateRule S₁ S₂ R) (s₁ : S₁) (s₂ : S₂) : R :=
  (L s₁ s₂).2 - P.c₂ s₂

/-- Feasibility of an NTU late rule: `L s₁ s₂ ∈ S s₁ s₂` at every history. -/
def IsFeasible (P : NTUPreContact S₁ S₂ R) (L : NTULateRule S₁ S₂ R) : Prop :=
  ∀ s₁ s₂, L s₁ s₂ ∈ P.S s₁ s₂

/-- Security of an NTU late rule: each player gets at least their continuation floor. -/
def IsSecure (P : NTUPreContact S₁ S₂ R) (L : NTULateRule S₁ S₂ R) : Prop :=
  ∀ s₁ s₂, P.f₁ s₁ s₂ ≤ (L s₁ s₂).1 ∧ P.f₂ s₁ s₂ ≤ (L s₁ s₂).2

/-- Stage-0 Nash equilibrium anticipating NTU late rule `L`. -/
def IsStageNash (P : NTUPreContact S₁ S₂ R) (L : NTULateRule S₁ S₂ R) (t₁ : S₁) (t₂ : S₂) : Prop :=
  (∀ s₁, P.net₁ L s₁ t₂ ≤ P.net₁ L t₁ t₂) ∧
  (∀ s₂, P.net₂ L t₁ s₂ ≤ P.net₂ L t₁ t₂)

/-- Derived go-it-alone disagreement values relative to `(t₁, t₂)`. -/
def goAlone₁ [Fintype S₁] [Nonempty S₁] (P : NTUPreContact S₁ S₂ R) (t₂ : S₂) : R :=
  finMax fun s₁ : S₁ => P.f₁ s₁ t₂ - P.c₁ s₁

def goAlone₂ [Fintype S₂] [Nonempty S₂] (P : NTUPreContact S₁ S₂ R) (t₁ : S₁) : R :=
  finMax fun s₂ : S₂ => P.f₂ t₁ s₂ - P.c₂ s₂

/-- Every continuation feasible set contains its floor point `(f₁ s₁ s₂, f₂ s₁ s₂)`. -/
def FloorsFeasible (P : NTUPreContact S₁ S₂ R) : Prop :=
  ∀ s₁ s₂, (P.f₁ s₁ s₂, P.f₂ s₁ s₂) ∈ P.S s₁ s₂

/-- **Exact NTU Supportability Characterization (`↔`)**:
Assume `P.FloorsFeasible`. Then a net payoff `w ∈ P.netS t₁ t₂` is supported at stage profile
`(t₁, t₂)` by some feasible, secure NTU late rule `L` **if and only if** `w` dominates the
derived go-it-alone disagreement point: `P.goAlone₁ t₂ ≤ w.1 ∧ P.goAlone₂ t₁ ≤ w.2`. -/
theorem ntuSupports_iff [Fintype S₁] [Nonempty S₁] [Fintype S₂] [Nonempty S₂]
    (P : NTUPreContact S₁ S₂ R) (hff : P.FloorsFeasible)
    (t₁ : S₁) (t₂ : S₂) (w : R × R) (hw : w ∈ P.netS t₁ t₂) :
    (∃ L : NTULateRule S₁ S₂ R,
        P.IsFeasible L ∧ P.IsSecure L ∧ P.IsStageNash L t₁ t₂ ∧
        P.net₁ L t₁ t₂ = w.1 ∧ P.net₂ L t₁ t₂ = w.2) ↔
      P.goAlone₁ t₂ ≤ w.1 ∧ P.goAlone₂ t₁ ≤ w.2 := by
  classical
  constructor
  · rintro ⟨L, _, hsec, hnash, hw1, hw2⟩
    constructor
    · unfold goAlone₁
      rw [finMax_le_iff]
      intro s₁
      have h1 : P.f₁ s₁ t₂ - P.c₁ s₁ ≤ P.net₁ L s₁ t₂ := by
        unfold net₁
        linarith [(hsec s₁ t₂).1]
      linarith [hnash.1 s₁]
    · unfold goAlone₂
      rw [finMax_le_iff]
      intro s₂
      have h2 : P.f₂ t₁ s₂ - P.c₂ s₂ ≤ P.net₂ L t₁ s₂ := by
        unfold net₂
        linarith [(hsec t₁ s₂).2]
      linarith [hnash.2 s₂]
  · rintro ⟨hg1, hg2⟩
    let L : NTULateRule S₁ S₂ R := fun s₁ s₂ =>
      if s₁ = t₁ ∧ s₂ = t₂ then (w.1 + P.c₁ t₁, w.2 + P.c₂ t₂)
      else (P.f₁ s₁ s₂, P.f₂ s₁ s₂)
    refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
    · intro s₁ s₂
      dsimp only [L]
      split_ifs with h
      · rcases h with ⟨h1, h2⟩; subst h1; subst h2; exact hw
      · exact hff s₁ s₂
    · intro s₁ s₂
      dsimp only [L]
      split_ifs with h
      · rcases h with ⟨h1, h2⟩; subst h1; subst h2
        have h1 : P.f₁ s₁ s₂ - P.c₁ s₁ ≤ P.goAlone₁ s₂ :=
          le_finMax (fun s => P.f₁ s s₂ - P.c₁ s) s₁
        have h2 : P.f₂ s₁ s₂ - P.c₂ s₂ ≤ P.goAlone₂ s₁ :=
          le_finMax (fun s => P.f₂ s₁ s - P.c₂ s) s₂
        exact ⟨by linarith, by linarith⟩
      · exact ⟨le_rfl, le_rfl⟩
    · constructor
      · intro s₁
        unfold net₁
        dsimp only [L]
        by_cases hs : s₁ = t₁
        · subst hs; simp
        · simp only [hs, false_and, ↓reduceIte, and_self, add_sub_cancel_right]
          have hle : P.f₁ s₁ t₂ - P.c₁ s₁ ≤ P.goAlone₁ t₂ :=
            le_finMax (fun s => P.f₁ s t₂ - P.c₁ s) s₁
          linarith
      · intro s₂
        unfold net₂
        dsimp only [L]
        by_cases hs : s₂ = t₂
        · subst hs; simp
        · simp only [hs, and_false, ↓reduceIte, and_self, add_sub_cancel_right]
          have hle : P.f₂ t₁ s₂ - P.c₂ s₂ ≤ P.goAlone₂ t₁ :=
            le_finMax (fun s => P.f₂ t₁ s - P.c₂ s) s₂
          linarith
    · unfold net₁; simp [L]
    · unfold net₂; simp [L]

/-- **NTU Derived Threat-Resistance**:
If Player 1 chooses `false` (no weapon, `c₁ false = 0`, `S false () = {(0, 0)}`) vs. `true`
(acquired weapon at cost `c > 0`, where every continuation payoff for Player 1 is `≤ 0`), then
under **every** feasible, secure NTU late rule `L`:
1. Acquiring (`true`) strictly yields negative net payoff (`net₁ L true () < 0`).
2. `false` is the unique stage-0 equilibrium, yielding `(0, 0)` (zero extortion!). -/
theorem ntu_destructive_earns_nothing {c : R} (hc : 0 < c)
    (S_true : Set (R × R)) (hnonpos : ∀ p ∈ S_true, p.1 ≤ 0) (f1_t f2_t : R)
    (L : NTULateRule Bool PUnit R) :
    let P : NTUPreContact Bool PUnit R :=
      { c₁ := fun b => if b then c else 0
        c₂ := fun _ => 0
        S := fun b _ => if b then S_true else {(0, 0)}
        f₁ := fun b _ => if b then f1_t else 0
        f₂ := fun b _ => if b then f2_t else 0 }
    P.IsFeasible L →
    P.net₁ L true () < P.net₁ L false () ∧
    P.net₁ L false () = 0 ∧ P.net₂ L false () = 0 := by
  intro P hfeas
  have hfalse : L false () = (0, 0) := by
    have hf := hfeas false ()
    simpa [P] using hf
  have htrue : (L true ()).1 ≤ 0 := by
    have ht := hfeas true ()
    exact hnonpos (L true ()) (by simpa [P] using ht)
  unfold net₁ net₂
  simp only [P, ↓reduceIte, Bool.false_eq_true, sub_zero, hfalse]
  exact ⟨by linarith, trivial, trivial⟩

end NTUPreContact

/-! ### §2 Derived-Disagreement NTU Nash: Scale-Invariance & Convex-Frontier Merlin -/

section NTUNashDerived

/-- **Scale-Invariance of NTU Nash Bargaining Against Pascalian Stake-Inflation**:
Rescaling Player 2's utility by any `λ > 0` (`(x, y) ↦ (x, λ * y)`) maps any `IsNashSolution`
`(w₁, w₂)` to `(w₁, λ * w₂)` — leaving Player 1's payoff `w₁` **identically invariant** no matter
how large `λ` grows! -/
theorem ntuNash_scale_invariant (B : BargainingProblem R) {w : R × R} {lam : R}
    (hlam : 0 < lam) (hnash : IsNashSolution B w) :
    IsNashSolution (B.mapAffine 1 0 lam 0) (w.1, lam * w.2) := by
  have h := (nashSolution_affine_invariance (P := B) (p := w)
    (a₁ := 1) (b₁ := 0) (a₂ := lam) (b₂ := 0) (by norm_num) hlam).mpr hnash
  simpa [affineMap] using h

/-- **Convex-Frontier NTU Merlin**:
Merlin (`S₁ = Bool`) pays sunk cost `c` (`0 < c < v₁`) to unlock a convex NTU tradeoff frontier
`S true = {(v₁ * (1 - t), v₂ * t) | 0 ≤ t ≤ 1}` with passive Arthur (`S₂ = PUnit`), while
`S false = {(0, 0)}` and continuation floors are `(0, 0)`. -/
def ntuMerlinPre (v₁ v₂ c : R) : NTUPreContact Bool PUnit R where
  c₁ := fun b => if b then c else 0
  c₂ := fun _ => 0
  S := fun b _ =>
    if b then { p | ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ p = (v₁ * (1 - t), v₂ * t) }
    else {(0, 0)}
  f₁ := fun _ _ => 0
  f₂ := fun _ _ => 0

/-- Net bargaining problem at `t₁ = true` anchored at derived disagreement `(0, 0)`. -/
def ntuMerlinDerivedProblem (v₁ v₂ c : R) : BargainingProblem R where
  S := (ntuMerlinPre v₁ v₂ c).netS true ()
  d := (0, 0)

/-- **History-Aware Derived-Disagreement NTU Nash Solves Convex-Frontier Merlin**:
For any `0 < c < v₁` and `0 < v₂`:
1. The derived go-it-alone disagreement point is `(0, 0)`.
2. The net outcome `w* := ((v₁ - c) / 2, v₂ * (v₁ - c) / (2 * v₁))` is the **exact**
   `IsNashSolution` of `ntuMerlinDerivedProblem v₁ v₂ c` (at lottery weight
   `t* = (v₁ - c) / (2 * v₁)`).
3. Merlin earns `(v₁ - c) / 2 > 0` (strictly incentivizing investment for **all** `0 < c < v₁`,
   completely independent of Arthur's utility scale `v₂`!), and `w*` is supported as a stage-0
   Nash equilibrium by a feasible, secure NTU late rule. -/
theorem ntuMerlin_derivedNash_invests {v₁ v₂ c : R}
    (hc0 : 0 < c) (hcv : c < v₁) (hv₂ : 0 < v₂) :
    let P := ntuMerlinPre v₁ v₂ c
    let w : R × R := ((v₁ - c) / 2, v₂ * (v₁ - c) / (2 * v₁))
    P.goAlone₁ () = 0 ∧
    P.goAlone₂ true = 0 ∧
    IsNashSolution (ntuMerlinDerivedProblem v₁ v₂ c) w ∧
    0 < w.1 ∧
    (∃ L : NTULateRule Bool PUnit R,
      P.IsFeasible L ∧ P.IsSecure L ∧ P.IsStageNash L true () ∧
      P.net₁ L true () = w.1 ∧ P.net₂ L true () = w.2) := by
  intro P w
  have hv₁ : 0 < v₁ := lt_trans hc0 hcv
  have hv₁_ne : v₁ ≠ 0 := ne_of_gt hv₁
  have hga1 : P.goAlone₁ () = 0 := by
    apply le_antisymm
    · unfold NTUPreContact.goAlone₁
      rw [finMax_le_iff]
      intro b
      cases b
      · simp [P, ntuMerlinPre]
      · simp [P, ntuMerlinPre]; linarith
    · have h := le_finMax (fun b : Bool => P.f₁ b () - P.c₁ b) false
      simpa [P, ntuMerlinPre, NTUPreContact.goAlone₁] using h
  have hga2 : P.goAlone₂ true = 0 := by
    unfold NTUPreContact.goAlone₂
    simp only [P, ntuMerlinPre, sub_zero]
    exact finMax_const (0 : R)
  have hw_mem : w ∈ P.netS true () := by
    unfold NTUPreContact.netS P ntuMerlinPre
    simp only [↓reduceIte, add_zero]
    refine ⟨(v₁ - c) / (2 * v₁),
      div_nonneg (by linarith) (by linarith),
      (div_le_one (by linarith)).mpr (by linarith), ?_⟩
    ext
    · dsimp only [w]
      field_simp [hv₁_ne]
      ring
    · dsimp only [w]
      field_simp [hv₁_ne]
  have hw1_pos : 0 < w.1 := by dsimp only [w]; linarith
  have hw2_pos : 0 < w.2 := by
    dsimp only [w]
    exact div_pos (mul_pos hv₂ (sub_pos.mpr hcv)) (by linarith)
  have hnash : IsNashSolution (ntuMerlinDerivedProblem v₁ v₂ c) w := by
    refine ⟨hw_mem, ⟨le_of_lt hw1_pos, le_of_lt hw2_pos⟩, ?_⟩
    rintro ⟨x, y⟩ hmem _
    unfold ntuMerlinDerivedProblem NTUPreContact.netS ntuMerlinPre at hmem
    simp only [Set.mem_ofPred_eq, ↓reduceIte, add_zero] at hmem
    rcases hmem with ⟨t, _, _, hxy⟩
    rcases Prod.mk.inj hxy with ⟨hx, hy⟩
    have hx' : x = v₁ * (1 - t) - c := by linarith
    have hy' : y = v₂ * t := by linarith
    subst hx'; subst hy'
    simp only [ntuMerlinDerivedProblem, sub_zero, w]
    have hdiff :
        (v₁ - c) / 2 * (v₂ * (v₁ - c) / (2 * v₁)) - (v₁ * (1 - t) - c) * (v₂ * t) =
          v₂ * (2 * v₁ * t - (v₁ - c)) ^ 2 / (4 * v₁) := by
      field_simp [hv₁_ne]
      ring
    have hnonneg : 0 ≤ v₂ * (2 * v₁ * t - (v₁ - c)) ^ 2 / (4 * v₁) :=
      div_nonneg (mul_nonneg (le_of_lt hv₂) (sq_nonneg _)) (by linarith)
    linarith
  refine ⟨hga1, hga2, hnash, hw1_pos, ?_⟩
  let L : NTULateRule Bool PUnit R := fun b _ =>
    if b then (w.1 + c, w.2) else (0, 0)
  refine ⟨L, ?_, ?_, ?_, ?_, ?_⟩
  · intro b u
    cases u
    cases b
    · simp [L, P, ntuMerlinPre]
    · simpa [L, P, ntuMerlinPre, NTUPreContact.netS] using hw_mem
  · intro b _
    cases b
    · simp [L, P, ntuMerlinPre]
    · simp only [L, P, ntuMerlinPre, ↓reduceIte]
      exact ⟨by linarith, le_of_lt hw2_pos⟩
  · constructor
    · intro b
      cases b
      · unfold NTUPreContact.net₁; simp only [L, P, ntuMerlinPre, Bool.false_eq_true, ↓reduceIte,
          sub_zero, add_sub_cancel_right]; exact le_of_lt hw1_pos
      · exact le_rfl
    · intro u; cases u; exact le_rfl
  · unfold NTUPreContact.net₁; simp [L, P, ntuMerlinPre]
  · unfold NTUPreContact.net₂; simp [L, P, ntuMerlinPre]

/-! ### §3 Where NTU Creaks: Pure-Benefactor Wall & History-Blind Under-Investment -/

/-- **Pure-Benefactor Wall (Where NTU Creaks vs. TU)**:
If Merlin's door *only* benefits Arthur (`∀ p ∈ S_true, p.1 ≤ 0`) with no side-payments and no
tradeoff frontier, then for any positive build cost `c > 0`, **no** feasible, secure NTU late
rule can support building the door (`t₁ = true`): `net₁ L true () ≤ -c < 0 = net₁ L false ()`. -/
theorem ntu_pureMerlin_unsupportable {c : R} (hc : 0 < c)
    (S_true : Set (R × R)) (hzero1 : ∀ p ∈ S_true, p.1 ≤ 0)
    (L : NTULateRule Bool PUnit R) :
    let P : NTUPreContact Bool PUnit R :=
      { c₁ := fun b => if b then c else 0
        c₂ := fun _ => 0
        S := fun b _ => if b then S_true else {(0, 0)}
        f₁ := fun _ _ => 0
        f₂ := fun _ _ => 0 }
    P.IsFeasible L → ¬ P.IsStageNash L true () := by
  intro P hfeas hnash
  have h1 := (NTUPreContact.ntu_destructive_earns_nothing hc S_true hzero1 0 0 L hfeas).1
  have h2 := hnash.1 false
  simp only [NTUPreContact.net₁, P, ↓reduceIte, Bool.false_eq_true, sub_zero] at h1 h2
  linarith

/-- **History-Blind NTU Nash Under-Investment**:
Even on the convex frontier `{(v₁(1 - t), v₂ t) | t ∈ [0, 1]}`, a history-blind NTU Nash rule
(solving Nash on `S true` with disagreement `(0, 0)`, ignoring Merlin's sunk cost `c`) selects
`(v₁ / 2, v₂ / 2)` gross — giving Merlin `v₁ / 2 - c < 0` net whenever `v₁ / 2 < c < v₁`!
Thus history-blind NTU Nash fails to incentivize socially valuable investments in `(v₁ / 2, v₁)`,
reproducing the exact NTU analogue of sunk-cost blindness. -/
theorem ntu_historyBlind_nash_underinvests {v₁ v₂ c : R}
    (hv₁ : 0 < v₁) (hv₂ : 0 < v₂) (hmid : v₁ / 2 < c) :
    let B_gross : BargainingProblem R :=
      { S := { p | ∃ t : R, 0 ≤ t ∧ t ≤ 1 ∧ p = (v₁ * (1 - t), v₂ * t) }
        d := (0, 0) }
    IsNashSolution B_gross (v₁ / 2, v₂ / 2) ∧
    v₁ / 2 - c < 0 := by
  intro B_gross
  refine ⟨?_, by linarith⟩
  refine ⟨⟨1 / 2, by norm_num, by norm_num, by ext <;> ring⟩,
    ⟨by change (0 : R) ≤ v₁ / 2; linarith, by change (0 : R) ≤ v₂ / 2; linarith⟩, ?_⟩
  rintro ⟨x, y⟩ ⟨t, _, _, hxy⟩ _
  rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
  simp only [B_gross, sub_zero]
  have hdiff :
      (v₁ / 2) * (v₂ / 2) - (v₁ * (1 - t)) * (v₂ * t) =
        v₁ * v₂ * (2 * t - 1) ^ 2 / 4 := by ring
  have hnonneg : 0 ≤ v₁ * v₂ * (2 * t - 1) ^ 2 / 4 :=
    div_nonneg (mul_nonneg (mul_nonneg (le_of_lt hv₁) (le_of_lt hv₂)) (sq_nonneg _)) (by norm_num)
  linarith

end NTUNashDerived

end NTUCore

end Rati.Bargaining
