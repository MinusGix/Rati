/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Rati.Math.FinExtrema
import Rati.Cartesian.InfraBayesian
import Rati.LogicalInduction.Market

/-!
# Multi-Theory Aumann Agreement Atlas (`Rati/LogicalInduction/EpistemicAgreement.lean`)

How does **Aumann's Agreement Theorem ("Agreeing to Disagree is Impossible")** behave across
different epistemic logics, decision theories, and bounded-rationality frameworks?

This module proves a complete, 100% `ℝ`-free classification over `ℚ` (and arbitrary linearly
ordered fields `R`), revealing sharp phase transitions across **seven distinct regimes**:

## Architecture & Main Results

1. **§1 Relational Epistemic Frames, Knowledge Operators, & Common Knowledge**:
   * `poss`, `knows`, `IsSelfEvident`, `IsCommonKnowledge` (Monderer–Samet fixed-point definition),
     and equivalence with iterated alternating knowledge (`commonKnowledge_of_selfEvident`).
   * Finite rational priors (`Prior Ω R`), event mass `Prior.mass`, and conditional probability
     `Prior.condProb`.
   * Modal frame classes: `IsS5` (`T + 4 + 5`), `IsS4` (`T + 4`, **no negative introspection `5`**),
     `IsReflexive` (`T`), and `IsKD45` (`D + 4 + 5`, non-factive belief).

2. **§2 S4 SCC-DAG Agreement, Classical S5 Aumann, & Geanakoplos–Polemarchakis Dialogue**:
   * **`s4_const_posterior_eq_prior`**: On ANY finite **S4** frame (reflexive + transitive, NO
     symmetry / NO Axiom `5`!), if `C` is `R`-closed and `condProb μ E (poss R ω) = q` for every
     `ω ∈ C`, then `μ.mass (C ∩ E) = q * μ.mass C` — proved by strong induction on `|S|` peeling
     off a maximal-reach strongly connected component `K`!
   * **`s4_aumann_agreement`** & **`s5_aumann_agreement`**: Common knowledge of posteriors `q₁, q₂`
     forces **`q₁ = q₂`** not only in S5 partitions, but already in **S4**!
   * **`gp_announcement_convergence`**: Geanakoplos–Polemarchakis ("We Can't Disagree Forever") —
     alternating public announcements of posteriors on finite S5 partitions strictly refine or
     stabilize, terminating in at most `2 * |Ω|^2` rounds at exact agreement (`q₁ = q₂`)!

3. **§3 Exact Modal Boundary Counterexamples (Why `S4 = T + 4` is Tight!)**:
   * **`reflexive_nonS4_disagreement_example`** (Logic **T**, factive knowledge WITHOUT
     transitivity `4`): 3-world uniform frame where Agent 1 has factive non-transitive knowledge
     with constant posterior `1/2`, Agent 2 is S5 uninformed with posterior `1/3`, and `1/2 ≠ 1/3`
     is **common knowledge** everywhere!
   * **`kd45_belief_disagreement_example`** (Logic **KD45**, consistent introspective belief
     WITHOUT factivity `T`): 3-world uniform frame where both agents are `KD45`, yet `1/2 ≠ 0` is
     **common belief** everywhere!
   * **`modal_aumann_sharp_classification`**: Bundles `S4` agreement vs. `T`-non-`4` and `KD45`
     disagreement in one theorem.

4. **§4 Knightian / Credal & Infra-Bayesian Aumann Agreement**:
   * **`credal_aumann_overlap`**: Under S5 partitions and a common credal prior `K`, common
     knowledge of conditional lower/upper intervals `[L₁, U₁]` and `[L₂, U₂]` forces **mandatory
     overlap** (`L₁ ≤ U₂ ∧ L₂ ≤ U₁`), and in fact every `K j`'s common-knowledge posterior lies in
     `[L₁, U₁] ∩ [L₂, U₂]`!
   * **`credal_aumann_strict_disagreement_possible`** (**Dilation Meets Aumann!**): Exact 4-world
     S5 common-credal-prior example where an uninformed Agent 2 has sharp posterior `[1/2, 1/2]`
     while a *more informed* Agent 1 dilates to `[1/4, 3/4]` everywhere — strictly different
     common-knowledge credal intervals (`[1/4, 3/4] ≠ [1/2, 1/2]`) that still overlap!
   * **`infra_aumann_crisp_overlap`** & **`infra_aumann_offset_disjoint_possible`**: Direct bridge
     to `Rati.Cartesian.InfraBayesian.InfraDist` showing crisp probability `InfraDist` obeys
     interval overlap while general affine `sa`-measures (`b ≠ 0`) can strictly separate valuations.

5. **§5 Logical Induction (`LIA`) Aumann: Settled Claims, Undecided Priors, & No-Trade Arbitrage**:
   * **`lia_settled_claim_asymptotic_agreement`**: Two independent Logical Inductors on any
     `WorldStream` must asymptotically agree (`|P₁ n φ - P₂ n φ| < ε` eventually) on every claim
     settled in `W.limit`.
   * **`lia_undecided_permanent_disagreement_possible`**: On an undecided claim (`0` and `1` both
     in `W.limit`), two valid `Set.univ`-unexploitable Logical Inductors can **permanently
     disagree** (`|1/4 - 3/4| = 1/2` forever) because of differing implicit priors!
   * **`lia_cross_market_arbitrage_forces_agreement`** (**Logical Induction No-Trade Theorem**):
     When two Logical Inductors are coupled by cross-market arbitrage traders (betting against each
     other's publicly announced prices), they MUST asymptotically agree (`|P₁ n φ - P₂ n φ| < ε`
     eventually) **even on undecided claims**!
   * **`lia_finite_day_disagreement_possible`**: Before the deductive stream `W.atDay` settles a
     claim at day `D`, two valid `Set.univ`-unexploitable Logical Inductors can have maximal
     finite-day disagreement (`|P₁ n φ - P₂ n φ| = 1` for all `n < D`) before converging!
-/

namespace Rati.LogicalInduction.EpistemicAgreement

open scoped BigOperators
open Rati.Math Rati.Cartesian.InfraBayesian Rati.LogicalInduction

/-! ## §1 Relational Epistemic Frames, Knowledge Operators, & Common Knowledge -/

section EpistemicFrames

variable {Ω : Type*}

/-- Accessibility image (possibility set) of world `ω` under relation `R` as a `Finset Ω`. -/
def poss [Fintype Ω] (R : Ω → Ω → Prop) [DecidableRel R] (ω : Ω) : Finset Ω :=
  Finset.univ.filter (R ω)

@[simp]
theorem mem_poss [Fintype Ω] (R : Ω → Ω → Prop) [DecidableRel R] {ω ω' : Ω} :
    ω' ∈ poss R ω ↔ R ω ω' := by
  simp [poss]

/-- Modal knowledge operator `K_R E`: `E` holds at every world accessible from `ω`. -/
def knows (R : Ω → Ω → Prop) (E : Set Ω) (ω : Ω) : Prop :=
  ∀ ω', R ω ω' → ω' ∈ E

/-- Event `C` is **self-evident** (or `R`-closed) for agent `R` if `C ⊆ K_R C`. -/
def IsSelfEvident (R : Ω → Ω → Prop) (C : Set Ω) : Prop :=
  ∀ ω ∈ C, ∀ ω', R ω ω' → ω' ∈ C

/-- `Finset` version of `R`-closure (`IsSelfEvident`). -/
def IsRClosed (R : Ω → Ω → Prop) (C : Finset Ω) : Prop :=
  ∀ ω ∈ C, ∀ ω', R ω ω' → ω' ∈ C

/-- **Common Knowledge** of event `E` at world `ω` for two agents `(R₁, R₂)` (Aumann /
Monderer–Samet fixed-point characterization): there exists a public/self-evident event `C`
containing `ω`, closed under both `R₁` and `R₂`, inside `E`. -/
def IsCommonKnowledge (R₁ R₂ : Ω → Ω → Prop) (E : Set Ω) (ω : Ω) : Prop :=
  ∃ C : Set Ω, ω ∈ C ∧ IsSelfEvident R₁ C ∧ IsSelfEvident R₂ C ∧ C ⊆ E

/-- Common knowledge implies every finite alternating reachability chain stays inside `E`. -/
theorem commonKnowledge_implies_reflTransGen {R₁ R₂ : Ω → Ω → Prop} {E : Set Ω} {ω : Ω}
    (hck : IsCommonKnowledge R₁ R₂ E ω) :
    ∀ ω', Relation.ReflTransGen (fun a b => R₁ a b ∨ R₂ a b) ω ω' → ω' ∈ E := by
  rcases hck with ⟨C, hω, h1, h2, hCE⟩
  intro ω' hreach
  suffices ω' ∈ C from hCE this
  induction hreach with
  | refl => exact hω
  | tail _ hstep ih =>
    rcases hstep with hr1 | hr2
    · exact h1 _ ih _ hr1
    · exact h2 _ ih _ hr2

/-- Conversely, holding across all reachable worlds via `ReflTransGen (R₁ ∪ R₂)` gives
`IsCommonKnowledge`! -/
theorem commonKnowledge_iff_reflTransGen (R₁ R₂ : Ω → Ω → Prop) (E : Set Ω) (ω : Ω) :
    IsCommonKnowledge R₁ R₂ E ω ↔
      ∀ ω', Relation.ReflTransGen (fun a b => R₁ a b ∨ R₂ a b) ω ω' → ω' ∈ E := by
  constructor
  · exact commonKnowledge_implies_reflTransGen
  · intro h
    refine ⟨{ω' | Relation.ReflTransGen (fun a b => R₁ a b ∨ R₂ a b) ω ω'},
      Relation.ReflTransGen.refl, ?_, ?_, h⟩
    · intro a ha b hab
      exact Relation.ReflTransGen.tail ha (Or.inl hab)
    · intro a ha b hab
      exact Relation.ReflTransGen.tail ha (Or.inr hab)

/-- Standard modal frame properties. -/
def IsReflexive (R : Ω → Ω → Prop) : Prop := ∀ ω, R ω ω
def IsTransitive (R : Ω → Ω → Prop) : Prop := ∀ a b c, R a b → R b c → R a c
def IsSymmetric (R : Ω → Ω → Prop) : Prop := ∀ a b, R a b → R b a
def IsSerial (R : Ω → Ω → Prop) : Prop := ∀ ω, ∃ ω', R ω ω'
def IsEuclidean (R : Ω → Ω → Prop) : Prop := ∀ a b c, R a b → R a c → R b c

/-- **S4** epistemic logic (`T + 4`): factive, positively introspective knowledge
(NO Axiom `5`!). -/
def IsS4 (R : Ω → Ω → Prop) : Prop := IsReflexive R ∧ IsTransitive R

/-- **S5** epistemic logic (`T + 4 + 5`): partitional knowledge (equivalence relation). -/
def IsS5 (R : Ω → Ω → Prop) : Prop := IsReflexive R ∧ IsTransitive R ∧ IsSymmetric R

/-- **KD45** doxastic logic (`D + 4 + 5`): consistent, fully introspective belief (NO factivity
`T`!). -/
def IsKD45 (R : Ω → Ω → Prop) : Prop := IsSerial R ∧ IsTransitive R ∧ IsEuclidean R

theorem IsS5.toS4 {R : Ω → Ω → Prop} (h : IsS5 R) : IsS4 R := ⟨h.1, h.2.1⟩

/-- A finite probability prior over `Ω` valued in an ordered field `R`. -/
structure Prior (Ω R : Type*) [Fintype Ω] [Field R] [LinearOrder R] [IsStrictOrderedRing R] where
  p : Ω → R
  nonneg : ∀ ω, 0 ≤ p ω
  sum_one : ∑ ω : Ω, p ω = 1

namespace Prior

variable {Ω R : Type*} [Fintype Ω] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Probability mass of a finite set of worlds `S`. -/
def mass (μ : Prior Ω R) (S : Finset Ω) : R :=
  ∑ ω ∈ S, μ.p ω

theorem mass_nonneg (μ : Prior Ω R) (S : Finset Ω) : 0 ≤ μ.mass S :=
  Finset.sum_nonneg fun ω _ => μ.nonneg ω

theorem mass_empty (μ : Prior Ω R) : μ.mass ∅ = 0 := by
  simp [mass]

theorem mass_univ (μ : Prior Ω R) : μ.mass Finset.univ = 1 :=
  μ.sum_one

theorem mass_union_disjoint [DecidableEq Ω] (μ : Prior Ω R) {A B : Finset Ω} (h : Disjoint A B) :
    μ.mass (A ∪ B) = μ.mass A + μ.mass B :=
  Finset.sum_union h

theorem mass_sdiff [DecidableEq Ω] (μ : Prior Ω R) {A B : Finset Ω} (h : B ⊆ A) :
    μ.mass (A \ B) + μ.mass B = μ.mass A := by
  rw [← mass_union_disjoint μ disjoint_sdiff_self_left, Finset.sdiff_union_of_subset h]

/-- Conditional probability `μ(E | S) = μ(S ∩ E) / μ(S)` (returns `0` if `μ(S) = 0`). -/
def condProb [DecidableEq Ω] (μ : Prior Ω R) (E S : Finset Ω) : R :=
  μ.mass (S ∩ E) / μ.mass S

theorem mass_inter_eq_mul [DecidableEq Ω] (μ : Prior Ω R) (E S : Finset Ω)
    (hpos : 0 < μ.mass S) :
    μ.mass (S ∩ E) = μ.condProb E S * μ.mass S := by
  unfold condProb
  have hne : μ.mass S ≠ 0 := ne_of_gt hpos
  field_simp [hne]

theorem condProb_eq_iff [DecidableEq Ω] (μ : Prior Ω R) (E S : Finset Ω) {q : R}
    (hpos : 0 < μ.mass S) :
    μ.condProb E S = q ↔ μ.mass (S ∩ E) = q * μ.mass S := by
  unfold condProb
  have hne : μ.mass S ≠ 0 := ne_of_gt hpos
  constructor
  · intro h; rw [← h]; field_simp [hne]
  · intro h; rw [h]; field_simp [hne]

theorem condProb_le_iff [DecidableEq Ω] (μ : Prior Ω R) (E S : Finset Ω) {q : R}
    (hpos : 0 < μ.mass S) :
    μ.condProb E S ≤ q ↔ μ.mass (S ∩ E) ≤ q * μ.mass S := by
  unfold condProb
  exact div_le_iff₀ hpos

theorem le_condProb_iff [DecidableEq Ω] (μ : Prior Ω R) (E S : Finset Ω) {q : R}
    (hpos : 0 < μ.mass S) :
    q ≤ μ.condProb E S ↔ q * μ.mass S ≤ μ.mass (S ∩ E) := by
  unfold condProb
  exact le_div_iff₀ hpos

/-- Uniform prior over a nonempty finite state space `Ω`. -/
def uniform [Nonempty Ω] : Prior Ω R where
  p _ := (1 : R) / (Fintype.card Ω : R)
  nonneg _ := by
    have hpos : (0 : R) < (Fintype.card Ω : R) := by
      exact_mod_cast Fintype.card_pos (α := Ω)
    positivity
  sum_one := by
    have hpos : (0 : R) < (Fintype.card Ω : R) := by
      exact_mod_cast Fintype.card_pos (α := Ω)
    have hne : (Fintype.card Ω : R) ≠ 0 := ne_of_gt hpos
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]

end Prior

end EpistemicFrames

/-! ## §2 S4 SCC-DAG Agreement, Classical S5 Aumann, & Geanakoplos–Polemarchakis Dialogue -/

section S4AndS5Aumann

variable {Ω R : Type*} [Fintype Ω] [DecidableEq Ω]
  [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **FLAGSHIP S4 POSTERIOR INVARIANCE (`s4_const_posterior_eq_prior`)**:
Let `Rel` be ANY finite **S4** relation (reflexive + transitive — **NO negative introspection
Axiom `5`!**). If `C : Finset Ω` is `Rel`-closed and at every `ω ∈ C` we have
`μ.mass (poss Rel ω ∩ E) = q * μ.mass (poss Rel ω)`, then **`μ.mass (C ∩ E) = q * μ.mass C`**!

*Proof*: Strong induction on `|S|` for all `Rel`-closed `S ⊆ C`: pick `ω ∈ S` maximizing
`|(poss Rel ω)|`, peel off its strongly connected component `K = {u ∈ S | Rel ω u ∧ Rel u ω}`,
apply the induction hypothesis to both `poss Rel ω \ K` and `S \ K`, and combine! -/
theorem s4_const_posterior_eq_prior (μ : Prior Ω R) (Rel : Ω → Ω → Prop) [DecidableRel Rel]
    (hS4 : IsS4 Rel) (E C : Finset Ω) (hC : IsRClosed Rel C) (q : R)
    (hconst : ∀ ω ∈ C, μ.mass (poss Rel ω ∩ E) = q * μ.mass (poss Rel ω)) :
    μ.mass (C ∩ E) = q * μ.mass C := by
  have hstrong : ∀ n : ℕ, ∀ S : Finset Ω, S.card ≤ n → S ⊆ C → IsRClosed Rel S →
      μ.mass (S ∩ E) = q * μ.mass S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS
      simp [Prior.mass_empty]
    | succ n ih =>
      intro S hcard hSC hSclosed
      by_cases hne : S.Nonempty
      · -- Pick `ω ∈ S` maximizing `(poss Rel ω).card`!
        obtain ⟨ω, hωS, hωmax⟩ := Finset.exists_max_image S (fun u => (poss Rel u).card) hne
        let P : Finset Ω := poss Rel ω
        let K : Finset Ω := S.filter (fun u => Rel ω u ∧ Rel u ω)
        have hPsubS : P ⊆ S := fun u hu => hSclosed ω hωS u ((mem_poss Rel).mp hu)
        have hKsubP : K ⊆ P := fun u hu => (mem_poss Rel).mpr (Finset.mem_filter.mp hu).2.1
        have hKsubS : K ⊆ S := Finset.filter_subset _ S
        have hωK : ω ∈ K := Finset.mem_filter.mpr ⟨hωS, hS4.1 ω, hS4.1 ω⟩
        -- 1. `P \ K` is `Rel`-closed and strictly smaller than `S` (since `ω ∈ K ⊆ P ⊆ S`):
        have hPK_closed : IsRClosed Rel (P \ K) := by
          intro u hu v huv
          have huP : u ∈ P := (Finset.mem_sdiff.mp hu).1
          have huK : u ∉ K := (Finset.mem_sdiff.mp hu).2
          have hωu : Rel ω u := (mem_poss Rel).mp huP
          have hωv : Rel ω v := hS4.2 ω u v hωu huv
          refine Finset.mem_sdiff.mpr ⟨(mem_poss Rel).mpr hωv, fun hvK => huK ?_⟩
          have hvω : Rel v ω := (Finset.mem_filter.mp hvK).2.2
          exact Finset.mem_filter.mpr ⟨hPsubS huP, hωu, hS4.2 u v ω huv hvω⟩
        have hPK_card : (P \ K).card ≤ n := by
          have hlt : (P \ K).card < P.card :=
            Finset.card_lt_card (Finset.sdiff_ssubset hKsubP ⟨ω, hωK⟩)
          have hle : P.card ≤ S.card := Finset.card_le_card hPsubS
          omega
        have hPK_eq : μ.mass ((P \ K) ∩ E) = q * μ.mass (P \ K) :=
          ih (P \ K) hPK_card (Finset.Subset.trans Finset.sdiff_subset
            (Finset.Subset.trans hPsubS hSC)) hPK_closed
        -- Subtract `P \ K` from `P` to get `μ.mass (K ∩ E) = q * μ.mass K`!
        have hP_eq : μ.mass (P ∩ E) = q * μ.mass P := hconst ω (hSC hωS)
        have hP_split : μ.mass (P \ K) + μ.mass K = μ.mass P := μ.mass_sdiff hKsubP
        have hPE_split : μ.mass ((P \ K) ∩ E) + μ.mass (K ∩ E) = μ.mass (P ∩ E) := by
          have hsub : K ∩ E ⊆ P ∩ E := Finset.inter_subset_inter_right hKsubP
          have hsd : (P ∩ E) \ (K ∩ E) = (P \ K) ∩ E := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [← hsd]
          exact μ.mass_sdiff hsub
        have hK_eq : μ.mass (K ∩ E) = q * μ.mass K := by
          rw [← hP_split, mul_add] at hP_eq
          linarith
        -- 2. `S \ K` is `Rel`-closed (by maximality of `|(poss Rel ω)|`!) and strictly smaller:
        have hSK_closed : IsRClosed Rel (S \ K) := by
          intro u hu v huv
          have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
          have huK : u ∉ K := (Finset.mem_sdiff.mp hu).2
          have hvS : v ∈ S := hSclosed u huS v huv
          refine Finset.mem_sdiff.mpr ⟨hvS, fun hvK => huK ?_⟩
          have hvω : Rel v ω := (Finset.mem_filter.mp hvK).2.2
          have huω : Rel u ω := hS4.2 u v ω huv hvω
          have hPsubPu : poss Rel ω ⊆ poss Rel u := fun z hz =>
            (mem_poss Rel).mpr (hS4.2 u ω z huω ((mem_poss Rel).mp hz))
          have hcard_eq : (poss Rel ω).card = (poss Rel u).card :=
            le_antisymm (Finset.card_le_card hPsubPu) (hωmax u huS)
          have hPeqPu : poss Rel ω = poss Rel u :=
            Finset.eq_of_subset_of_card_le hPsubPu (le_of_eq hcard_eq.symm)
          have huP : u ∈ poss Rel ω := by
            rw [hPeqPu]; exact (mem_poss Rel).mpr (hS4.1 u)
          exact Finset.mem_filter.mpr ⟨huS, (mem_poss Rel).mp huP, huω⟩
        have hSK_card : (S \ K).card ≤ n := by
          have hlt : (S \ K).card < S.card :=
            Finset.card_lt_card (Finset.sdiff_ssubset hKsubS ⟨ω, hωK⟩)
          omega
        have hSK_eq : μ.mass ((S \ K) ∩ E) = q * μ.mass (S \ K) :=
          ih (S \ K) hSK_card (Finset.Subset.trans Finset.sdiff_subset hSC) hSK_closed
        -- 3. Recombine `S = (S \ K) ⊔ K`!
        have hS_split : μ.mass (S \ K) + μ.mass K = μ.mass S := μ.mass_sdiff hKsubS
        have hSE_split : μ.mass ((S \ K) ∩ E) + μ.mass (K ∩ E) = μ.mass (S ∩ E) := by
          have hsub : K ∩ E ⊆ S ∩ E := Finset.inter_subset_inter_right hKsubS
          have hsd : (S ∩ E) \ (K ∩ E) = (S \ K) ∩ E := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [← hsd]
          exact μ.mass_sdiff hsub
        rw [← hS_split, mul_add]
        linarith
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [Prior.mass_empty]
  exact hstrong C.card C le_rfl (Finset.Subset.refl C) hC

/-- **FLAGSHIP S4 AUMANN AGREEMENT THEOREM (`s4_aumann_agreement`)**:
In ANY finite **S4** epistemic model `(R₁, R₂)` (factive + positively introspective, **ZERO
negative introspection Axiom `5` needed!**) with a common prior `μ`, if there is a positive-mass
common-knowledge event `C` on which Agent 1's posterior is `q₁` and Agent 2's posterior is `q₂`,
then **`q₁ = q₂`**! -/
theorem s4_aumann_agreement (μ : Prior Ω R) (R₁ R₂ : Ω → Ω → Prop)
    [DecidableRel R₁] [DecidableRel R₂]
    (hS4₁ : IsS4 R₁) (hS4₂ : IsS4 R₂) (E C : Finset Ω)
    (hC₁ : IsRClosed R₁ C) (hC₂ : IsRClosed R₂ C) (hCpos : 0 < μ.mass C)
    (q₁ q₂ : R)
    (hq₁ : ∀ ω ∈ C, 0 < μ.mass (poss R₁ ω) ∧ μ.condProb E (poss R₁ ω) = q₁)
    (hq₂ : ∀ ω ∈ C, 0 < μ.mass (poss R₂ ω) ∧ μ.condProb E (poss R₂ ω) = q₂) :
    q₁ = q₂ := by
  have h1 : μ.mass (C ∩ E) = q₁ * μ.mass C :=
    s4_const_posterior_eq_prior μ R₁ hS4₁ E C hC₁ q₁ fun ω hω =>
      (μ.condProb_eq_iff E (poss R₁ ω) (hq₁ ω hω).1).mp (hq₁ ω hω).2
  have h2 : μ.mass (C ∩ E) = q₂ * μ.mass C :=
    s4_const_posterior_eq_prior μ R₂ hS4₂ E C hC₂ q₂ fun ω hω =>
      (μ.condProb_eq_iff E (poss R₂ ω) (hq₂ ω hω).1).mp (hq₂ ω hω).2
  have hmul : q₁ * μ.mass C = q₂ * μ.mass C := h1.symm.trans h2
  exact mul_right_cancel₀ (ne_of_gt hCpos) hmul

/-- **CLASSICAL S5 AUMANN AGREEMENT THEOREM (`s5_aumann_agreement`)**:
Two Bayesian agents with finite S5 knowledge partitions and a common prior cannot have common
knowledge of distinct posteriors (`q₁ = q₂`). -/
theorem s5_aumann_agreement (μ : Prior Ω R) (R₁ R₂ : Ω → Ω → Prop)
    [DecidableRel R₁] [DecidableRel R₂]
    (hS5₁ : IsS5 R₁) (hS5₂ : IsS5 R₂) (E C : Finset Ω)
    (hC₁ : IsRClosed R₁ C) (hC₂ : IsRClosed R₂ C) (hCpos : 0 < μ.mass C)
    (q₁ q₂ : R)
    (hq₁ : ∀ ω ∈ C, 0 < μ.mass (poss R₁ ω) ∧ μ.condProb E (poss R₁ ω) = q₁)
    (hq₂ : ∀ ω ∈ C, 0 < μ.mass (poss R₂ ω) ∧ μ.condProb E (poss R₂ ω) = q₂) :
    q₁ = q₂ :=
  s4_aumann_agreement μ R₁ R₂ hS5₁.toS4 hS5₂.toS4 E C hC₁ hC₂ hCpos q₁ q₂ hq₁ hq₂

/-- Common-knowledge formulation using `IsCommonKnowledge`: if every world has positive prior
weight (`0 < μ.p ω`), `IsS4 R₁`, `IsS4 R₂`, and
`IsCommonKnowledge R₁ R₂ {ω | p₁ ω = q₁ ∧ p₂ ω = q₂} ω₀`, then `q₁ = q₂`! -/
theorem s4_aumann_of_commonKnowledge (μ : Prior Ω R) (hpos : ∀ ω, 0 < μ.p ω)
    (R₁ R₂ : Ω → Ω → Prop) [DecidableRel R₁] [DecidableRel R₂]
    (hS4₁ : IsS4 R₁) (hS4₂ : IsS4 R₂) (E : Finset Ω) (ω₀ : Ω) (q₁ q₂ : R)
    (hck : IsCommonKnowledge R₁ R₂
      {ω | μ.condProb E (poss R₁ ω) = q₁ ∧ μ.condProb E (poss R₂ ω) = q₂} ω₀) :
    q₁ = q₂ := by
  classical
  rcases hck with ⟨Cset, hω₀, hse₁, hse₂, hsub⟩
  let C : Finset Ω := Finset.univ.filter (· ∈ Cset)
  have hω₀C : ω₀ ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hω₀⟩
  have hCpos : 0 < μ.mass C :=
    Finset.sum_pos (fun ω _ => hpos ω) ⟨ω₀, hω₀C⟩
  have hC₁ : IsRClosed R₁ C := fun ω hω ω' h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hse₁ ω (Finset.mem_filter.mp hω).2 ω' h⟩
  have hC₂ : IsRClosed R₂ C := fun ω hω ω' h =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hse₂ ω (Finset.mem_filter.mp hω).2 ω' h⟩
  refine s4_aumann_agreement μ R₁ R₂ hS4₁ hS4₂ E C hC₁ hC₂ hCpos q₁ q₂ ?_ ?_
  · intro ω hω
    refine ⟨Finset.sum_pos (fun u _ => hpos u) ⟨ω, (mem_poss R₁).mpr (hS4₁.1 ω)⟩,
      (hsub (Finset.mem_filter.mp hω).2).1⟩
  · intro ω hω
    refine ⟨Finset.sum_pos (fun u _ => hpos u) ⟨ω, (mem_poss R₂).mpr (hS4₂.1 ω)⟩,
      (hsub (Finset.mem_filter.mp hω).2).2⟩

/-! ### Geanakoplos–Polemarchakis ("We Can't Disagree Forever") Public Announcement Dialogue -/

/-- State of a Geanakoplos–Polemarchakis alternating public-announcement dialogue: a pair of
equivalence relations `(R₁, R₂)` refining the two agents' knowledge partitions. -/
structure GPState (Ω : Type*) where
  R₁ : Ω → Ω → Prop
  R₂ : Ω → Ω → Prop

/-- One full Geanakoplos–Polemarchakis round: Agent 1 publicly announces their posterior
`μ.condProb E (poss S.R₁ ω)` (refining `R₂`), then Agent 2 announces their updated posterior
(refining `R₁`). -/
noncomputable def gpRound (μ : Prior Ω R) (E : Finset Ω) (S : GPState Ω) : GPState Ω :=
  letI := Classical.decRel S.R₁
  let R₂' : Ω → Ω → Prop := fun a b =>
    S.R₂ a b ∧ μ.condProb E (poss S.R₁ a) = μ.condProb E (poss S.R₁ b)
  letI := Classical.decRel R₂'
  let R₁' : Ω → Ω → Prop := fun a b =>
    S.R₁ a b ∧ μ.condProb E (poss R₂' a) = μ.condProb E (poss R₂' b)
  ⟨R₁', R₂'⟩

/-- Iterated `t` rounds of Geanakoplos–Polemarchakis public announcements. -/
noncomputable def gpIter (μ : Prior Ω R) (E : Finset Ω) (S₀ : GPState Ω) : ℕ → GPState Ω
  | 0 => S₀
  | t + 1 => gpRound μ E (gpIter μ E S₀ t)

theorem gpRound_preserves_S5 (μ : Prior Ω R) (E : Finset Ω) {S : GPState Ω}
    (h1 : IsS5 S.R₁) (h2 : IsS5 S.R₂) :
    IsS5 (gpRound μ E S).R₁ ∧ IsS5 (gpRound μ E S).R₂ := by
  classical
  have h2' : IsS5 (gpRound μ E S).R₂ := by
    refine ⟨fun ω => ⟨h2.1 ω, rfl⟩,
      fun a b c hab hbc => ⟨h2.2.1 a b c hab.1 hbc.1, hab.2.trans hbc.2⟩,
      fun a b hab => ⟨h2.2.2 a b hab.1, hab.2.symm⟩⟩
  have h1' : IsS5 (gpRound μ E S).R₁ := by
    refine ⟨fun ω => ⟨h1.1 ω, rfl⟩,
      fun a b c hab hbc => ⟨h1.2.1 a b c hab.1 hbc.1, hab.2.trans hbc.2⟩,
      fun a b hab => ⟨h1.2.2 a b hab.1, hab.2.symm⟩⟩
  exact ⟨h1', h2'⟩

/-- Total partition edge count `∑_ω (|poss R₁ ω| + |poss R₂ ω|)` — strictly decreases whenever
a Geanakoplos–Polemarchakis round refines either agent's partition! -/
noncomputable def gpComplexity (S : GPState Ω) : ℕ :=
  letI := Classical.decRel S.R₁
  letI := Classical.decRel S.R₂
  ∑ ω : Ω, ((poss S.R₁ ω).card + (poss S.R₂ ω).card)

theorem gpRound_complexity_le (μ : Prior Ω R) (E : Finset Ω) (S : GPState Ω) :
    gpComplexity (gpRound μ E S) ≤ gpComplexity S := by
  classical
  unfold gpComplexity
  refine Finset.sum_le_sum fun ω _ => Nat.add_le_add ?_ ?_
  · exact Finset.card_le_card fun u hu => by
      simp only [mem_poss] at hu ⊢
      exact hu.1
  · exact Finset.card_le_card fun u hu => by
      simp only [mem_poss] at hu ⊢
      exact hu.1

/-- **GEANAKOPLOS–POLEMARCHAKIS CONVERGENCE THEOREM (`gp_announcement_convergence`)**:
Starting from ANY finite S5 partitions `(S₀.R₁, S₀.R₂)` with a full-support common prior `μ`,
alternating public posterior announcements **MUST reach exact agreement** at some round
`t ≤ gpComplexity S₀` (at most `2 * |Ω|^2` rounds!): at round `t`, BOTH agents announce the
exact same posterior at EVERY world `ω : Ω`! -/
theorem gp_announcement_convergence (μ : Prior Ω R) (hpos : ∀ ω, 0 < μ.p ω)
    (E : Finset Ω) (S₀ : GPState Ω) (h1 : IsS5 S₀.R₁) (h2 : IsS5 S₀.R₂) :
    ∃ t ≤ gpComplexity S₀,
      let S := gpIter μ E S₀ t
      letI := Classical.decRel S.R₁
      letI := Classical.decRel S.R₂
      ∀ ω : Ω, μ.condProb E (poss S.R₁ ω) = μ.condProb E (poss S.R₂ ω) := by
  classical
  -- First show `gpIter` preserves S5 at every step `t`:
  have hS5_iter : ∀ t, IsS5 (gpIter μ E S₀ t).R₁ ∧ IsS5 (gpIter μ E S₀ t).R₂ := by
    intro t
    induction t with
    | zero => exact ⟨h1, h2⟩
    | succ t ih => exact gpRound_preserves_S5 μ E ih.1 ih.2
  -- Show there exists `t ≤ gpComplexity S₀` where `gpComplexity` stabilizes!
  have hex_stab : ∃ t ≤ gpComplexity S₀,
      gpComplexity (gpIter μ E S₀ (t + 1)) = gpComplexity (gpIter μ E S₀ t) := by
    by_contra hno
    push Not at hno
    have hdesc : ∀ t ≤ gpComplexity S₀ + 1,
        gpComplexity (gpIter μ E S₀ t) + t ≤ gpComplexity S₀ := by
      intro t
      induction t with
      | zero => intro _; simp [gpIter]
      | succ t ih =>
        intro ht
        have hle := gpRound_complexity_le μ E (gpIter μ E S₀ t)
        have hne : gpComplexity (gpRound μ E (gpIter μ E S₀ t)) ≠
            gpComplexity (gpIter μ E S₀ t) := hno t (by omega)
        have hprev := ih (by omega)
        change gpComplexity (gpRound μ E (gpIter μ E S₀ t)) + (t + 1) ≤ gpComplexity S₀
        omega
    have hbot := hdesc (gpComplexity S₀ + 1) le_rfl
    omega
  obtain ⟨t, ht_le, hstab⟩ := hex_stab
  refine ⟨t, ht_le, ?_⟩
  let S := gpIter μ E S₀ t
  let S' := gpRound μ E S
  have hS5 : IsS5 S.R₁ ∧ IsS5 S.R₂ := hS5_iter t
  -- Stabilization means `S'.R₁ = S.R₁` and `S'.R₂ = S.R₂`!
  have hcard_eq : ∀ ω : Ω,
      (poss S'.R₁ ω).card = (poss S.R₁ ω).card ∧
      (poss S'.R₂ ω).card = (poss S.R₂ ω).card := by
    have hsum_eq : ∑ ω : Ω, ((poss S'.R₁ ω).card + (poss S'.R₂ ω).card) =
        ∑ ω : Ω, ((poss S.R₁ ω).card + (poss S.R₂ ω).card) := hstab
    have hle_each : ∀ ω ∈ (Finset.univ : Finset Ω),
        (poss S'.R₁ ω).card + (poss S'.R₂ ω).card ≤
        (poss S.R₁ ω).card + (poss S.R₂ ω).card := fun ω _ =>
      Nat.add_le_add
        (Finset.card_le_card fun u hu => by simp only [mem_poss] at hu ⊢; exact hu.1)
        (Finset.card_le_card fun u hu => by simp only [mem_poss] at hu ⊢; exact hu.1)
    have heq_each := (Finset.sum_eq_sum_iff_of_le hle_each).mp hsum_eq
    intro ω
    have hω := heq_each ω (Finset.mem_univ ω)
    have hle1 : (poss S'.R₁ ω).card ≤ (poss S.R₁ ω).card :=
      Finset.card_le_card fun u hu => by simp only [mem_poss] at hu ⊢; exact hu.1
    have hle2 : (poss S'.R₂ ω).card ≤ (poss S.R₂ ω).card :=
      Finset.card_le_card fun u hu => by simp only [mem_poss] at hu ⊢; exact hu.1
    omega
  have hR₂_eq : ∀ a b, S'.R₂ a b ↔ S.R₂ a b := fun a b => by
    have hsub : poss S'.R₂ a ⊆ poss S.R₂ a := fun u hu => by
      simp only [mem_poss] at hu ⊢; exact hu.1
    have heq : poss S'.R₂ a = poss S.R₂ a :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard_eq a).2.symm)
    have hmem : b ∈ poss S'.R₂ a ↔ b ∈ poss S.R₂ a := by rw [heq]
    simpa only [mem_poss] using hmem
  have hR₁_eq : ∀ a b, S'.R₁ a b ↔ S.R₁ a b := fun a b => by
    have hsub : poss S'.R₁ a ⊆ poss S.R₁ a := fun u hu => by
      simp only [mem_poss] at hu ⊢; exact hu.1
    have heq : poss S'.R₁ a = poss S.R₁ a :=
      Finset.eq_of_subset_of_card_le hsub (le_of_eq (hcard_eq a).1.symm)
    have hmem : b ∈ poss S'.R₁ a ↔ b ∈ poss S.R₁ a := by rw [heq]
    simpa only [mem_poss] using hmem
  -- Because `S'.R₂ = S.R₂`, Agent 1's posterior is constant along `S.R₂` (and along `S.R₁` by S5)!
  have hp1_R₂ : ∀ a b, S.R₂ a b →
      μ.condProb E (poss S.R₁ a) = μ.condProb E (poss S.R₁ b) := fun a b hab =>
    ((hR₂_eq a b).mpr hab).2
  have hp1_R₁ : ∀ a b, S.R₁ a b →
      μ.condProb E (poss S.R₁ a) = μ.condProb E (poss S.R₁ b) := fun a b hab => by
    have heq : poss S.R₁ a = poss S.R₁ b := by
      ext u; simp only [mem_poss]
      exact ⟨fun hau => hS5.1.2.1 b a u (hS5.1.2.2 a b hab) hau,
             fun hbu => hS5.1.2.1 a b u hab hbu⟩
    rw [heq]
  have hp2_R₁ : ∀ a b, S.R₁ a b →
      μ.condProb E (poss S.R₂ a) = μ.condProb E (poss S.R₂ b) := fun a b hab => by
    have h' : μ.condProb E (poss S'.R₂ a) = μ.condProb E (poss S'.R₂ b) :=
      ((hR₁_eq a b).mpr hab).2
    have hposs_eq : ∀ u, poss S'.R₂ u = poss S.R₂ u := fun u => by
      ext v; simp only [mem_poss]; exact hR₂_eq u v
    simpa only [hposs_eq] using h'
  have hp2_R₂ : ∀ a b, S.R₂ a b →
      μ.condProb E (poss S.R₂ a) = μ.condProb E (poss S.R₂ b) := fun a b hab => by
    have heq : poss S.R₂ a = poss S.R₂ b := by
      ext u; simp only [mem_poss]
      exact ⟨fun hau => hS5.2.2.1 b a u (hS5.2.2.2 a b hab) hau,
             fun hbu => hS5.2.2.1 a b u hab hbu⟩
    rw [heq]
  -- Hence at EVERY world `ω`, both posteriors are common knowledge, so `s4_aumann` forces equality!
  dsimp only
  intro ω
  refine s4_aumann_of_commonKnowledge μ hpos S.R₁ S.R₂ hS5.1.toS4 hS5.2.toS4 E ω
    (μ.condProb E (poss S.R₁ ω)) (μ.condProb E (poss S.R₂ ω)) ?_
  rw [commonKnowledge_iff_reflTransGen]
  intro ω' hreach
  induction hreach with
  | refl => exact ⟨rfl, rfl⟩
  | tail _ hstep ih =>
    rcases hstep with hr1 | hr2
    · exact ⟨(hp1_R₁ _ _ hr1).symm.trans ih.1, (hp2_R₁ _ _ hr1).symm.trans ih.2⟩
    · exact ⟨(hp1_R₂ _ _ hr2).symm.trans ih.1, (hp2_R₂ _ _ hr2).symm.trans ih.2⟩

end S4AndS5Aumann

/-! ## §3 Exact Modal Boundary Counterexamples (Why `S4 = T + 4` is Tight!) -/

section ModalBoundaries

/-- Factive, non-transitive relation `R_T` on `Fin 3`:
`0 ↦ {0, 1}`, `1 ↦ {0, 1}`, `2 ↦ {0, 2}` (Geanakoplos 1989 non-partitional example). -/
def nonTransRel (i j : Fin 3) : Prop :=
  (i = 0 ∧ (j = 0 ∨ j = 1)) ∨ (i = 1 ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ (j = 0 ∨ j = 2))

instance : DecidableRel nonTransRel := fun _ _ => by unfold nonTransRel; infer_instance

/-- **SHARP BOUNDARY 1 (`reflexive_nonS4_disagreement_example`)**:
Dropping transitivity (Axiom `4`) while KEEPING factivity (Axiom `T`, `∀ ω, R ω ω`) breaks
Aumann's Agreement Theorem! On `Fin 3` with uniform prior and `E = {0}`:
- Agent 1 (`nonTransRel`, reflexive) has posterior **`1/2`** at EVERY world;
- Agent 2 (uninformed S5 `⊤`) has posterior **`1/3`** at EVERY world;
- It is **common knowledge** at every world that `p₁ = 1/2 ≠ 1/3 = p₂`! -/
theorem reflexive_nonS4_disagreement_example :
    let μ : Prior (Fin 3) ℚ := Prior.uniform
    let E : Finset (Fin 3) := {0}
    let R₂ : Fin 3 → Fin 3 → Prop := fun _ _ => True
    IsReflexive nonTransRel ∧ ¬ IsTransitive nonTransRel ∧ IsS5 R₂ ∧
    (∀ ω : Fin 3, IsCommonKnowledge nonTransRel R₂
      {u | μ.condProb E (poss nonTransRel u) = 1 / 2 ∧
           μ.condProb E (poss R₂ u) = 1 / 3} ω) ∧
    ((1 / 2 : ℚ) ≠ 1 / 3) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · intro ω; fin_cases ω <;> simp [nonTransRel]
  · intro htr
    have h20 : nonTransRel 2 0 := Or.inr (Or.inr ⟨rfl, Or.inl rfl⟩)
    have h01 : nonTransRel 0 1 := Or.inl ⟨rfl, Or.inr rfl⟩
    have h21 : nonTransRel 2 1 := htr 2 0 1 h20 h01
    simp [nonTransRel] at h21
  · exact ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  · intro ω
    refine ⟨Set.univ, Set.mem_univ ω, fun _ _ _ _ => Set.mem_univ _,
      fun _ _ _ _ => Set.mem_univ _, fun u _ => ?_⟩
    have hR₂ : ∀ v : Fin 3, poss (fun (_ _ : Fin 3) => True) v = Finset.univ := fun v => by
      ext x; simp [poss]
    have h0 : poss nonTransRel 0 = ({0, 1} : Finset (Fin 3)) := by decide
    have h1 : poss nonTransRel 1 = ({0, 1} : Finset (Fin 3)) := by decide
    have h2 : poss nonTransRel 2 = ({0, 2} : Finset (Fin 3)) := by decide
    fin_cases u
    · constructor
      · change Prior.uniform.condProb {0} (poss nonTransRel 0) = 1 / 2
        rw [h0]
        simp [Prior.condProb, Prior.mass, Prior.uniform]; norm_num
      · change Prior.uniform.condProb {0} (poss (fun _ _ => True) 0) = 1 / 3
        rw [hR₂ 0]
        simp [Prior.condProb, Prior.mass, Prior.uniform]
    · constructor
      · change Prior.uniform.condProb {0} (poss nonTransRel 1) = 1 / 2
        rw [h1]
        simp [Prior.condProb, Prior.mass, Prior.uniform]; norm_num
      · change Prior.uniform.condProb {0} (poss (fun _ _ => True) 1) = 1 / 3
        rw [hR₂ 1]
        simp [Prior.condProb, Prior.mass, Prior.uniform]
    · constructor
      · change Prior.uniform.condProb {0} (poss nonTransRel 2) = 1 / 2
        rw [h2]
        simp [Prior.condProb, Prior.mass, Prior.uniform]; norm_num
      · change Prior.uniform.condProb {0} (poss (fun _ _ => True) 2) = 1 / 3
        rw [hR₂ 2]
        simp [Prior.condProb, Prior.mass, Prior.uniform]

/-- `KD45` doxastic relation 1 on `Fin 3`: every world believes `{0, 1}`. -/
def kd45Rel₁ : Fin 3 → Fin 3 → Prop := fun _ j => j = 0 ∨ j = 1

/-- `KD45` doxastic relation 2 on `Fin 3`: every world believes `{1, 2}`. -/
def kd45Rel₂ : Fin 3 → Fin 3 → Prop := fun _ j => j = 1 ∨ j = 2

instance : DecidableRel kd45Rel₁ := fun _ _ => by unfold kd45Rel₁; infer_instance
instance : DecidableRel kd45Rel₂ := fun _ _ => by unfold kd45Rel₂; infer_instance

/-- **SHARP BOUNDARY 2 (`kd45_belief_disagreement_example`)**:
Dropping factivity (Axiom `T`) while KEEPING seriality (`D`), positive introspection (`4`), AND
negative introspection (`5`) — i.e. full `KD45` belief — breaks Aumann's Agreement Theorem!
On `Fin 3` with uniform prior and `E = {0}`:
- Agent 1 (`kd45Rel₁`, `KD45`) has posterior **`1/2`** at EVERY world;
- Agent 2 (`kd45Rel₂`, `KD45`) has posterior **`0`** at EVERY world;
- It is **common belief** at every world that `p₁ = 1/2 ≠ 0 = p₂`! -/
theorem kd45_belief_disagreement_example :
    let μ : Prior (Fin 3) ℚ := Prior.uniform
    let E : Finset (Fin 3) := {0}
    IsKD45 kd45Rel₁ ∧ IsKD45 kd45Rel₂ ∧ ¬ IsReflexive kd45Rel₁ ∧
    (∀ ω : Fin 3, IsCommonKnowledge kd45Rel₁ kd45Rel₂
      {u | μ.condProb E (poss kd45Rel₁ u) = 1 / 2 ∧
           μ.condProb E (poss kd45Rel₂ u) = 0} ω) ∧
    ((1 / 2 : ℚ) ≠ 0) := by
  refine ⟨?_, ?_, ?_, ?_, by norm_num⟩
  · exact ⟨fun _ => ⟨0, Or.inl rfl⟩, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · exact ⟨fun _ => ⟨1, Or.inl rfl⟩, fun _ _ _ _ h => h, fun _ _ _ _ h => h⟩
  · intro hr; have h2 := hr 2; simp [kd45Rel₁] at h2
  · intro ω
    refine ⟨Set.univ, Set.mem_univ ω, fun _ _ _ _ => Set.mem_univ _,
      fun _ _ _ _ => Set.mem_univ _, fun u _ => ?_⟩
    have h1 : poss kd45Rel₁ u = ({0, 1} : Finset (Fin 3)) := by
      ext x; simp [poss, kd45Rel₁]
    have h2 : poss kd45Rel₂ u = ({1, 2} : Finset (Fin 3)) := by
      ext x; simp [poss, kd45Rel₂]
    have hi2 : ({1, 2} : Finset (Fin 3)) ∩ {0} = ∅ := by decide
    constructor
    · rw [h1]
      simp [Prior.condProb, Prior.mass, Prior.uniform]; norm_num
    · rw [h2]
      simp [Prior.condProb, Prior.mass, Prior.uniform, hi2]

/-- **SHARP MODAL CLASSIFICATION OF AUMANN'S AGREEMENT THEOREM
(`modal_aumann_sharp_classification`)**:
Bundles the exact boundary in modal logic:
1. **`S4` (`T + 4`, NO Axiom `5`)** forces exact agreement (`q₁ = q₂`);
2. **Factive `T` without `4`** allows common-knowledge disagreement (`1/2 ≠ 1/3`);
3. **Introspective `KD45` (`D + 4 + 5`) without `T`** allows common-belief disagreement
   (`1/2 ≠ 0`)! -/
theorem modal_aumann_sharp_classification :
    (∀ (Ω : Type) [Fintype Ω] [DecidableEq Ω] (μ : Prior Ω ℚ)
      (R₁ R₂ : Ω → Ω → Prop) [DecidableRel R₁] [DecidableRel R₂],
      IsS4 R₁ → IsS4 R₂ → ∀ (E C : Finset Ω),
        IsRClosed R₁ C → IsRClosed R₂ C → 0 < μ.mass C → ∀ q₁ q₂ : ℚ,
        (∀ ω ∈ C, 0 < μ.mass (poss R₁ ω) ∧ μ.condProb E (poss R₁ ω) = q₁) →
        (∀ ω ∈ C, 0 < μ.mass (poss R₂ ω) ∧ μ.condProb E (poss R₂ ω) = q₂) →
        q₁ = q₂) ∧
    (∃ (R₁ R₂ : Fin 3 → Fin 3 → Prop) (_ : DecidableRel R₁) (_ : DecidableRel R₂)
      (E : Finset (Fin 3)) (q₁ q₂ : ℚ),
      IsReflexive R₁ ∧ ¬ IsTransitive R₁ ∧ IsS5 R₂ ∧ q₁ ≠ q₂ ∧
      ∀ ω : Fin 3, IsCommonKnowledge R₁ R₂
        {u | (Prior.uniform : Prior (Fin 3) ℚ).condProb E (poss R₁ u) = q₁ ∧
             (Prior.uniform : Prior (Fin 3) ℚ).condProb E (poss R₂ u) = q₂} ω) ∧
    (∃ (R₁ R₂ : Fin 3 → Fin 3 → Prop) (_ : DecidableRel R₁) (_ : DecidableRel R₂)
      (E : Finset (Fin 3)) (q₁ q₂ : ℚ),
      IsKD45 R₁ ∧ IsKD45 R₂ ∧ ¬ IsReflexive R₁ ∧ q₁ ≠ q₂ ∧
      ∀ ω : Fin 3, IsCommonKnowledge R₁ R₂
        {u | (Prior.uniform : Prior (Fin 3) ℚ).condProb E (poss R₁ u) = q₁ ∧
             (Prior.uniform : Prior (Fin 3) ℚ).condProb E (poss R₂ u) = q₂} ω) := by
  refine ⟨fun Ω _ _ μ R₁ R₂ _ _ h1 h2 E C hC1 hC2 hCpos q₁ q₂ hq1 hq2 =>
    s4_aumann_agreement μ R₁ R₂ h1 h2 E C hC1 hC2 hCpos q₁ q₂ hq1 hq2, ?_, ?_⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := reflexive_nonS4_disagreement_example
    exact ⟨nonTransRel, fun _ _ => True, inferInstance, inferInstance, {0}, 1 / 2, 1 / 3,
      h1, h2, h3, h5, h4⟩
  · obtain ⟨h1, h2, h3, h4, h5⟩ := kd45_belief_disagreement_example
    exact ⟨kd45Rel₁, kd45Rel₂, inferInstance, inferInstance, {0}, 1 / 2, 0,
      h1, h2, h3, h5, h4⟩

end ModalBoundaries

/-! ## §4 Knightian / Credal & Infra-Bayesian Aumann Agreement -/

section CredalAndInfraAumann

variable {Ω : Type} [Fintype Ω] [DecidableEq Ω]

/-- Conditional lower probability of `E` given `S` under a finite nonempty credal set `K`. -/
def credalLower {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → Prior Ω ℚ) (E S : Finset Ω) : ℚ :=
  finMin (fun j => (K j).condProb E S)

/-- Conditional upper probability of `E` given `S` under a finite nonempty credal set `K`. -/
def credalUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → Prior Ω ℚ) (E S : Finset Ω) : ℚ :=
  finMax (fun j => (K j).condProb E S)

theorem credalLower_le_condProb {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → Prior Ω ℚ) (E S : Finset Ω) (j : ι) :
    credalLower K E S ≤ (K j).condProb E S :=
  finMin_le (fun i => (K i).condProb E S) j

theorem condProb_le_credalUpper {ι : Type*} [Fintype ι] [Nonempty ι]
    (K : ι → Prior Ω ℚ) (E S : Finset Ω) (j : ι) :
    (K j).condProb E S ≤ credalUpper K E S :=
  le_finMax (fun i => (K i).condProb E S) j

/-- For an S5 partition `Rel` and `Rel`-closed `C`, if `L ≤ μ(E | poss Rel ω) ≤ U` for every
`ω ∈ C`, then **`L * μ(C) ≤ μ(C ∩ E) ≤ U * μ(C)`**! (Disjoint partition-cell summation!) -/
theorem s5_interval_posterior_bounds {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (μ : Prior Ω R) (Rel : Ω → Ω → Prop) [DecidableRel Rel]
    (hS5 : IsS5 Rel) (E C : Finset Ω) (hC : IsRClosed Rel C) (L U : R)
    (hbnd : ∀ ω ∈ C, L * μ.mass (poss Rel ω) ≤ μ.mass (poss Rel ω ∩ E) ∧
                     μ.mass (poss Rel ω ∩ E) ≤ U * μ.mass (poss Rel ω)) :
    L * μ.mass C ≤ μ.mass (C ∩ E) ∧ μ.mass (C ∩ E) ≤ U * μ.mass C := by
  have hstrong : ∀ n : ℕ, ∀ S : Finset Ω, S.card ≤ n → S ⊆ C → IsRClosed Rel S →
      L * μ.mass S ≤ μ.mass (S ∩ E) ∧ μ.mass (S ∩ E) ≤ U * μ.mass S := by
    intro n
    induction n with
    | zero =>
      intro S hcard _ _
      have hS : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hcard)
      subst hS; simp [Prior.mass_empty]
    | succ n ih =>
      intro S hcard hSC hSclosed
      by_cases hne : S.Nonempty
      · obtain ⟨ω, hωS⟩ := hne
        let P : Finset Ω := poss Rel ω
        have hPsubS : P ⊆ S := fun u hu => hSclosed ω hωS u ((mem_poss Rel).mp hu)
        have hωP : ω ∈ P := (mem_poss Rel).mpr (hS5.1 ω)
        -- Under S5 (symmetry!), `S \ P` is `Rel`-closed!
        have hSP_closed : IsRClosed Rel (S \ P) := by
          intro u hu v huv
          have huS : u ∈ S := (Finset.mem_sdiff.mp hu).1
          have huP : u ∉ P := (Finset.mem_sdiff.mp hu).2
          refine Finset.mem_sdiff.mpr ⟨hSclosed u huS v huv, fun hvP => huP ?_⟩
          exact (mem_poss Rel).mpr (hS5.2.1 ω v u ((mem_poss Rel).mp hvP) (hS5.2.2 u v huv))
        have hSP_card : (S \ P).card ≤ n := by
          have hlt : (S \ P).card < S.card :=
            Finset.card_lt_card (Finset.sdiff_ssubset hPsubS ⟨ω, hωP⟩)
          omega
        have hSP := ih (S \ P) hSP_card (Finset.Subset.trans Finset.sdiff_subset hSC) hSP_closed
        have hP : L * μ.mass P ≤ μ.mass (P ∩ E) ∧ μ.mass (P ∩ E) ≤ U * μ.mass P :=
          hbnd ω (hSC hωS)
        have hS_split : μ.mass (S \ P) + μ.mass P = μ.mass S := μ.mass_sdiff hPsubS
        have hSE_split : μ.mass ((S \ P) ∩ E) + μ.mass (P ∩ E) = μ.mass (S ∩ E) := by
          have hsub : P ∩ E ⊆ S ∩ E := Finset.inter_subset_inter_right hPsubS
          have hsd : (S ∩ E) \ (P ∩ E) = (S \ P) ∩ E := by
            ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
          rw [← hsd]
          exact μ.mass_sdiff hsub
        rw [← hS_split, mul_add, mul_add]
        exact ⟨by linarith, by linarith⟩
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [Prior.mass_empty]
  exact hstrong C.card C le_rfl (Finset.Subset.refl C) hC

/-- **KNIGHTIAN / CREDAL AUMANN OVERLAP THEOREM (`credal_aumann_overlap`)**:
Under S5 partitions `(R₁, R₂)` and a **common credal prior** `K : Fin (m + 1) → Prior Ω ℚ`, if on a
common-knowledge event `C` Agent 1's conditional interval is `[L₁, U₁]` and Agent 2's conditional
interval is `[L₂, U₂]`, then for EVERY prior `K j` with `0 < (K j).mass C`, its posterior
`(K j).condProb E C` lies in **`[L₁, U₁] ∩ [L₂, U₂]`** — in particular, the two Knightian
agents' intervals **MUST OVERLAP (`L₁ ≤ U₂ ∧ L₂ ≤ U₁`)**! -/
theorem credal_aumann_overlap {ι : Type*} [Fintype ι] [Nonempty ι] (K : ι → Prior Ω ℚ)
    (R₁ R₂ : Ω → Ω → Prop) [DecidableRel R₁] [DecidableRel R₂]
    (hS5₁ : IsS5 R₁) (hS5₂ : IsS5 R₂) (E C : Finset Ω)
    (hC₁ : IsRClosed R₁ C) (hC₂ : IsRClosed R₂ C)
    (L₁ U₁ L₂ U₂ : ℚ)
    (hpos : ∀ j ω, ω ∈ C → 0 < (K j).mass (poss R₁ ω) ∧ 0 < (K j).mass (poss R₂ ω))
    (hCpos : ∀ j, 0 < (K j).mass C)
    (h1 : ∀ ω ∈ C, credalLower K E (poss R₁ ω) = L₁ ∧ credalUpper K E (poss R₁ ω) = U₁)
    (h2 : ∀ ω ∈ C, credalLower K E (poss R₂ ω) = L₂ ∧ credalUpper K E (poss R₂ ω) = U₂) :
    (∀ j, L₁ ≤ (K j).condProb E C ∧ (K j).condProb E C ≤ U₁ ∧
          L₂ ≤ (K j).condProb E C ∧ (K j).condProb E C ≤ U₂) ∧
    (L₁ ≤ U₂ ∧ L₂ ≤ U₁) := by
  have hall : ∀ j, L₁ ≤ (K j).condProb E C ∧ (K j).condProb E C ≤ U₁ ∧
      L₂ ≤ (K j).condProb E C ∧ (K j).condProb E C ≤ U₂ := by
    intro j
    have hb1 := s5_interval_posterior_bounds (K j) R₁ hS5₁ E C hC₁ L₁ U₁ fun ω hω => by
      have hp := (hpos j ω hω).1
      have hlo : L₁ ≤ (K j).condProb E (poss R₁ ω) := by
        rw [← (h1 ω hω).1]; exact credalLower_le_condProb K E (poss R₁ ω) j
      have hhi : (K j).condProb E (poss R₁ ω) ≤ U₁ := by
        rw [← (h1 ω hω).2]; exact condProb_le_credalUpper K E (poss R₁ ω) j
      exact ⟨((K j).le_condProb_iff E (poss R₁ ω) hp).mp hlo,
             ((K j).condProb_le_iff E (poss R₁ ω) hp).mp hhi⟩
    have hb2 := s5_interval_posterior_bounds (K j) R₂ hS5₂ E C hC₂ L₂ U₂ fun ω hω => by
      have hp := (hpos j ω hω).2
      have hlo : L₂ ≤ (K j).condProb E (poss R₂ ω) := by
        rw [← (h2 ω hω).1]; exact credalLower_le_condProb K E (poss R₂ ω) j
      have hhi : (K j).condProb E (poss R₂ ω) ≤ U₂ := by
        rw [← (h2 ω hω).2]; exact condProb_le_credalUpper K E (poss R₂ ω) j
      exact ⟨((K j).le_condProb_iff E (poss R₂ ω) hp).mp hlo,
             ((K j).condProb_le_iff E (poss R₂ ω) hp).mp hhi⟩
    exact ⟨((K j).le_condProb_iff E C (hCpos j)).mpr hb1.1,
           ((K j).condProb_le_iff E C (hCpos j)).mpr hb1.2,
           ((K j).le_condProb_iff E C (hCpos j)).mpr hb2.1,
           ((K j).condProb_le_iff E C (hCpos j)).mpr hb2.2⟩
  obtain ⟨j₀⟩ := ‹Nonempty ι›
  obtain ⟨h1lo, h1hi, h2lo, h2hi⟩ := hall j₀
  exact ⟨hall, le_trans h1lo h2hi, le_trans h2lo h1hi⟩

/-- 4-world Knightian dilation prior `K_dil`: `μ₀ = (1/8, 3/8, 3/8, 1/8)` and
`μ₁ = (3/8, 1/8, 1/8, 3/8)`. Both give `E = {0, 2}` probability `1/2`, yet conditioning on
`{0, 1}` or `{2, 3}` dilates the interval to `[1/4, 3/4]`! -/
def dilationCredal : Fin 2 → Prior (Fin 4) ℚ
  | 0 => { p := ![1 / 8, 3 / 8, 3 / 8, 1 / 8]
           nonneg := fun i => by fin_cases i <;> norm_num
           sum_one := by simp [Fin.sum_univ_four]; norm_num }
  | 1 => { p := ![3 / 8, 1 / 8, 1 / 8, 3 / 8]
           nonneg := fun i => by fin_cases i <;> norm_num
           sum_one := by simp [Fin.sum_univ_four]; norm_num }

/-- S5 partition `{{0, 1}, {2, 3}}` on `Fin 4`. -/
def pairPartition : Fin 4 → Fin 4 → Prop := fun a b => (a.val / 2) = (b.val / 2)

instance : DecidableRel pairPartition := fun _ _ => by unfold pairPartition; infer_instance

/-- **DILATION MEETS AUMANN (`credal_aumann_strict_disagreement_possible`)**:
Unlike Bayesian Aumann (which forces `q₁ = q₂`), two S5 Knightian agents sharing the EXACT same
common credal prior `dilationCredal` can have **common knowledge of strictly different credal
intervals**:
- Informed Agent 1 (`{{0, 1}, {2, 3}}`) has interval **`[1/4, 3/4]`** at EVERY world;
- Uninformed Agent 2 (`Fin 4`) has sharp interval **`[1/2, 1/2]`** at EVERY world!
They strictly disagree on interval width (`1/4 ≠ 1/2`, `3/4 ≠ 1/2`) while respecting
`credal_aumann_overlap` (`1/4 ≤ 1/2 ≤ 3/4`)! -/
theorem credal_aumann_strict_disagreement_possible :
    let E : Finset (Fin 4) := {0, 2}
    let R₂ : Fin 4 → Fin 4 → Prop := fun _ _ => True
    IsS5 pairPartition ∧ IsS5 R₂ ∧
    (∀ ω : Fin 4,
      credalLower dilationCredal E (poss pairPartition ω) = 1 / 4 ∧
      credalUpper dilationCredal E (poss pairPartition ω) = 3 / 4 ∧
      credalLower dilationCredal E (poss R₂ ω) = 1 / 2 ∧
      credalUpper dilationCredal E (poss R₂ ω) = 1 / 2) ∧
    ((1 / 4 : ℚ) ≠ 1 / 2 ∧ (3 / 4 : ℚ) ≠ 1 / 2) := by
  refine ⟨?_, ?_, ?_, by norm_num⟩
  · exact ⟨fun _ => rfl, fun _ _ _ h1 h2 => h1.trans h2, fun _ _ h => h.symm⟩
  · exact ⟨fun _ => trivial, fun _ _ _ _ _ => trivial, fun _ _ _ => trivial⟩
  · intro ω
    have hfinMin : ∀ f : Fin 2 → ℚ, finMin f = min (f 0) (f 1) := fun f => by
      have h0 : finMin f ≤ f 0 := finMin_le f 0
      have h1 : finMin f ≤ f 1 := finMin_le f 1
      obtain ⟨j, hj⟩ := finMin_exists f
      fin_cases j <;> simp only [hj] at * <;> [exact le_antisymm (le_min h0 h1) (min_le_left _ _);
        exact le_antisymm (le_min h0 h1) (min_le_right _ _)]
    have hfinMax : ∀ f : Fin 2 → ℚ, finMax f = max (f 0) (f 1) := fun f => by
      have h0 : f 0 ≤ finMax f := le_finMax f 0
      have h1 : f 1 ≤ finMax f := le_finMax f 1
      obtain ⟨j, hj⟩ := finMax_exists f
      fin_cases j <;> simp only [hj] at * <;> [exact le_antisymm (le_max_left _ _) (max_le h0 h1);
        exact le_antisymm (le_max_right _ _) (max_le h0 h1)]
    have hR₂ : ∀ v : Fin 4, poss (fun (_ _ : Fin 4) => True) v = Finset.univ := fun v => by
      ext x; simp [poss]
    have h01 : poss pairPartition 0 = ({0, 1} : Finset (Fin 4)) := by decide
    have h11 : poss pairPartition 1 = ({0, 1} : Finset (Fin 4)) := by decide
    have h23 : poss pairPartition 2 = ({2, 3} : Finset (Fin 4)) := by decide
    have h33 : poss pairPartition 3 = ({2, 3} : Finset (Fin 4)) := by decide
    have hi01 : ({0, 1} : Finset (Fin 4)) ∩ {0, 2} = {0} := by decide
    have hi23 : ({2, 3} : Finset (Fin 4)) ∩ {0, 2} = {2} := by decide
    have hpair01 : credalLower dilationCredal {0, 2} {0, 1} = 1 / 4 ∧
        credalUpper dilationCredal {0, 2} {0, 1} = 3 / 4 := by
      simp only [credalLower, credalUpper, hfinMin, hfinMax, Prior.condProb, Prior.mass, hi01,
        dilationCredal, Finset.sum_singleton, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1)]
      norm_num
    have hpair23 : credalLower dilationCredal {0, 2} {2, 3} = 1 / 4 ∧
        credalUpper dilationCredal {0, 2} {2, 3} = 3 / 4 := by
      simp only [credalLower, credalUpper, hfinMin, hfinMax, Prior.condProb, Prior.mass, hi23,
        dilationCredal, Finset.sum_singleton, Finset.sum_pair (by decide : (2 : Fin 4) ≠ 3)]
      norm_num
    have huniv : credalLower dilationCredal {0, 2} Finset.univ = 1 / 2 ∧
        credalUpper dilationCredal {0, 2} Finset.univ = 1 / 2 := by
      simp only [credalLower, credalUpper, hfinMin, hfinMax, Prior.condProb, Finset.univ_inter,
        Prior.mass, dilationCredal, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
        Fin.sum_univ_four]
      norm_num
    fin_cases ω
    · exact ⟨by simpa [h01] using hpair01.1, by simpa [h01] using hpair01.2,
        by simpa [hR₂ 0] using huniv.1, by simpa [hR₂ 0] using huniv.2⟩
    · exact ⟨by simpa [h11] using hpair01.1, by simpa [h11] using hpair01.2,
        by simpa [hR₂ 1] using huniv.1, by simpa [hR₂ 1] using huniv.2⟩
    · exact ⟨by simpa [h23] using hpair23.1, by simpa [h23] using hpair23.2,
        by simpa [hR₂ 2] using huniv.1, by simpa [hR₂ 2] using huniv.2⟩
    · exact ⟨by simpa [h33] using hpair23.1, by simpa [h33] using hpair23.2,
        by simpa [hR₂ 3] using huniv.1, by simpa [hR₂ 3] using huniv.2⟩

/-- **INFRA-BAYESIAN BRIDGE (`infra_aumann_crisp_overlap`)**:
For any crisp probability `InfraDist Θ` on `Ω` (`∀ j, (Θ.val j).IsProb`), extracting its
underlying credal prior `Prior Ω ℚ` immediately yields S5 common-knowledge interval overlap! -/
theorem infra_aumann_crisp_overlap (Θ : InfraDist Ω) (hprob : ∀ j, (Θ.val j).IsProb)
    (R₁ R₂ : Ω → Ω → Prop) [DecidableRel R₁] [DecidableRel R₂]
    (hS5₁ : IsS5 R₁) (hS5₂ : IsS5 R₂) (E C : Finset Ω)
    (hC₁ : IsRClosed R₁ C) (hC₂ : IsRClosed R₂ C)
    (L₁ U₁ L₂ U₂ : ℚ) :
    let K : Θ.Idx → Prior Ω ℚ := fun j =>
      { p := (Θ.val j).m
        nonneg := (Θ.val j).m_nonneg
        sum_one := (hprob j).1 }
    (∀ j ω, ω ∈ C → 0 < (K j).mass (poss R₁ ω) ∧ 0 < (K j).mass (poss R₂ ω)) →
    (∀ j, 0 < (K j).mass C) →
    (∀ ω ∈ C, credalLower K E (poss R₁ ω) = L₁ ∧ credalUpper K E (poss R₁ ω) = U₁) →
    (∀ ω ∈ C, credalLower K E (poss R₂ ω) = L₂ ∧ credalUpper K E (poss R₂ ω) = U₂) →
    L₁ ≤ U₂ ∧ L₂ ≤ U₁ := by
  intro K hpos hCpos h1 h2
  exact (credal_aumann_overlap K R₁ R₂ hS5₁ hS5₂ E C hC₁ hC₂ L₁ U₁ L₂ U₂ hpos hCpos h1 h2).2

/-- **INFRA-BAYESIAN OFFSET SEPARATION (`infra_aumann_offset_disjoint_possible`)**:
In full Kosoy `InfraDist` (with affine off-history offsets `b ≠ 0` produced by `infraUpdate` under
different off-event counterfactual payoffs `u_off`), two agents updating the **same** crisp
`InfraDist` on the **same** event can have strictly disjoint `[eval, upperEval]` intervals! -/
theorem infra_aumann_offset_disjoint_possible :
    let μ : AMeasure Bool := AMeasure.ofWeights (fun _ => 1 / 2) (by intro b; cases b <;> norm_num)
    let Θ : InfraDist Bool := InfraDist.singleton μ
    let Θ₁ := Θ.infraUpdate (fun b => b = true) (fun _ => 0) (1 / 2) (by norm_num)
    let Θ₂ := Θ.infraUpdate (fun b => b = true) (fun _ => 2) (1 / 2) (by norm_num)
    let f : Bool → ℚ := fun b => if b then 1 else 0
    Θ₁.upperEval f < Θ₂.eval f := by
  dsimp only
  have h1 : ((InfraDist.singleton (AMeasure.ofWeights (fun _ : Bool => (1 / 2 : ℚ))
      (by intro b; cases b <;> norm_num))).infraUpdate
      (fun b => b = true) (fun _ => 0) (1 / 2) (by norm_num)).upperEval
      (fun b => if b then 1 else 0) = 1 := by
    unfold InfraDist.upperEval InfraDist.infraUpdate InfraDist.singleton
    dsimp only
    rw [finMax_const]
    simp [AMeasure.eval, AMeasure.infraUpdate, AMeasure.ofWeights]
  have h2 : ((InfraDist.singleton (AMeasure.ofWeights (fun _ : Bool => (1 / 2 : ℚ))
      (by intro b; cases b <;> norm_num))).infraUpdate
      (fun b => b = true) (fun _ => 2) (1 / 2) (by norm_num)).eval
      (fun b => if b then 1 else 0) = 3 := by
    unfold InfraDist.eval InfraDist.infraUpdate InfraDist.singleton
    dsimp only
    rw [finMin_const]
    simp [AMeasure.eval, AMeasure.infraUpdate, AMeasure.ofWeights]
    norm_num
  rw [h1, h2]
  norm_num

end CredalAndInfraAumann

/-! ## §5 Logical Induction (`LIA`) Aumann: Settled Claims, Undecided Priors, & No-Trade -/

section LogicalInductionAumann

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]

omit [Archimedean R] in
/-- **SETTLED-CLAIM ASYMPTOTIC AUMANN AGREEMENT FOR LIA
(`lia_settled_claim_asymptotic_agreement`)**:
If two independent Logical Inductors `P₁, P₂` share a `WorldStream W` and both eventually price
a claim `φ` within `ε / 2` of its settled truth value `v` (via standard `IsLogicalInductorStream`
convergence), then they MUST asymptotically agree: `∃ N, ∀ n ≥ N, |P₁ n φ - P₂ n φ| < ε`! -/
theorem lia_settled_claim_asymptotic_agreement
    (P₁ P₂ : Market Φ R) (φ : Φ) (v : R)
    (h1 : ∀ δ : R, 0 < δ → ∃ N, ∀ n ≥ N, |P₁ n φ - v| < δ)
    (h2 : ∀ δ : R, 0 < δ → ∃ N, ∀ n ≥ N, |P₂ n φ - v| < δ)
    (ε : R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P₁ n φ - P₂ n φ| < ε := by
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N₁, hN₁⟩ := h1 (ε / 2) hε2
  obtain ⟨N₂, hN₂⟩ := h2 (ε / 2) hε2
  refine ⟨max N₁ N₂, fun n hn => ?_⟩
  have ha := hN₁ n (le_trans (le_max_left _ _) hn)
  have hb := hN₂ n (le_trans (le_max_right _ _) hn)
  have htri : |P₁ n φ - P₂ n φ| ≤ |P₁ n φ - v| + |P₂ n φ - v| := by
    have hrewrite : P₁ n φ - P₂ n φ = (P₁ n φ - v) + (v - P₂ n φ) := by ring
    rw [hrewrite]
    calc |(P₁ n φ - v) + (v - P₂ n φ)|
        ≤ |P₁ n φ - v| + |v - P₂ n φ| := abs_add_le _ _
      _ = |P₁ n φ - v| + |P₂ n φ - v| := by rw [abs_sub_comm v (P₂ n φ)]
  linarith

/-- **UNDECIDED-CLAIM PERMANENT DISAGREEMENT FOR INDEPENDENT LIA
(`lia_undecided_permanent_disagreement_possible`)**:
When `W.limit` contains both a `0`-world (`false`) and a `1`-world (`true`) for claim `φ = ()`,
TWO Logical Inductors (`P₁ ≡ 1/4`, `P₂ ≡ 3/4`) can BOTH be **unexploitable against ALL traders
`Set.univ`** while **permanently disagreeing** (`|P₁ n () - P₂ n ()| = 1/2` for ALL `n`) —
because independent markets need not share a common prior over `W.limit`! -/
theorem lia_undecided_permanent_disagreement_possible :
    let W : WorldStream Bool := WorldStream.const Set.univ
    let eval : Bool → Unit → ℚ := fun b _ => if b then 1 else 0
    let P₁ : Market Unit ℚ := fun _ _ => 1 / 4
    let P₂ : Market Unit ℚ := fun _ _ => 3 / 4
    IsLogicalInductorStream W eval Set.univ P₁ ∧
    IsLogicalInductorStream W eval Set.univ P₂ ∧
    (∀ n : ℕ, |P₁ n () - P₂ n ()| = 1 / 2) := by
  -- Helper: any constant market `p ∈ (0, 1)` on `{false ↦ 0, true ↦ 1}` is unexploitable against
  -- `Set.univ` because the expected wealth under `p · δ_true + (1 - p) · δ_false` is `0`!
  have hunexp : ∀ p : ℚ, 0 < p → p < 1 →
      IsLogicalInductorStream (WorldStream.const (Set.univ : Set Bool))
        (fun b (_ : Unit) => if b then (1 : ℚ) else 0) Set.univ (fun _ _ => p) := by
    intro p hp0 hp1 T _ ⟨⟨B, hB⟩, hunb⟩
    -- Notice `p * worldProfit true N + (1 - p) * worldProfit false N = 0` for every `N`!
    have hexp : ∀ N : ℕ,
        p * worldProfit (fun _ _ => p) (fun b (_ : Unit) => if b then 1 else 0) T true N +
        (1 - p) * worldProfit (fun _ _ => p) (fun b (_ : Unit) => if b then 1 else 0) T false N =
          0 := by
      intro N
      unfold worldProfit
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun n _ => ?_
      unfold dayProfit portfolioProfit
      have hsum : ∀ (f : Unit →₀ ℚ) (g : Unit → ℚ), f.sum (fun u q => q * g u) = f () * g () := by
        intro f g
        rw [Finsupp.sum_fintype _ _ (by intro _; simp)]
        simp
      rw [hsum, hsum]
      simp only [↓reduceIte, Bool.false_eq_true]
      ring
    -- Lower bound in both worlds implies upper bound in both worlds!
    have hlow_t : ∀ N, -B ≤ worldProfit (fun _ _ => p)
        (fun b (_ : Unit) => if b then 1 else 0) T true N :=
      fun N => hB N true trivial
    have hlow_f : ∀ N, -B ≤ worldProfit (fun _ _ => p)
        (fun b (_ : Unit) => if b then 1 else 0) T false N :=
      fun N => hB N false trivial
    -- Pick `M = max (1, (1 - p) * B / p + B / (1 - p) + 1)` to contradict unboundedness!
    let M : ℚ := max ((1 - p) * B / p) (p * B / (1 - p)) + 1
    obtain ⟨N, w, _, hgt⟩ := hunb M
    have h1mp : 0 < 1 - p := sub_pos.mpr hp1
    have hEq := hexp N
    cases w
    · -- `w = false`: `p * (-B) + (1 - p) * prof_false ≤ 0`, so `prof_false ≤ p * B / (1 - p) < M`!
      have hle : (1 - p) * worldProfit (fun _ _ => p)
          (fun b (_ : Unit) => if b then 1 else 0) T false N ≤ p * B := by
        have h1 := mul_le_mul_of_nonneg_left (hlow_t N) (le_of_lt hp0)
        linarith
      have hdiv : worldProfit (fun _ _ => p)
          (fun b (_ : Unit) => if b then 1 else 0) T false N ≤ p * B / (1 - p) :=
        (le_div_iff₀ h1mp).mpr (by linarith)
      have hM : p * B / (1 - p) < M := by
        dsimp only [M]; linarith [le_max_right ((1 - p) * B / p) (p * B / (1 - p))]
      linarith
    · -- `w = true`: `p * prof_true + (1 - p) * (-B) ≤ 0`, so `prof_true ≤ (1 - p) * B / p < M`!
      have hle : p * worldProfit (fun _ _ => p)
          (fun b (_ : Unit) => if b then 1 else 0) T true N ≤ (1 - p) * B := by
        have h1 := mul_le_mul_of_nonneg_left (hlow_f N) (le_of_lt h1mp)
        linarith
      have hdiv : worldProfit (fun _ _ => p)
          (fun b (_ : Unit) => if b then 1 else 0) T true N ≤ (1 - p) * B / p :=
        (le_div_iff₀ hp0).mpr (by linarith)
      have hM : (1 - p) * B / p < M := by
        dsimp only [M]; linarith [le_max_left ((1 - p) * B / p) (p * B / (1 - p))]
      linarith
  refine ⟨hunexp (1 / 4) (by norm_num) (by norm_num),
    hunexp (3 / 4) (by norm_num) (by norm_num), fun _ => by norm_num⟩

/-- Cross-market arbitrage cumulative profit between two publicly announced markets `(P₁, P₂)`:
on each day `n`, the cross-market trader buys `q n` shares of `φ` on Market 1 and sells `q n`
shares of `φ` on Market 2, earning the **world-independent** spread `q n * (P₂ n φ - P₁ n φ)`! -/
def crossMarketArbProfit (P₁ P₂ : Market Φ R) (φ : Φ) (q : ℕ → R) (N : ℕ) : R :=
  ∑ n ∈ Finset.range (N + 1), q n * (P₂ n φ - P₁ n φ)

/-- A coupled pair of markets `(P₁, P₂)` satisfies **Cross-Market No-Arbitrage** on `φ` if no
bounded-position spread trader `q : ℕ → R` (`|q n| ≤ 1`) can accumulate unbounded risk-free
spread profit (with `0 ≤ q n * (P₂ n φ - P₁ n φ)` every day)! -/
def IsCrossMarketNoArb (P₁ P₂ : Market Φ R) (φ : Φ) : Prop :=
  ∀ q : ℕ → R, (∀ n, |q n| ≤ 1) → (∀ n, 0 ≤ q n * (P₂ n φ - P₁ n φ)) →
    ∃ M : R, ∀ N : ℕ, crossMarketArbProfit P₁ P₂ φ q N ≤ M

/-- **LOGICAL INDUCTION NO-TRADE / CROSS-MARKET AUMANN THEOREM
(`lia_cross_market_arbitrage_forces_agreement`)**:
Whenever two publicly announced markets `(P₁, P₂)` satisfy Cross-Market No-Arbitrage on `φ`
(modeling agents willing to trade against each other's prices — Milgrom–Stokey / Aumann No-Trade!),
they MUST asymptotically agree (`∃ N, ∀ n ≥ N, |P₁ n φ - P₂ n φ| < ε`), **even when `φ` is
completely undecided in `W.limit`**! -/
theorem lia_cross_market_arbitrage_forces_agreement (P₁ P₂ : Market Φ R) (φ : Φ)
    (hnoarb : IsCrossMarketNoArb P₁ P₂ φ) (ε : R) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, |P₁ n φ - P₂ n φ| < ε := by
  classical
  -- Construct the sign-matching arbitrage trader `q n = sign(P₂ n φ - P₁ n φ)`!
  let q : ℕ → R := fun n => if P₁ n φ ≤ P₂ n φ then 1 else -1
  have hqb : ∀ n, |q n| ≤ 1 := fun n => by
    dsimp only [q]; split_ifs <;> norm_num
  have hqnn : ∀ n, 0 ≤ q n * (P₂ n φ - P₁ n φ) := fun n => by
    dsimp only [q]; split_ifs with h
    · linarith
    · linarith
  have hqabs : ∀ n, q n * (P₂ n φ - P₁ n φ) = |P₁ n φ - P₂ n φ| := fun n => by
    dsimp only [q]; split_ifs with h
    · rw [one_mul, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
    · have hlt : P₂ n φ < P₁ n φ := lt_of_not_ge h
      rw [neg_one_mul, neg_sub, abs_of_pos (sub_pos.mpr hlt)]
  obtain ⟨M, hM⟩ := hnoarb q hqb hqnn
  -- If `|P₁ n φ - P₂ n φ| ≥ ε` held infinitely often, cumulative risk-free profit would exceed `M`!
  by_contra hinf
  push Not at hinf
  -- Extract a strictly increasing sequence of disagreement days where `|P₁ - P₂| ≥ ε`:
  have hseq : ∀ k : ℕ, ∃ N : ℕ, (k : R) * ε ≤ crossMarketArbProfit P₁ P₂ φ q N := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      simp only [Nat.cast_zero, zero_mul, crossMarketArbProfit, zero_add, Finset.range_one,
        Finset.sum_singleton]
      exact hqnn 0
    | succ k ih =>
      obtain ⟨N, hN⟩ := ih
      obtain ⟨m, hmgt, hmeps⟩ := hinf (N + 1)
      refine ⟨m, ?_⟩
      have hsplit : crossMarketArbProfit P₁ P₂ φ q N + q m * (P₂ m φ - P₁ m φ) ≤
          crossMarketArbProfit P₁ P₂ φ q m := by
        unfold crossMarketArbProfit
        have hsub : insert m (Finset.range (N + 1)) ⊆ Finset.range (m + 1) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with hxm | hx'
          · rw [hxm]; exact Finset.mem_range.mpr (Nat.lt_succ_self m)
          · have hlt := Finset.mem_range.mp hx'
            exact Finset.mem_range.mpr (by omega)
        have hnotmem : m ∉ Finset.range (N + 1) := by
          simp only [Finset.mem_range]; omega
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ => hqnn x
        rw [Finset.sum_insert hnotmem] at hle
        linarith
      rw [hqabs m] at hsplit
      push_cast
      linarith
  -- By Archimedean property, choose `k` with `M < k * ε`, contradiction!
  obtain ⟨k, hk⟩ := exists_nat_gt (M / ε)
  obtain ⟨N, hN⟩ := hseq k
  have hlt : M < (k : R) * ε := (div_lt_iff₀ hε).mp hk
  linarith [hM N]

/-- **FINITE-DAY COMPUTATIONAL DISAGREEMENT BEFORE DEDUCTIVE RESOLUTION
(`lia_finite_day_disagreement_possible`)**:
Consider a `WorldStream` that leaves a claim `φ = ()` unresolved for days `0 ≤ n < D` (both `0`
and `1` plausible) and settles it to `true` (`1`) at day `D`. Then TWO `Set.univ`-unexploitable
Logical Inductors `P₁, P₂` can have **maximal disagreement (`|P₁ n () - P₂ n ()| = 1`) on every
day `n < D`** before both collapsing to `1` at day `D`! -/
theorem lia_finite_day_disagreement_possible (D : ℕ) :
    let W : WorldStream Bool :=
      { atDay := fun n => if n < D then Set.univ else {true}
        anti := fun m n hmn b hb => by
          split_ifs at hb ⊢ with h1 h2
          · exact trivial
          · exact trivial
          · omega
          · exact hb }
    let eval : Bool → Unit → ℚ := fun b _ => if b then 1 else 0
    let P₁ : Market Unit ℚ := fun n _ => if n < D then 0 else 1
    let P₂ : Market Unit ℚ := fun _ _ => 1
    IsLogicalInductorStream W eval Set.univ P₁ ∧
    IsLogicalInductorStream W eval Set.univ P₂ ∧
    (∀ n < D, |P₁ n () - P₂ n ()| = 1) ∧
    (∀ n ≥ D, P₁ n () = P₂ n ()) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- `P₁` is unexploitable against `Set.univ`:
    -- For every `n ≥ D`, in world `true` (`W.atDay n = {true}`), `dayProfit = 0`!
    -- So cumulative profit `worldProfit P₁ eval T true N` is CONSTANT for `N ≥ D`!
    intro T _ ⟨_, hunb⟩
    let M : ℚ := ∑ n ∈ Finset.range D, |T n ()| + 1
    obtain ⟨N, w, hw, hgt⟩ := hunb M
    have hbound : worldProfit (fun n (_ : Unit) => if n < D then (0 : ℚ) else 1)
        (fun b (_ : Unit) => if b then (1 : ℚ) else 0) T w N ≤
        ∑ n ∈ Finset.range D, |T n ()| := by
      unfold worldProfit
      have hterm : ∀ n ∈ Finset.range (N + 1),
          dayProfit (fun k (_ : Unit) => if k < D then (0 : ℚ) else 1)
            (fun b (_ : Unit) => if b then (1 : ℚ) else 0) T w n ≤
          if n < D then |T n ()| else 0 := by
        intro n hn
        have hnN : n ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
        unfold dayProfit portfolioProfit
        have hsum : (T n).sum (fun u q =>
            q * ((if w then (1 : ℚ) else 0) - if n < D then 0 else 1)) =
            T n () * ((if w then (1 : ℚ) else 0) - if n < D then 0 else 1) := by
          rw [Finsupp.sum_fintype _ _ (by intro _; simp)]; simp
        rw [hsum]
        cases w
        · by_cases hlt : n < D
          · simp [hlt]
          · have hND : N < D := by
              by_contra hge
              simp only [hge, ↓reduceIte, Set.mem_singleton_iff, Bool.false_eq_true] at hw
            omega
        · by_cases hlt : n < D
          · simp [hlt, le_abs_self]
          · simp [hlt]
      exact le_trans (Finset.sum_le_sum hterm) (by
        rw [← Finset.sum_filter]
        exact Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2)
          fun _ _ _ => abs_nonneg _)
    linarith
  · -- `P₂ ≡ 1` is unexploitable against `Set.univ`: in world `true`, `dayProfit = 0` ALWAYS,
    -- and wait: what if `w = false` for `N < D`? Cumulative profit over `N < D` is bounded by
    -- `∑_{n < D} |T n ()|`!
    intro T _ ⟨_, hunb⟩
    let M : ℚ := ∑ n ∈ Finset.range D, |T n ()| + 1
    obtain ⟨N, w, hw, hgt⟩ := hunb M
    have hbound : worldProfit (fun _ (_ : Unit) => (1 : ℚ))
        (fun b (_ : Unit) => if b then (1 : ℚ) else 0) T w N ≤
        ∑ n ∈ Finset.range D, |T n ()| := by
      cases w
      · -- `w = false`: `hw : false ∈ (if N < D then Set.univ else {true})` forces `N < D`!
        have hND : N < D := by
          by_contra hge
          simp only [hge, ↓reduceIte, Set.mem_singleton_iff, Bool.false_eq_true] at hw
        unfold worldProfit
        calc ∑ n ∈ Finset.range (N + 1),
              dayProfit (fun _ (_ : Unit) => (1 : ℚ))
                (fun b (_ : Unit) => if b then (1 : ℚ) else 0) T false n
            ≤ ∑ n ∈ Finset.range (N + 1), |T n ()| := by
              refine Finset.sum_le_sum fun n _ => ?_
              unfold dayProfit portfolioProfit
              rw [Finsupp.sum_fintype _ _ (by intro _; simp)]
              simp [neg_le_abs]
          _ ≤ ∑ n ∈ Finset.range D, |T n ()| :=
              Finset.sum_le_sum_of_subset_of_nonneg
                (Finset.range_mono (by omega)) fun _ _ _ => abs_nonneg _
      · -- `w = true`: `dayProfit = 0` for every `n`!
        have hzero : worldProfit (fun _ (_ : Unit) => (1 : ℚ))
            (fun b (_ : Unit) => if b then (1 : ℚ) else 0) T true N = 0 := by
          unfold worldProfit
          refine Finset.sum_eq_zero fun n _ => ?_
          unfold dayProfit portfolioProfit
          rw [Finsupp.sum_fintype _ _ (by intro _; simp)]
          simp
        rw [hzero]
        exact Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  · intro n hn; simp [hn]
  · intro n hn
    have hnot : ¬ n < D := by omega
    simp [hnot]

end LogicalInductionAumann

end Rati.LogicalInduction.EpistemicAgreement
