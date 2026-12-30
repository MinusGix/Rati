/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.PreferenceFoundations

/-!
# Dynamic Commitment, Decision-Tree VOI, Reversible Slack, and Order Boundaries

Extends `Rati.Values.PreferenceFoundations` with menu-level revealed commitment, exact
decision-tree value of information, resolute vs. sophisticated choice, reversible (`ε`-slack and
budgeted) commitment solving the lock-in vs. money-pump tradeoff, and the sharp order-theoretic
boundary between cyclic relations, interval orders / semiorders, and preorders.

100% `ℝ`-free: holds over pure `Type*`, arbitrary `[LinearOrder R]`, or arbitrary linearly
ordered fields `[Field R] [LinearOrder R] [IsStrictOrderedRing R]`.

## Headline Results

1. **Menu-Level Revealed Commitment (§1, `[LinearOrder R]`):**
   * `menuRevealedCone`, `menuRevealedRel`, `menuConeRule`.
   * `exists_completion_iff_menuRevealedCone_nonempty`,
     `menu_revealed_chain_never_strictly_dominated`, `menu_chain_never_strictly_dominated`,
     `menuConeRule_lifts_to_menuRevealedCone`.

2. **Decision-Tree VOI & Resolute vs. Sophisticated Choice (§2):**
   * `blindTree`, `informedTree`, `blindToInformedPlan`, `blindToInformedPlan_lottery`.
   * `blindTree_optVal_le_informedTree_optVal`, `blindTree_optVal_eq_informedTree_optVal_iff`,
     `blindTree_optVal_lt_informedTree_optVal_iff` (analogue of `ValueExtension.margin_pos_iff`).
   * `Plan.IsResoluteUndom`, `Plan.IsResoluteGreatest`, `IsValidFinSel`, `sophisticatedPlan`,
     `DecTree.HasUniqueOpt`, `sophisticatedPlan_isSubtreeOptimal`,
     `sophisticated_eq_resolute_of_uniqueOpt`.
   * `resolute_sophisticated_sep_cone` & `resolute_sophisticated_sep_cyclic`.

3. **Solving Lock-In vs. Pump: `ε`-Slack, Budgeted Commitment, & Regret (§3):**
   * `slackRevealedCone`, `budgetRevealedCone`, `budget_cone_bounded_pump`,
     `slack_cone_bounded_pump`, `slack_cone_bounded_pump_total`, `slack_cone_pump_sharp`,
     `slack_cone_incomp_pump_witness`.
   * `revealedCone_eq_self_iff`, `incomp_strictly_prunes_revealedCone`,
     `slackRevealedCone_eq_self_iff`, `slack_cone_anti_lockin`, `slack_cone_anti_lockin_list`,
     `slack_disarms_foreign_lockin`.
   * `menuRegret`, `menuDisagreementDiam`, `mutual_regret_eq_disagreement`,
     `lockin_regret_le_disagreementDiam`, `surviving_completion_zero_regret`,
     `lockin_forced_regret_pos_iff`.

4. **Arbitrary-Length Cycle Pumps & Interval Orders / Semiorders (§4):**
   * `myopic_cycle_money_pump_general`, `exists_myopic_money_pump_iff_not_acyclic`,
     `exists_myopic_money_pump_iff_undom_empty`.
   * `IsIntervalOrder`, `IsSemiorder`, `IsCompletePreorder.toSemiorder`,
     `undominatedChoice_pathIndependent_of_strictTrans`, `intervalRel`, `thresholdRel`,
     `intervalOrder_not_semiorder_witness`, `thresholdRel_isSemiorder`,
     `thresholdRel_nontrans_indiff_witness`.
-/

namespace Rati.Values

open Rati.Learning Rati.Math

/-! ### §1. Menu-Level Revealed Commitment & Rationalizability (`[LinearOrder R]`) -/

section MenuCommitment

variable {α R : Type*} [LinearOrder R]

/-- Sub-cone of `U₀` consistent with menu history `h : List (Set α × α)` of `(menu, chosen)`
events: every `u` in the cone weakly prefers `chosen` to every option in `menu`. -/
def menuRevealedCone (U₀ : Set (α → R)) (h : List (Set α × α)) : Set (α → R) :=
  {u ∈ U₀ | ∀ e ∈ h, ∀ y ∈ e.1, u y ≤ u e.2}

/-- Embed a pairwise history `(chosen, rejected)` as binary menus `({rejected, chosen}, chosen)`. -/
def pairToMenuHistory (h : List (α × α)) : List (Set α × α) :=
  h.map fun c => ({c.2, c.1}, c.1)

@[simp]
theorem menuRevealedCone_nil (U₀ : Set (α → R)) : menuRevealedCone U₀ [] = U₀ := by
  ext u; simp [menuRevealedCone]

theorem menuRevealedCone_append (U₀ : Set (α → R)) (h₁ h₂ : List (Set α × α)) :
    menuRevealedCone U₀ (h₁ ++ h₂) = menuRevealedCone (menuRevealedCone U₀ h₁) h₂ := by
  ext u
  simp only [menuRevealedCone, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun ⟨hu, h⟩ => ⟨⟨hu, fun e he => h e (Or.inl he)⟩, fun e he => h e (Or.inr he)⟩,
    fun ⟨⟨hu, h1⟩, h2⟩ => ⟨hu, fun e he => he.elim (h1 e) (h2 e)⟩⟩

theorem menuRevealedCone_subset (U₀ : Set (α → R)) (h₁ h₂ : List (Set α × α)) :
    menuRevealedCone U₀ (h₁ ++ h₂) ⊆ menuRevealedCone U₀ h₁ := by
  rw [menuRevealedCone_append]; exact fun _ hu => hu.1

theorem menuRevealedCone_pairToMenuHistory (U₀ : Set (α → R)) (h : List (α × α)) :
    menuRevealedCone U₀ (pairToMenuHistory h) = revealedCone U₀ h := by
  ext u
  simp only [menuRevealedCone, revealedCone, pairToMenuHistory, Set.mem_ofPred_eq, List.mem_map]
  constructor
  · rintro ⟨hu, hall⟩
    exact ⟨hu, fun c hc => hall ({c.2, c.1}, c.1) ⟨c, hc, rfl⟩ c.2 (Or.inl rfl)⟩
  · rintro ⟨hu, hall⟩
    refine ⟨hu, ?_⟩
    rintro _ ⟨c, hc, rfl⟩ y (rfl | rfl)
    · exact hall c hc
    · exact le_rfl

/-- **Exact Menu-History Rationalizability:**
A sound menu history (`e.2 ∈ e.1` for all `e ∈ h`) is rationalizable as `greatestChoice`
under a completion `u ∈ U₀` iff `menuRevealedCone U₀ h` is nonempty. -/
theorem exists_completion_iff_menuRevealedCone_nonempty (U₀ : Set (α → R))
    (h : List (Set α × α)) (hsound : ∀ e ∈ h, e.2 ∈ e.1) :
    (∃ u ∈ U₀, ∀ e ∈ h, e.2 ∈ greatestChoice (valConeLe {u}) e.1) ↔
      (menuRevealedCone U₀ h).Nonempty := by
  constructor
  · rintro ⟨u, hu, hrat⟩
    exact ⟨u, hu, fun e he y hy => (hrat e he).2 y hy u rfl⟩
  · rintro ⟨u, hu, hcone⟩
    refine ⟨u, hu, fun e he => ⟨hsound e he, fun y hy v hv => ?_⟩⟩
    rw [Set.mem_singleton_iff.mp hv]; exact hcone e he y hy

/-- Direct revealed-preference step induced by `h`: `x` was chosen from a menu containing `y`. -/
def menuRevealedRel (h : List (Set α × α)) (y x : α) : Prop :=
  ∃ M : Set α, (M, x) ∈ h ∧ y ∈ M

/-- **General Revealed-Chain Non-Dominance (GARP for Cones):**
Whenever `menuRevealedCone U₀ h` is nonempty, no option `x` is strictly `U₀`-dominated by any
`y` directly or indirectly revealed-worse than `x` along any chain of menus in `h`. -/
theorem menu_revealed_chain_never_strictly_dominated (U₀ : Set (α → R))
    (h : List (Set α × α)) (hcons : (menuRevealedCone U₀ h).Nonempty)
    {y x : α} (hchain : Relation.ReflTransGen (menuRevealedRel h) y x) :
    (∃ u ∈ U₀, u y ≤ u x) ∧ ¬ valConeUniformStrict U₀ x y := by
  obtain ⟨u, huU, hcone⟩ := hcons
  have hle : u y ≤ u x := by
    induction hchain with
    | refl => exact le_rfl
    | @tail b c _ hbc ih =>
      obtain ⟨M, hM, hbM⟩ := hbc
      exact le_trans ih (hcone (M, c) hM b hbM)
  exact ⟨⟨u, huU, hle⟩, fun hdom => (hdom u huU).not_ge hle⟩

/-- Menu history generated by a finite sequence of menu-choice events. -/
def menuChainHistory {m : ℕ} (events : Fin (m + 1) → Set α × α) : List (Set α × α) :=
  (List.finRange (m + 1)).map events

/-- **Sequential Menu-Chain Non-Dominance:**
Along any menu chain where each previous choice remains available in the next menu, keeping
`menuRevealedCone` nonempty guarantees that no later choice `(events j).2` is ever strictly
`U₀`-dominated by ANY option `y` offered (chosen or rejected) in ANY earlier menu `i ≤ j`. -/
theorem menu_chain_never_strictly_dominated (U₀ : Set (α → R)) {m : ℕ}
    (events : Fin (m + 1) → Set α × α)
    (havail : ∀ k : Fin m, (events k.castSucc).2 ∈ (events k.succ).1)
    (hcons : (menuRevealedCone U₀ (menuChainHistory events)).Nonempty)
    {i j : Fin (m + 1)} (hij : i ≤ j) {y : α} (hy : y ∈ (events i).1) :
    (∃ u ∈ U₀, u y ≤ u (events j).2) ∧ ¬ valConeUniformStrict U₀ (events j).2 y := by
  have hmem : ∀ idx : Fin (m + 1), events idx ∈ menuChainHistory events := fun idx =>
    List.mem_map.mpr ⟨idx, List.mem_finRange idx, rfl⟩
  have hstep : ∀ (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1), a ≤ b →
      Relation.ReflTransGen (menuRevealedRel (menuChainHistory events))
        (events ⟨a, ha⟩).2 (events ⟨b, hb⟩).2 := by
    intro a b ha hb hab
    induction b with
    | zero => cases Nat.le_zero.mp hab; exact Relation.ReflTransGen.refl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact Relation.ReflTransGen.refl
      · exact Relation.ReflTransGen.tail
          (ih (Nat.lt_of_succ_lt hb) (Nat.le_of_lt_succ hlt))
          ⟨(events ⟨b + 1, hb⟩).1, hmem ⟨b + 1, hb⟩, havail ⟨b, Nat.lt_of_succ_lt_succ hb⟩⟩
  exact menu_revealed_chain_never_strictly_dominated U₀ _ hcons
    (Relation.ReflTransGen.head ⟨(events i).1, hmem i, hy⟩ (hstep i.1 j.1 i.2 j.2 hij))

/-- History-dependent menu choice rule driven by `menuRevealedCone`. -/
def menuConeRule (U₀ : Set (α → R)) : HistoryRule (Set α × α) α :=
  fun h M => {x ∈ M | ∃ u ∈ menuRevealedCone U₀ h, ∀ y ∈ M, u y ≤ u x}

theorem mem_menuConeRule_iff_append_nonempty (U₀ : Set (α → R))
    (h : List (Set α × α)) (M : Set α) (x : α) :
    x ∈ menuConeRule U₀ h M ↔ x ∈ M ∧ (menuRevealedCone U₀ (h ++ [(M, x)])).Nonempty := by
  rw [menuRevealedCone_append]
  simp only [menuConeRule, menuRevealedCone, Set.mem_ofPred_eq, Set.Nonempty,
    List.mem_singleton, forall_eq]

theorem menuConeRule_isSound (U₀ : Set (α → R)) (h : List (Set α × α)) :
    (menuConeRule U₀ h).IsSound := fun _ _ hx => hx.1

theorem menuConeRule_senAlpha (U₀ : Set (α → R)) (h : List (Set α × α)) :
    (menuConeRule U₀ h).SenAlpha :=
  fun _ _ _ hsub hx₁ ⟨_, u, hu, hmax⟩ => ⟨hx₁, u, hu, fun y hy => hmax y (hsub hy)⟩

theorem menuConeRule_nonemptyOnFin (U₀ : Set (α → R)) (h : List (Set α × α))
    (hne : (menuRevealedCone U₀ h).Nonempty) :
    (menuConeRule U₀ h).NonemptyOnFin := by
  obtain ⟨u, hu⟩ := hne
  intro s hs
  obtain ⟨x, hxs, hxmax⟩ := Finset.exists_max_image s u hs
  exact ⟨x, hxs, u, hu, fun y hy => hxmax y hy⟩

/-- **`menuRevealedCone` Is a Sufficient History Summary (`LiftsThrough`).** -/
theorem menuConeRule_lifts_to_menuRevealedCone (U₀ : Set (α → R)) :
    LiftsThrough (menuConeRule U₀) (menuRevealedCone U₀) :=
  ⟨fun U M => {x ∈ M | ∃ u ∈ U, ∀ y ∈ M, u y ≤ u x}, fun _ => rfl⟩

end MenuCommitment

/-! ### §2. Decision-Tree Exact VOI & Resolute vs. Sophisticated Choice -/

section TreeVOI

variable {X R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Blind decision tree: choose action `j : Fin a` before nature draws state `i : Fin s`. -/
def blindTree {s a : ℕ} (ha : 0 < a) (p : ProbDist (Fin s) R)
    (sub : Fin s → Fin a → DecTree X R) : DecTree X R :=
  .choice ha fun j => .chance p fun i => sub i j

/-- Informed decision tree: nature draws and reveals state `i : Fin s` before choosing `j`. -/
def informedTree {s a : ℕ} (ha : 0 < a) (p : ProbDist (Fin s) R)
    (sub : Fin s → Fin a → DecTree X R) : DecTree X R :=
  .chance p fun i => .choice ha fun j => sub i j

/-- Every blind contingent plan embeds canonically as a constant-action informed plan. -/
def blindToInformedPlan {s a : ℕ} {ha : 0 < a} {p : ProbDist (Fin s) R}
    {sub : Fin s → Fin a → DecTree X R} :
    Plan (blindTree ha p sub) → Plan (informedTree ha p sub)
  | .choice j (.chance _ cont) => .chance p fun i => .choice j (cont i)

/-- Embedding a blind plan into the informed tree preserves its terminal lottery identically. -/
theorem blindToInformedPlan_lottery [Fintype X] [DecidableEq X] {s a : ℕ} {ha : 0 < a}
    {p : ProbDist (Fin s) R} {sub : Fin s → Fin a → DecTree X R}
    (π : Plan (blindTree ha p sub)) :
    (blindToInformedPlan π).lottery = π.lottery := by
  cases π with
  | choice _ cont => cases cont; rfl

/-- **Nonnegative Value of Information on `DecTree`:**
For every scalar utility `u : X → R`, prior `p`, and continuation subtrees `sub`, observing the
chance outcome before choosing never decreases the Bellman optimal value. -/
theorem blindTree_optVal_le_informedTree_optVal {s a : ℕ} (ha : 0 < a)
    (p : ProbDist (Fin s) R) (sub : Fin s → Fin a → DecTree X R) (u : X → R) :
    (blindTree ha p sub).optVal u ≤ (informedTree ha p sub).optVal u := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  simp only [blindTree, informedTree, DecTree.optVal]
  exact finMax_le_iff.mpr fun j =>
    p.expect_mono fun i => le_finMax (fun j' => (sub i j').optVal u) j

/-- **Exact Characterization of Zero Value of Information on `DecTree`:**
`blindTree.optVal u = informedTree.optVal u` iff a single constant action `j₀` maximizes
`(sub i ·).optVal u` on every positive-probability state `i`. -/
theorem blindTree_optVal_eq_informedTree_optVal_iff {s a : ℕ} (ha : 0 < a)
    (p : ProbDist (Fin s) R) (sub : Fin s → Fin a → DecTree X R) (u : X → R) :
    (blindTree ha p sub).optVal u = (informedTree ha p sub).optVal u ↔
      ∃ j₀ : Fin a, ∀ i : Fin s, 0 < p i → ∀ j : Fin a,
        (sub i j).optVal u ≤ (sub i j₀).optVal u := by
  have : Nonempty (Fin a) := ⟨⟨0, ha⟩⟩
  simp only [blindTree, informedTree, DecTree.optVal]
  let M : Fin s → R := fun i => finMax fun j => (sub i j).optVal u
  constructor
  · intro heq
    obtain ⟨j₀, hj₀⟩ := finMax_exists (fun j : Fin a => p.expect fun i => (sub i j).optVal u)
    have hsum0 : ∑ i : Fin s, p i * (M i - (sub i j₀).optVal u) = 0 := by
      change p.expect (fun i => M i - (sub i j₀).optVal u) = 0
      rw [p.expect_sub, ← hj₀, heq, sub_self]
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
      mul_nonneg (p.nonneg i)
        (sub_nonneg.mpr (le_finMax (fun j => (sub i j).optVal u) j₀))).mp hsum0
    refine ⟨j₀, fun i hpi j => ?_⟩
    rcases mul_eq_zero.mp (hzero i (Finset.mem_univ i)) with hp0 | hdiff0
    · exact (hpi.ne' hp0).elim
    · rw [← sub_eq_zero.mp hdiff0]; exact le_finMax (fun j' => (sub i j').optVal u) j
  · rintro ⟨j₀, hj₀⟩
    apply le_antisymm
    · exact finMax_le_iff.mpr fun j => p.expect_mono fun i =>
        le_finMax (fun j' => (sub i j').optVal u) j
    · refine le_trans ?_ (le_finMax (fun j : Fin a => p.expect fun i => (sub i j).optVal u) j₀)
      refine le_of_eq (Finset.sum_congr rfl fun i _ => ?_)
      rcases (p.nonneg i).eq_or_lt with hp0 | hpi
      · simp [← hp0]
      · congr 1
        exact le_antisymm (finMax_le_iff.mpr (hj₀ i hpi))
          (le_finMax (fun j => (sub i j).optVal u) j₀)

/-- **Strict VOI Criterion (`DecTree` analogue of `ValueExtension.margin_pos_iff`):**
Information has strictly positive value iff no constant action maximizes every
positive-probability branch. -/
theorem blindTree_optVal_lt_informedTree_optVal_iff {s a : ℕ} (ha : 0 < a)
    (p : ProbDist (Fin s) R) (sub : Fin s → Fin a → DecTree X R) (u : X → R) :
    (blindTree ha p sub).optVal u < (informedTree ha p sub).optVal u ↔
      ∀ j : Fin a, ∃ i : Fin s, 0 < p i ∧ ∃ j' : Fin a,
        (sub i j).optVal u < (sub i j').optVal u := by
  have hle := blindTree_optVal_le_informedTree_optVal ha p sub u
  rw [lt_iff_le_and_ne, and_iff_right hle, ne_eq,
    blindTree_optVal_eq_informedTree_optVal_iff ha p sub u]
  push Not
  rfl

end TreeVOI

section ResoluteVsSophisticated

variable {X R : Type*} [Fintype X] [Field R] [LinearOrder R]

/-- A finite-menu lottery selector is valid for `rel` if, whenever a nonempty finite menu
contains a `rel`-undominated option, it picks one. -/
def IsValidFinSel (rel : ProbDist X R → ProbDist X R → Prop)
    (sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n) : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (f : Fin n → ProbDist X R),
    (∃ i, ∀ j, ¬ StrictPref rel (f i) (f j)) →
    ∀ j, ¬ StrictPref rel (f (sel hn f)) (f j)

/-- Every binary relation on lotteries admits a valid finite-menu selector (classically). -/
theorem exists_validFinSel (rel : ProbDist X R → ProbDist X R → Prop) :
    ∃ sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n, IsValidFinSel rel sel := by
  classical
  refine ⟨fun {n} hn f =>
    if h : ∃ i : Fin n, ∀ j, ¬ StrictPref rel (f i) (f j) then h.choose else ⟨0, hn⟩, ?_⟩
  intro n hn f hex
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

private lemma strictPref_singleton_coneLe_iff (u : X → R) (p q : ProbDist X R) :
    StrictPref (coneLe {u}) p q ↔ p.expect u < q.expect u := by
  simp only [StrictPref, coneLe, Set.mem_singleton_iff, forall_eq, not_le]
  exact ⟨fun h => h.2, fun h => ⟨h.le, h⟩⟩

/-- For any scalar utility `u`, every valid finite selector picks a `u`-maximizing branch. -/
lemma validFinSel_scalar_max {u : X → R}
    {sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n}
    (hsel : IsValidFinSel (coneLe {u}) sel) {n : ℕ} (hn : 0 < n) (f : Fin n → ProbDist X R) :
    ∀ j : Fin n, (f j).expect u ≤ (f (sel hn f)).expect u := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, hi₀⟩ := finMax_exists (fun i : Fin n => (f i).expect u)
  have hex : ∃ i, ∀ j, ¬ StrictPref (coneLe {u}) (f i) (f j) := by
    refine ⟨i₀, fun j hdom => ?_⟩
    rw [strictPref_singleton_coneLe_iff] at hdom
    exact hdom.not_ge (hi₀ ▸ le_finMax (fun i => (f i).expect u) j)
  intro j
  have hnd := hsel hn f hex j
  rwa [strictPref_singleton_coneLe_iff, not_lt] at hnd

variable [DecidableEq X] [IsStrictOrderedRing R]

private lemma dirac_injective {a b : X} (h : ProbDist.dirac (R := R) a = ProbDist.dirac b) :
    a = b := by
  have ha := congrArg (fun d : ProbDist X R => d a) h
  simp only [ProbDist.dirac_apply, ↓reduceIte] at ha
  by_contra hne
  simp [hne] at ha

/-- A plan `π` is **resolute-undominated** under `rel` if no alternative root plan produces a
lottery that strictly beats `π.lottery`. -/
def Plan.IsResoluteUndom (rel : ProbDist X R → ProbDist X R → Prop)
    {t : DecTree X R} (π : Plan t) : Prop :=
  ∀ π' : Plan t, ¬ StrictPref rel π.lottery π'.lottery

/-- A plan `π` is **resolute-greatest** under `rel` if `π.lottery` weakly beats every root plan. -/
def Plan.IsResoluteGreatest (rel : ProbDist X R → ProbDist X R → Prop)
    {t : DecTree X R} (π : Plan t) : Prop :=
  ∀ π' : Plan t, rel π'.lottery π.lottery

/-- **Sophisticated backward-induction plan** on an arbitrary `DecTree X R`: solve each child
subtree recursively, then apply `sel` to the continuation lotteries at every choice node. -/
def sophisticatedPlan (sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n) :
    (t : DecTree X R) → Plan t
  | .leaf x => .leaf x
  | .choice hn branches =>
    let subPlans := fun j => sophisticatedPlan sel (branches j)
    let i := sel hn (fun j => (subPlans j).lottery)
    .choice i (subPlans i)
  | .chance prob branches =>
    .chance prob (fun i => sophisticatedPlan sel (branches i))

/-- **Backward Induction Achieves `optVal` for Scalar Utilities:**
For any scalar utility `u` and any valid finite selector `sel`, `sophisticatedPlan sel t`
achieves `t.optVal u` at the root and is `IsSubtreeOptimal u`. -/
theorem sophisticatedPlan_isSubtreeOptimal {u : X → R}
    {sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n}
    (hsel : IsValidFinSel (coneLe {u}) sel) :
    ∀ t : DecTree X R,
      (sophisticatedPlan sel t).lottery.expect u = t.optVal u ∧
      (sophisticatedPlan sel t).IsSubtreeOptimal u
  | .leaf x => ⟨by simp [sophisticatedPlan, Plan.lottery, DecTree.optVal], trivial⟩
  | .choice (n := n) hn branches => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have ih := fun j => sophisticatedPlan_isSubtreeOptimal hsel (branches j)
    let subPlans := fun j => sophisticatedPlan sel (branches j)
    let i := sel hn (fun j => (subPlans j).lottery)
    have hmax : ∀ j : Fin n, (branches j).optVal u ≤ (branches i).optVal u := by
      intro j
      have hle := validFinSel_scalar_max hsel hn (fun k => (subPlans k).lottery) j
      change (sophisticatedPlan sel (branches j)).lottery.expect u ≤
        (sophisticatedPlan sel (branches i)).lottery.expect u at hle
      rwa [(ih j).1, (ih i).1] at hle
    have hroot : (subPlans i).lottery.expect u = (DecTree.choice hn branches).optVal u := by
      rw [(ih i).1]
      simp only [DecTree.optVal]
      exact le_antisymm (le_finMax (fun j => (branches j).optVal u) i) (finMax_le_iff.mpr hmax)
    exact ⟨hroot, hroot, (ih i).2⟩
  | .chance prob branches => by
    have ih := fun i => sophisticatedPlan_isSubtreeOptimal hsel (branches i)
    have hroot :
        (prob.bind fun i => (sophisticatedPlan sel (branches i)).lottery).expect u =
          (DecTree.chance prob branches).optVal u := by
      simp only [DecTree.optVal, ProbDist.expect_bind]
      exact prob.expect_congr fun i => (ih i).1
    exact ⟨hroot, hroot, fun i => (ih i).2⟩

/-- For any scalar utility `u`, `sophisticatedPlan sel t` is resolute-greatest and
resolute-undominated. -/
theorem sophisticatedPlan_isResoluteGreatest {u : X → R}
    {sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n}
    (hsel : IsValidFinSel (coneLe {u}) sel) (t : DecTree X R) :
    (sophisticatedPlan sel t).IsResoluteGreatest (coneLe {u}) ∧
    (sophisticatedPlan sel t).IsResoluteUndom (coneLe {u}) := by
  have hval := (sophisticatedPlan_isSubtreeOptimal hsel t).1
  refine ⟨fun π' v hv => ?_, fun π' hdom => ?_⟩
  · rw [Set.mem_singleton_iff.mp hv, hval]; exact π'.expect_lottery_le_optVal u
  · rw [strictPref_singleton_coneLe_iff, hval] at hdom
    exact hdom.not_ge (π'.expect_lottery_le_optVal u)

/-- A plan is resolute-undominated for scalar `u` iff its expected value equals `t.optVal u`. -/
theorem isResoluteUndom_scalar_iff (u : X → R) {t : DecTree X R} (π : Plan t) :
    π.IsResoluteUndom (coneLe {u}) ↔ π.lottery.expect u = t.optVal u := by
  constructor
  · intro hres
    obtain ⟨π', hval', _⟩ := t.exists_subtreeOptimal_plan u
    apply le_antisymm (π.expect_lottery_le_optVal u)
    by_contra hlt
    push Not at hlt
    exact hres π' ((strictPref_singleton_coneLe_iff u _ _).mpr (by rwa [hval']))
  · intro heq π' hdom
    rw [strictPref_singleton_coneLe_iff, heq] at hdom
    exact hdom.not_ge (π'.expect_lottery_le_optVal u)

/-- Structural unique-maximizer condition on `t` for scalar utility `u`: every choice node has a
unique `optVal u`-maximizing branch and every chance node has full support. -/
def DecTree.HasUniqueOpt (u : X → R) : DecTree X R → Prop
  | .leaf _ => True
  | .choice hn branches =>
    (∀ i j, (branches i).optVal u = (DecTree.choice hn branches).optVal u →
            (branches j).optVal u = (DecTree.choice hn branches).optVal u → i = j) ∧
    ∀ i, (branches i).HasUniqueOpt u
  | .chance prob branches =>
    (∀ i, 0 < prob i) ∧ ∀ i, (branches i).HasUniqueOpt u

private theorem eq_of_expect_eq_optVal_of_hasUniqueOpt {u : X → R} :
    ∀ {t : DecTree X R}, t.HasUniqueOpt u →
      ∀ {π₁ π₂ : Plan t},
        π₁.lottery.expect u = t.optVal u →
        π₂.lottery.expect u = t.optVal u →
        π₁ = π₂
  | .leaf _, _, .leaf _, .leaf _, _, _ => rfl
  | .choice (n := n) hn branches, ⟨huniq, hsub⟩, .choice i₁ c₁, .choice i₂ c₂, h1, h2 => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    have hi₁ : (branches i₁).optVal u = (DecTree.choice hn branches).optVal u :=
      le_antisymm (le_finMax (fun j => (branches j).optVal u) i₁)
        (h1 ▸ c₁.expect_lottery_le_optVal u)
    have hi₂ : (branches i₂).optVal u = (DecTree.choice hn branches).optVal u :=
      le_antisymm (le_finMax (fun j => (branches j).optVal u) i₂)
        (h2 ▸ c₂.expect_lottery_le_optVal u)
    have heq_idx : i₁ = i₂ := huniq i₁ i₂ hi₁ hi₂
    subst heq_idx
    have hc : c₁ = c₂ := eq_of_expect_eq_optVal_of_hasUniqueOpt (hsub i₁)
      (by simpa [Plan.lottery, hi₁] using h1) (by simpa [Plan.lottery, hi₁] using h2)
    rw [hc]
  | .chance prob branches, ⟨hsupp, hsub⟩, .chance _ c₁, .chance _ c₂, h1, h2 => by
    have hextract : ∀ (c : ∀ i, Plan (branches i)),
        (prob.bind fun i => (c i).lottery).expect u = (DecTree.chance prob branches).optVal u →
        ∀ i, (c i).lottery.expect u = (branches i).optVal u := by
      intro c hc i
      have hsum0 : ∑ k, prob k * ((branches k).optVal u - (c k).lottery.expect u) = 0 := by
        change prob.expect (fun k => (branches k).optVal u - (c k).lottery.expect u) = 0
        rw [prob.expect_sub]
        simp only [DecTree.optVal, ProbDist.expect_bind] at hc
        rw [hc, sub_self]
      have hnn : ∀ k ∈ Finset.univ,
          0 ≤ prob k * ((branches k).optVal u - (c k).lottery.expect u) :=
        fun k _ => mul_nonneg (prob.nonneg k) (sub_nonneg.mpr ((c k).expect_lottery_le_optVal u))
      rcases mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg hnn).mp hsum0 i (Finset.mem_univ i))
        with hp0 | hdiff0
      · exact ((hsupp i).ne' hp0).elim
      · exact (sub_eq_zero.mp hdiff0).symm
    have hfun : c₁ = c₂ := funext fun i =>
      eq_of_expect_eq_optVal_of_hasUniqueOpt (hsub i) (hextract c₁ h1 i) (hextract c₂ h2 i)
    rw [hfun]

/-- **Resolute = Sophisticated for Unique-Maximizer Scalar Utilities:**
When `t.HasUniqueOpt u`, every resolute-undominated plan coincides *literally* with every
sophisticated backward-induction plan. -/
theorem sophisticated_eq_resolute_of_uniqueOpt {u : X → R} {t : DecTree X R}
    (huniq : t.HasUniqueOpt u)
    {sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist X R) → Fin n}
    (hsel : IsValidFinSel (coneLe {u}) sel)
    {π : Plan t} (hres : π.IsResoluteUndom (coneLe {u})) :
    π = sophisticatedPlan sel t :=
  eq_of_expect_eq_optVal_of_hasUniqueOpt huniq
    ((isResoluteUndom_scalar_iff u π).mp hres)
    (sophisticatedPlan_isSubtreeOptimal hsel t).1

/-- **Separation 1 — Incomplete Cones Separate Resolute from Sophisticated Choice:**
On a 2-state fair-coin `informedTree` with 2-utility cone `U = {u₁, u₂}`, a valid selector's
sophisticated plan is **strictly uniformly `U`-dominated** by a resolute-undominated plan. -/
theorem resolute_sophisticated_sep_cone :
    ∃ (U : Set (Fin 3 → R)) (t : DecTree (Fin 3) R)
      (sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist (Fin 3) R) → Fin n)
      (π_res : Plan t),
      IsValidFinSel (coneLe U) sel ∧
      π_res.IsResoluteUndom (coneLe U) ∧
      coneUniformStrict U (sophisticatedPlan sel t).lottery π_res.lottery ∧
      ¬ (sophisticatedPlan sel t).IsResoluteUndom (coneLe U) := by
  classical
  let u₁ : Fin 3 → R := ![2, 3, 0]
  let u₂ : Fin 3 → R := ![2, 0, 3]
  let U : Set (Fin 3 → R) := {u₁, u₂}
  let p : ProbDist (Fin 2) R :=
    ⟨![(1 / 2 : R), 1 / 2], fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_two]; ring⟩
  let sub : Fin 2 → Fin 2 → DecTree (Fin 3) R :=
    fun s a => .leaf (if a = 0 then 0 else if s = 0 then 1 else 2)
  let sel : ∀ {n : ℕ}, 0 < n → (Fin n → ProbDist (Fin 3) R) → Fin n := fun {n} hn f =>
    if h1 : ∃ i : Fin n, i.1 = 1 ∧ ∀ j, ¬ StrictPref (coneLe U) (f i) (f j) then h1.choose
    else if h : ∃ i : Fin n, ∀ j, ¬ StrictPref (coneLe U) (f i) (f j) then h.choose
    else ⟨0, hn⟩
  have hsel : IsValidFinSel (coneLe U) sel := by
    intro n hn f hex; dsimp only [sel]; split_ifs with h1
    · exact h1.choose_spec.2
    · exact hex.choose_spec
  have hpick : ∀ s : Fin 2,
      sel (by decide : 0 < 2) (fun a => (sophisticatedPlan sel (sub s a)).lottery) = 1 := by
    intro s
    have hnd : ∀ j : Fin 2, ¬ StrictPref (coneLe U)
        ((sophisticatedPlan sel (sub s 1)).lottery)
        ((sophisticatedPlan sel (sub s j)).lottery) := by
      intro j hdom
      fin_cases j
      · fin_cases s
        · have h := hdom.1 u₁ (by simp [U])
          simp only [sub, sophisticatedPlan, Plan.lottery, expect_dirac,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, u₁] at h
          norm_num at h
        · have h := hdom.1 u₂ (by simp [U])
          simp only [sub, sophisticatedPlan, Plan.lottery, expect_dirac,
            show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte, u₂] at h
          norm_num at h
      · exact hdom.2 hdom.1
    have h1 : ∃ i : Fin 2, i.1 = 1 ∧ ∀ j, ¬ StrictPref (coneLe U)
        ((sophisticatedPlan sel (sub s i)).lottery)
        ((sophisticatedPlan sel (sub s j)).lottery) := ⟨1, rfl, hnd⟩
    dsimp only [sel]
    split_ifs with h
    · exact Fin.ext h.choose_spec.1
    · exact (h h1).elim
  let π_res : Plan (informedTree (by decide : 0 < 2) p sub) :=
    .chance p fun _ => .choice 0 (.leaf 0)
  have hres_exp : ∀ u ∈ U, π_res.lottery.expect u = 2 := by
    intro u hu
    have hl : π_res.lottery.expect u = u 0 := by
      change (p.bind fun _ => ProbDist.dirac 0).expect u = u 0
      rw [ProbDist.expect_bind]
      simp
    rw [hl]; rcases hu with rfl | rfl <;> simp [u₁, u₂]
  have hsoph_exp : ∀ u ∈ U,
      (sophisticatedPlan sel (informedTree (by decide : 0 < 2) p sub)).lottery.expect u =
        (3 / 2 : R) := by
    intro u hu
    have hbr : ∀ s : Fin 2,
        (sophisticatedPlan sel (DecTree.choice (by decide : 0 < 2) (sub s))).lottery =
          ProbDist.dirac (if s = 0 then 1 else 2) := by
      intro s
      change (sophisticatedPlan sel (sub s (sel (by decide : 0 < 2)
        (fun a => (sophisticatedPlan sel (sub s a)).lottery)))).lottery = _
      rw [hpick s]; simp [sub, sophisticatedPlan, Plan.lottery]
    have hval :
        (sophisticatedPlan sel (informedTree (by decide : 0 < 2) p sub)).lottery.expect u =
          p 0 * u 1 + p 1 * u 2 := by
      change (p.bind fun s => (sophisticatedPlan sel
        (DecTree.choice (by decide : 0 < 2) (sub s))).lottery).expect u = _
      rw [ProbDist.expect_bind]
      simp_rw [hbr, expect_dirac]
      simp [ProbDist.expect, Fin.sum_univ_two]
    rw [hval]; rcases hu with rfl | rfl <;> (simp [p, u₁, u₂]; ring)
  have hdom : coneUniformStrict U
      (sophisticatedPlan sel (informedTree (by decide : 0 < 2) p sub)).lottery π_res.lottery := by
    intro u hu; rw [hsoph_exp u hu, hres_exp u hu]; norm_num
  have hres_undom : π_res.IsResoluteUndom (coneLe U) := by
    intro π' hstrict
    have hform : ∃ a₀ a₁ : Fin 2, ∀ u, π'.lottery.expect u =
        (1 / 2 : R) * u (if a₀ = 0 then 0 else 1) +
          (1 / 2 : R) * u (if a₁ = 0 then 0 else 2) := by
      cases π' with
      | chance _ cont =>
        have hbr : ∀ s : Fin 2, ∃ a : Fin 2, (cont s).lottery =
            ProbDist.dirac (if a = 0 then 0 else if s = 0 then 1 else 2) := fun s => by
          cases cont s with | choice a c => cases c; exact ⟨a, rfl⟩
        obtain ⟨a₀, ha₀⟩ := hbr 0
        obtain ⟨a₁, ha₁⟩ := hbr 1
        refine ⟨a₀, a₁, fun u => ?_⟩
        calc (Plan.chance p cont).lottery.expect u
            = p.expect fun s => (cont s).lottery.expect u := ProbDist.expect_bind _ _ _
          _ = p 0 * (cont 0).lottery.expect u + p 1 * (cont 1).lottery.expect u := by
              simp [ProbDist.expect, Fin.sum_univ_two]
          _ = _ := by rw [ha₀, ha₁, expect_dirac, expect_dirac]; simp [p]
    obtain ⟨a₀, a₁, hπ'⟩ := hform
    have hle1 : 2 ≤ (1 / 2 : R) * u₁ (if a₀ = 0 then 0 else 1) +
        (1 / 2 : R) * u₁ (if a₁ = 0 then 0 else 2) := by
      have h := hstrict.1 u₁ (by simp [U])
      rwa [hres_exp u₁ (by simp [U]), hπ' u₁] at h
    have hle2 : 2 ≤ (1 / 2 : R) * u₂ (if a₀ = 0 then 0 else 1) +
        (1 / 2 : R) * u₂ (if a₁ = 0 then 0 else 2) := by
      have h := hstrict.1 u₂ (by simp [U])
      rwa [hres_exp u₂ (by simp [U]), hπ' u₂] at h
    fin_cases a₀ <;> fin_cases a₁
    · refine hstrict.2 fun u hu => ?_
      rw [hres_exp u hu, hπ' u]; rcases hu with rfl | rfl <;> (simp [u₁, u₂]; linarith)
    · norm_num [u₁] at hle1
    · norm_num [u₂] at hle2
    · norm_num [u₁] at hle1
  exact ⟨U, informedTree (by decide : 0 < 2) p sub, sel, π_res, hsel, hres_undom, hdom,
    fun h => h π_res (coneUniformStrict_imp_strict ⟨u₁, by simp [U]⟩ hdom)⟩

/-- **Separation 2 — Cyclic Relations Separate Resolute from Sophisticated Choice:**
On `offerChain 0 [1] 2` under the strict 3-cycle `0 ≺ 1 ≺ 2 ≺ 0`, EVERY valid selector yields
`ProbDist.dirac 0`, whereas NO resolute-undominated plan exists. -/
theorem resolute_sophisticated_sep_cyclic :
    ∃ (rel : ProbDist (Fin 3) R → ProbDist (Fin 3) R → Prop) (t : DecTree (Fin 3) R),
      (∃ sel, IsValidFinSel rel sel) ∧
      (∀ sel, IsValidFinSel rel sel → (sophisticatedPlan sel t).lottery = ProbDist.dirac 0) ∧
      (∀ π : Plan t, ¬ π.IsResoluteUndom rel) := by
  let rel : ProbDist (Fin 3) R → ProbDist (Fin 3) R → Prop := fun p q =>
    (p = ProbDist.dirac 0 ∧ q = ProbDist.dirac 1) ∨
    (p = ProbDist.dirac 1 ∧ q = ProbDist.dirac 2) ∨
    (p = ProbDist.dirac 2 ∧ q = ProbDist.dirac 0)
  have hne : ∀ a b : Fin 3, a ≠ b → ProbDist.dirac (R := R) a ≠ ProbDist.dirac b :=
    fun _ _ hab h => hab (dirac_injective h)
  have h01 : StrictPref rel (ProbDist.dirac 0) (ProbDist.dirac 1) :=
    ⟨Or.inl ⟨rfl, rfl⟩, by rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> exact hne _ _ (by decide) h⟩
  have h12 : StrictPref rel (ProbDist.dirac 1) (ProbDist.dirac 2) :=
    ⟨Or.inr (Or.inl ⟨rfl, rfl⟩),
      by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> exact hne _ _ (by decide) h⟩
  have h20 : StrictPref rel (ProbDist.dirac 2) (ProbDist.dirac 0) :=
    ⟨Or.inr (Or.inr ⟨rfl, rfl⟩),
      by rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact hne _ _ (by decide) h⟩
  refine ⟨rel, offerChain (0 : Fin 3) [1] 2, exists_validFinSel rel, ?_, ?_⟩
  · intro sel hsel
    have hbin : ∀ {f : Fin 2 → ProbDist (Fin 3) R} {w l : Fin 2}, w ≠ l →
        StrictPref rel (f l) (f w) → sel (by decide : 0 < 2) f = w := by
      intro f w l hwl hlw
      have hex : ∃ i : Fin 2, ∀ j, ¬ StrictPref rel (f i) (f j) := by
        refine ⟨w, fun j hdom => ?_⟩
        by_cases hj : j = w
        · subst hj; exact strictPref_irrefl _ hdom
        · have hjl : j = l := by omega
          subst hjl; exact hlw.2 hdom.1
      have hnd := hsel (by decide : 0 < 2) f hex w
      by_contra hne_w
      have hsel_l : sel (by decide : 0 < 2) f = l := by omega
      rw [hsel_l] at hnd; exact hnd hlw
    have hinner :
        (sophisticatedPlan sel (offerChain (R := R) (1 : Fin 3) [] 2)).lottery =
          ProbDist.dirac 2 := by
      let f : Fin 2 → ProbDist (Fin 3) R :=
        fun j => (sophisticatedPlan sel (![DecTree.leaf (1 : Fin 3), DecTree.leaf 2] j)).lottery
      change f (sel (by decide : 0 < 2) f) = ProbDist.dirac 2
      rw [hbin (w := 1) (l := 0) (by decide) h12]; rfl
    let g : Fin 2 → ProbDist (Fin 3) R :=
      fun j => (sophisticatedPlan sel (![DecTree.leaf (0 : Fin 3), offerChain 1 [] 2] j)).lottery
    change g (sel (by decide : 0 < 2) g) = ProbDist.dirac 0
    have hg0 : g 0 = ProbDist.dirac 0 := rfl
    have hg1 : g 1 = ProbDist.dirac 2 := hinner
    have h20' : StrictPref rel (g 1) (g 0) := by rw [hg0, hg1]; exact h20
    rw [hbin (w := 0) (l := 1) (by decide) h20']; rfl
  · intro π hres
    let π0 : Plan (offerChain (R := R) (0 : Fin 3) [1] 2) := .choice 0 (.leaf 0)
    let π1 : Plan (offerChain (R := R) (0 : Fin 3) [1] 2) := .choice 1 (.choice 0 (.leaf 1))
    let π2 : Plan (offerChain (R := R) (0 : Fin 3) [1] 2) := .choice 1 (.choice 1 (.leaf 2))
    cases π with
    | choice i c =>
      fin_cases i
      · cases c; exact hres π1 h01
      · cases c with
        | choice j c' =>
          fin_cases j
          · cases c'; exact hres π2 h12
          · cases c'; exact hres π0 h20

end ResoluteVsSophisticated

/-! ### §3. Solving the Lock-In vs. Pump Tradeoff: `ε`-Slack & Safe Tie-Breaking -/

section SlackBasic

variable {α R : Type*} [Field R] [LinearOrder R]

/-- Soft (`ε`-slack) revealed cone: completions `u ∈ U₀` for which every recorded pairwise
commitment `(chosen, rejected)` loses at most `ε` (`u rejected ≤ u chosen + ε`). -/
def slackRevealedCone (U₀ : Set (α → R)) (ε : R) (h : List (α × α)) : Set (α → R) :=
  {u ∈ U₀ | ∀ c ∈ h, u c.2 ≤ u c.1 + ε}

/-- Per-step budgeted revealed cone: each commitment `(chosen, rejected, budget)` allows slack
at most `budget` (`u rejected ≤ u chosen + budget`). -/
def budgetRevealedCone (U₀ : Set (α → R)) (h : List (α × α × R)) : Set (α → R) :=
  {u ∈ U₀ | ∀ c ∈ h, u c.2.1 ≤ u c.1 + c.2.2}

/-- Per-step budgeted trajectory history `[(traj (k+1), traj k, b k)]`. -/
def budgetStepHistory {m : ℕ} (traj : Fin (m + 1) → α) (b : Fin m → R) : List (α × α × R) :=
  (List.finRange m).map fun k => (traj k.succ, traj k.castSucc, b k)

@[simp]
theorem slackRevealedCone_zero (U₀ : Set (α → R)) (h : List (α × α)) :
    slackRevealedCone U₀ 0 h = revealedCone U₀ h := by
  ext u; simp [slackRevealedCone, revealedCone]

theorem slackRevealedCone_append (U₀ : Set (α → R)) (ε : R) (h₁ h₂ : List (α × α)) :
    slackRevealedCone U₀ ε (h₁ ++ h₂) = slackRevealedCone (slackRevealedCone U₀ ε h₁) ε h₂ := by
  ext u
  simp only [slackRevealedCone, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun ⟨hu, h⟩ => ⟨⟨hu, fun c hc => h c (Or.inl hc)⟩, fun c hc => h c (Or.inr hc)⟩,
    fun ⟨⟨hu, h1⟩, h2⟩ => ⟨hu, fun c hc => hc.elim (h1 c) (h2 c)⟩⟩

theorem slackRevealedCone_subset (U₀ : Set (α → R)) (ε : R) (h₁ h₂ : List (α × α)) :
    slackRevealedCone U₀ ε (h₁ ++ h₂) ⊆ slackRevealedCone U₀ ε h₁ := by
  rw [slackRevealedCone_append]; exact fun _ hu => hu.1

/-- **Exact Characterization of Rigid Cone-Neutral Choices:**
Under rigid commitment (`ε = 0`), choosing `x` over `y` leaves `U_H` unpruned iff `x` already
unanimously weakly dominates `y` (Bewley dominance). -/
theorem revealedCone_eq_self_iff {β S : Type*} [LinearOrder S] (U_H : Set (β → S)) (x y : β) :
    revealedCone U_H [(x, y)] = U_H ↔ valConeLe U_H y x := by
  constructor
  · intro heq u hu
    have hmem : u ∈ revealedCone U_H [(x, y)] := by rwa [heq]
    exact hmem.2 (x, y) (by simp)
  · intro hdom; ext u
    simp only [revealedCone, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
      and_iff_left_iff_imp]
    exact fun hu => hdom u hu

/-- **Rigid Commitment Strictly Prunes on Every Incomparable Tie-Break** (the structural root
cause of `foreign_tiebreak_early_lockin`). -/
theorem incomp_strictly_prunes_revealedCone {β S : Type*} [LinearOrder S]
    (U_H : Set (β → S)) {x y : β} (hincomp : Incomp (valConeLe U_H) x y) :
    revealedCone U_H [(x, y)] ⊂ U_H :=
  ssubset_iff_subset_ne.mpr ⟨fun _ hu => hu.1, fun heq =>
    hincomp.2 ((revealedCone_eq_self_iff U_H x y).mp heq)⟩

/-- **Exact Characterization of `ε`-Slack Cone-Neutral Choices:**
Under `ε`-slack commitment, choosing `x` over `y` leaves `U_H` completely unpruned iff every
`u ∈ U_H` has adverse stake `u y ≤ u x + ε`. -/
theorem slackRevealedCone_eq_self_iff (U_H : Set (α → R)) (ε : R) (x y : α) :
    slackRevealedCone U_H ε [(x, y)] = U_H ↔ ∀ u ∈ U_H, u y ≤ u x + ε := by
  constructor
  · intro heq u hu
    have hmem : u ∈ slackRevealedCone U_H ε [(x, y)] := by rwa [heq]
    exact hmem.2 (x, y) (by simp)
  · intro hbound; ext u
    simp only [slackRevealedCone, Set.mem_ofPred_eq, List.mem_singleton, forall_eq,
      and_iff_left_iff_imp]
    exact fun hu => hbound u hu

end SlackBasic

section SlackAndRegret

variable {α R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem slackRevealedCone_mono_eps (U₀ : Set (α → R)) {ε₁ ε₂ : R} (hε : ε₁ ≤ ε₂)
    (h : List (α × α)) :
    slackRevealedCone U₀ ε₁ h ⊆ slackRevealedCone U₀ ε₂ h :=
  fun _ ⟨hu, hc⟩ => ⟨hu, fun c hcm => le_trans (hc c hcm) (add_le_add_right hε _)⟩

/-- **General Per-Step Budgeted Bounded-Pump Theorem:**
Over any `m`-step trajectory keeping `budgetRevealedCone U₀ (budgetStepHistory traj b)`
nonempty, for every `i ≤ j`, some `u ∈ U₀` bounds the net loss by `∑_{i ≤ k < j} b k`. -/
theorem budget_cone_bounded_pump (U₀ : Set (α → R)) {m : ℕ}
    (traj : Fin (m + 1) → α) (b : Fin m → R)
    (hcons : (budgetRevealedCone U₀ (budgetStepHistory traj b)).Nonempty)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    let B : R := ∑ k ∈ Finset.univ.filter (fun k : Fin m => i.1 ≤ k.1 ∧ k.1 < j.1), b k
    (∃ u ∈ U₀, u (traj i) ≤ u (traj j) + B) ∧
    ¬ (∀ u ∈ U₀, u (traj j) + B < u (traj i)) := by
  obtain ⟨u, huU, hstep⟩ := hcons
  have hbound : ∀ (a c : ℕ) (ha : a < m + 1) (hc : c < m + 1), a ≤ c →
      u (traj ⟨a, ha⟩) ≤ u (traj ⟨c, hc⟩) +
        ∑ k ∈ Finset.univ.filter (fun k : Fin m => a ≤ k.1 ∧ k.1 < c), b k := by
    intro a c ha hc hac
    induction c with
    | zero => cases Nat.le_zero.mp hac; simp
    | succ c ih =>
      rcases Nat.eq_or_lt_of_le hac with rfl | hlt
      · have hemp : Finset.univ.filter (fun k : Fin m => c + 1 ≤ k.1 ∧ k.1 < c + 1) = ∅ := by
          ext k; simp
        rw [hemp, Finset.sum_empty, add_zero]
      · have hc' : c < m + 1 := Nat.lt_of_succ_lt hc
        have hk : c < m := Nat.lt_of_succ_lt_succ hc
        have hprev := ih hc' (Nat.le_of_lt_succ hlt)
        have hsc : u (traj ⟨c, hc'⟩) ≤ u (traj ⟨c + 1, hc⟩) + b ⟨c, hk⟩ :=
          hstep _ (List.mem_map.mpr ⟨⟨c, hk⟩, List.mem_finRange _, rfl⟩)
        have hfilt :
            Finset.univ.filter (fun k : Fin m => a ≤ k.1 ∧ k.1 < c + 1) =
              insert ⟨c, hk⟩ (Finset.univ.filter (fun k : Fin m => a ≤ k.1 ∧ k.1 < c)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnm : ⟨c, hk⟩ ∉ Finset.univ.filter (fun k : Fin m => a ≤ k.1 ∧ k.1 < c) := by simp
        rw [hfilt, Finset.sum_insert hnm]
        linarith
  have hle := hbound i.1 j.1 i.2 j.2 hij
  exact ⟨⟨u, huU, hle⟩, fun hdom => (hdom u huU).not_ge hle⟩

/-- **General Uniform-`ε` Bounded-Pump Theorem:**
Over any `m`-step trajectory keeping `slackRevealedCone U₀ ε (stepHistory traj)` nonempty,
for any `i ≤ j`, some `u ∈ U₀` satisfies `u (traj i) ≤ u (traj j) + (j - i) * ε`, forbidding
strict `U₀`-dominated loss beyond `(j - i) * ε`. -/
theorem slack_cone_bounded_pump (U₀ : Set (α → R)) (ε : R) {m : ℕ}
    (traj : Fin (m + 1) → α)
    (hcons : (slackRevealedCone U₀ ε (stepHistory traj)).Nonempty)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    (∃ u ∈ U₀, u (traj i) ≤ u (traj j) + ((j.1 - i.1 : ℕ) : R) * ε) ∧
    ¬ (∀ u ∈ U₀, u (traj j) + ((j.1 - i.1 : ℕ) : R) * ε < u (traj i)) := by
  have hbcons : (budgetRevealedCone U₀ (budgetStepHistory traj (fun _ => ε))).Nonempty := by
    obtain ⟨u, huU, hstep⟩ := hcons
    refine ⟨u, huU, fun c hc => ?_⟩
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    exact hstep _ (List.mem_map.mpr ⟨k, List.mem_finRange k, rfl⟩)
  have h := budget_cone_bounded_pump U₀ traj (fun _ => ε) hbcons hij
  have hcard : (Finset.univ.filter (fun k : Fin m => i.1 ≤ k.1 ∧ k.1 < j.1)).card = j.1 - i.1 := by
    rw [← Nat.card_Ico i.1 j.1]
    refine Finset.card_bij (fun k _ => k.1)
      (fun k hk => Finset.mem_Ico.mpr (Finset.mem_filter.mp hk).2)
      (fun _ _ _ _ hab => Fin.ext hab)
      (fun n hn => ?_)
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hn
    exact ⟨⟨n, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1, h2⟩, rfl⟩
  have hsum : (∑ _k ∈ Finset.univ.filter (fun k : Fin m => i.1 ≤ k.1 ∧ k.1 < j.1), ε) =
      ((j.1 - i.1 : ℕ) : R) * ε := by
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  simpa only [hsum] using h

/-- Endpoint corollary: total loss over `m` steps cannot strictly exceed `m * ε` across `U₀`. -/
theorem slack_cone_bounded_pump_total (U₀ : Set (α → R)) (ε : R) {m : ℕ}
    (traj : Fin (m + 1) → α)
    (hcons : (slackRevealedCone U₀ ε (stepHistory traj)).Nonempty) :
    (∃ u ∈ U₀, u (traj 0) ≤ u (traj (Fin.last m)) + (m : R) * ε) ∧
    ¬ (∀ u ∈ U₀, u (traj (Fin.last m)) + (m : R) * ε < u (traj 0)) := by
  simpa only [Fin.val_last, Fin.val_zero, Nat.sub_zero] using
    slack_cone_bounded_pump U₀ ε traj hcons (Fin.zero_le (Fin.last m))

/-- **Exact Sharpness of `slack_cone_bounded_pump`:**
For any `m : ℕ` and `ε : R`, there exists a nonempty cone `U₀` and `m`-step trajectory keeping
`slackRevealedCone U₀ ε` nonempty whose exact loss equals `(j - i) * ε` (and total loss `m * ε`)
for every `u ∈ U₀`. -/
theorem slack_cone_pump_sharp (m : ℕ) (ε : R) :
    ∃ (U₀ : Set (Fin (m + 1) → R)) (traj : Fin (m + 1) → Fin (m + 1)),
      U₀.Nonempty ∧
      (slackRevealedCone U₀ ε (stepHistory traj)).Nonempty ∧
      ∀ u ∈ U₀,
        u (traj 0) - u (traj (Fin.last m)) = (m : R) * ε ∧
        ∀ {i j : Fin (m + 1)}, i ≤ j →
          u (traj i) - u (traj j) = ((j.1 - i.1 : ℕ) : R) * ε := by
  let u₀ : Fin (m + 1) → R := fun k => -((k.1 : R) * ε)
  refine ⟨{u₀}, id, ⟨u₀, rfl⟩, ⟨u₀, rfl, fun c hc => ?_⟩, fun u hu => ?_⟩
  · obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
    simp only [id, u₀, Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]; linarith
  · rw [Set.mem_singleton_iff.mp hu]
    refine ⟨by simp [u₀], fun {i j} hij => ?_⟩
    have hsub : ((j.1 - i.1 : ℕ) : R) = (j.1 : R) - (i.1 : R) := Nat.cast_sub hij
    simp only [id, u₀, hsub]; ring

/-- **Incomparable-Step Slack Pump Witness:**
Even when every step is genuinely `valConeLe U₀`-incomparable for a 2-utility cone `{u₁, u₂}`,
slack `ε > 0` allows a `2k`-step trajectory preserving `slackRevealedCone U₀ ε = U₀` while
uniformly losing `k * (ε - δ)` for any `0 < δ < ε`. -/
theorem slack_cone_incomp_pump_witness (k : ℕ) {ε δ : R} (hδ : 0 < δ) (hδε : δ < ε) :
    ∃ (U₀ : Set (Fin (2 * k + 1) → R)) (traj : Fin (2 * k + 1) → Fin (2 * k + 1)),
      slackRevealedCone U₀ ε (stepHistory traj) = U₀ ∧
      (∀ t : Fin (2 * k), Incomp (valConeLe U₀) (traj t.castSucc) (traj t.succ)) ∧
      (∀ u ∈ U₀, u (traj 0) - u (traj (Fin.last (2 * k))) = (k : R) * (ε - δ)) := by
  let u₁ : Fin (2 * k + 1) → R := fun t =>
    ((t.1 / 2 : ℕ) : R) * (δ - ε) + if t.1 % 2 = 1 then δ else 0
  let u₂ : Fin (2 * k + 1) → R := fun t =>
    ((t.1 / 2 : ℕ) : R) * (δ - ε) + if t.1 % 2 = 1 then -ε else 0
  let U₀ : Set (Fin (2 * k + 1) → R) := {u₁, u₂}
  have hstep : ∀ t : Fin (2 * k),
      (t.1 % 2 = 0 → u₁ t.succ - u₁ t.castSucc = δ ∧ u₂ t.succ - u₂ t.castSucc = -ε) ∧
      (t.1 % 2 = 1 → u₁ t.succ - u₁ t.castSucc = -ε ∧ u₂ t.succ - u₂ t.castSucc = δ) := by
    intro t
    refine ⟨fun hev => ?_, fun hodd => ?_⟩
    · have h1 : (t.1 + 1) / 2 = t.1 / 2 := by omega
      have h2 : (t.1 + 1) % 2 = 1 := by omega
      simp only [u₁, u₂, Fin.val_succ, Fin.val_castSucc, h1, h2, hev, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide]
      constructor <;> ring
    · have h1 : (t.1 + 1) / 2 = t.1 / 2 + 1 := by omega
      have h2 : (t.1 + 1) % 2 = 0 := by omega
      simp only [u₁, u₂, Fin.val_succ, Fin.val_castSucc, h1, h2, hodd, ↓reduceIte,
        show (0 : ℕ) ≠ 1 by decide, Nat.cast_add, Nat.cast_one]
      constructor <;> ring
  refine ⟨U₀, id, ?_, ?_, ?_⟩
  · ext u
    simp only [slackRevealedCone, Set.mem_ofPred_eq, and_iff_left_iff_imp]
    intro hu c hc
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hc
    rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hodd
    · obtain ⟨h1, h2⟩ := (hstep t).1 hev
      rcases hu with rfl | rfl <;> dsimp only [id] <;> linarith
    · obtain ⟨h1, h2⟩ := (hstep t).2 hodd
      rcases hu with rfl | rfl <;> dsimp only [id] <;> linarith
  · intro t
    rcases Nat.mod_two_eq_zero_or_one t.1 with hev | hodd
    · obtain ⟨h1, h2⟩ := (hstep t).1 hev
      exact ⟨fun h => by have := h u₂ (by simp [U₀]); dsimp only [id] at this; linarith,
        fun h => by have := h u₁ (by simp [U₀]); dsimp only [id] at this; linarith⟩
    · obtain ⟨h1, h2⟩ := (hstep t).2 hodd
      exact ⟨fun h => by have := h u₁ (by simp [U₀]); dsimp only [id] at this; linarith,
        fun h => by have := h u₂ (by simp [U₀]); dsimp only [id] at this; linarith⟩
  · intro u hu
    have h1 : (2 * k) / 2 = k := by omega
    have h2 : (2 * k) % 2 = 0 := by omega
    rcases hu with rfl | rfl <;>
      · simp only [id, u₁, u₂, Fin.val_zero, Fin.val_last, h1, h2, Nat.zero_div, Nat.cast_zero,
          zero_mul, Nat.zero_mod, show (0 : ℕ) ≠ 1 by decide, ↓reduceIte, add_zero]
        ring

/-- **Anti-Lock-In Theorem:**
Any low-stakes tie-break with `|u x - u y| ≤ ε` for all `u ∈ U_H` preserves the ENTIRE human
cone under `ε`-slack commitment, regardless of which option is chosen. -/
theorem slack_cone_anti_lockin (U_H : Set (α → R)) (ε : R) {x y : α}
    (hlow : ∀ u ∈ U_H, |u x - u y| ≤ ε) :
    slackRevealedCone U_H ε [(y, x)] = U_H ∧
    slackRevealedCone U_H ε [(x, y)] = U_H := by
  rw [slackRevealedCone_eq_self_iff, slackRevealedCone_eq_self_iff]
  exact ⟨fun u hu => by linarith [(abs_le.mp (hlow u hu)).2],
    fun u hu => by linarith [(abs_le.mp (hlow u hu)).1]⟩

/-- Multi-step anti-lock-in: any list of `≤ ε`-stakes tie-breaks leaves `U_H` intact. -/
theorem slack_cone_anti_lockin_list (U_H : Set (α → R)) (ε : R) (h : List (α × α))
    (hlow : ∀ c ∈ h, ∀ u ∈ U_H, |u c.1 - u c.2| ≤ ε) :
    slackRevealedCone U_H ε h = U_H := by
  ext u
  simp only [slackRevealedCone, Set.mem_ofPred_eq, and_iff_left_iff_imp]
  exact fun hu c hc => by linarith [(abs_le.mp (hlow c hc u hu)).1]

/-- **Slack Commitment Completely Disarms `foreign_tiebreak_early_lockin`:**
On the exact `U_H = {u₁, u₂}` from `PreferenceFoundations.foreign_tiebreak_early_lockin`,
rigid commitment (`ε = 0`) prunes `u₁` after the unit-stakes tie-break `1` over `0`, whereas
unit-slack commitment (`ε = 1`) preserves `U_H`, keeps `2` vs. `3` incomparable, and keeps `2`
admissible — preventing arbitrarily large lock-in regret `M`. -/
theorem slack_disarms_foreign_lockin (M : R) (hM : 0 < M) :
    ∃ (U_H : Set (Fin 4 → R)) (u₁ u₂ : Fin 4 → R),
      U_H = {u₁, u₂} ∧
      Incomp (valConeLe U_H) 0 1 ∧
      (∀ u ∈ U_H, |u 0 - u 1| ≤ 1) ∧
      revealedCone U_H [(1, 0)] = {u₂} ∧
      slackRevealedCone U_H 1 [(1, 0)] = U_H ∧
      Incomp (valConeLe (slackRevealedCone U_H 1 [(1, 0)])) 2 3 ∧
      slackRevealedCone U_H 1 [(1, 0), (2, 3)] = U_H ∧
      u₁ 2 - u₁ 3 = M := by
  let u₁ : Fin 4 → R := ![1, 0, M, 0]
  let u₂ : Fin 4 → R := ![0, 1, 0, 1]
  let U_H : Set (Fin 4 → R) := {u₁, u₂}
  have hlow01 : ∀ u ∈ U_H, |u 0 - u 1| ≤ 1 := fun u hu => by
    rcases hu with rfl | rfl <;> simp [u₁, u₂]
  have hrigid : revealedCone U_H [(1, 0)] = {u₂} := by
    ext u
    simp only [revealedCone, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_singleton,
      forall_eq, U_H, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | rfl, h10⟩
      · simp [u₁] at h10; linarith
      · rfl
    · rintro rfl; exact ⟨Or.inr rfl, by simp [u₂]⟩
  have hslack : slackRevealedCone U_H 1 [(1, 0)] = U_H := (slack_cone_anti_lockin U_H 1 hlow01).1
  have hslack23 : slackRevealedCone U_H 1 [(1, 0), (2, 3)] = U_H := by
    change slackRevealedCone U_H 1 ([(1, 0)] ++ [(2, 3)]) = U_H
    rw [slackRevealedCone_append, hslack, slackRevealedCone_eq_self_iff]
    intro u hu
    rcases hu with rfl | rfl
    · simp [u₁]; linarith
    · simp [u₂]
  refine ⟨U_H, u₁, u₂, rfl, ?_, hlow01, hrigid, hslack, ?_, hslack23, by simp [u₁]⟩
  · exact ⟨fun h => by have := h u₁ (by simp [U_H]); simp [u₁] at this; linarith,
      fun h => by have := h u₂ (by simp [U_H]); simp [u₂] at this; linarith⟩
  · rw [hslack]
    exact ⟨fun h => by have := h u₁ (by simp [U_H]); simp [u₁] at this; linarith,
      fun h => by have := h u₂ (by simp [U_H]); simp [u₂] at this; linarith⟩

/-! #### Worst-Case Future-Menu Regret Under Sub-Cone Lock-In (`U' ⊆ U_H`) -/

/-- Regret of option `x` under completion `u` on a nonempty finite indexed menu `M : Fin k → α`. -/
def menuRegret {k : ℕ} (hk : 0 < k) (u : α → R) (M : Fin k → α) (x : α) : R :=
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  finMax (fun i => u (M i)) - u x

/-- Preference-difference disagreement diameter between `u` and `u'` on menu `M`, invariant under
constant utility shifts. -/
def menuDisagreementDiam {k : ℕ} (hk : 0 < k) (M : Fin k → α) (u u' : α → R) : R :=
  haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  finMax (fun p : Fin k × Fin k => (u (M p.1) - u (M p.2)) - (u' (M p.1) - u' (M p.2)))

theorem menuRegret_nonneg {k : ℕ} (hk : 0 < k) (u : α → R) (M : Fin k → α) (i : Fin k) :
    0 ≤ menuRegret hk u M (M i) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact sub_nonneg.mpr (le_finMax (fun j => u (M j)) i)

omit [IsStrictOrderedRing R] in
theorem menuDisagreementDiam_nonneg {k : ℕ} (hk : 0 < k) (M : Fin k → α) (u u' : α → R) :
    0 ≤ menuDisagreementDiam hk M u u' := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  let i₀ : Fin k := ⟨0, hk⟩
  have h0 : ((u (M i₀) - u (M i₀)) - (u' (M i₀) - u' (M i₀))) = 0 := by ring
  rw [← h0]
  exact le_finMax (fun p : Fin k × Fin k => (u (M p.1) - u (M p.2)) - (u' (M p.1) - u' (M p.2)))
    (i₀, i₀)

omit [IsStrictOrderedRing R] in
theorem menuDisagreementDiam_self {k : ℕ} (hk : 0 < k) (M : Fin k → α) (u : α → R) :
    menuDisagreementDiam hk M u u = 0 := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  exact le_antisymm (finMax_le_iff.mpr fun _ => by simp) (menuDisagreementDiam_nonneg hk M u u)

omit [IsStrictOrderedRing R] in
theorem menuDisagreementDiam_symm {k : ℕ} (hk : 0 < k) (M : Fin k → α) (u u' : α → R) :
    menuDisagreementDiam hk M u u' = menuDisagreementDiam hk M u' u := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hle : ∀ f g : α → R, menuDisagreementDiam hk M f g ≤ menuDisagreementDiam hk M g f := by
    intro f g
    refine finMax_le_iff.mpr fun p => ?_
    have hswap : (f (M p.1) - f (M p.2)) - (g (M p.1) - g (M p.2)) =
        (g (M p.2) - g (M p.1)) - (f (M p.2) - f (M p.1)) := by ring
    rw [hswap]
    exact le_finMax (fun q : Fin k × Fin k => (g (M q.1) - g (M q.2)) - (f (M q.1) - f (M q.2)))
      (p.2, p.1)
  exact le_antisymm (hle u u') (hle u' u)

omit [IsStrictOrderedRing R] in
/-- **Exact Mutual-Regret Identity:**
When `i*` maximizes `u` and `j*` maximizes `u'` on `M`, the sum of their cross-regrets equals
their exact pairwise preference disagreement on `(i*, j*)`. -/
theorem mutual_regret_eq_disagreement {k : ℕ} (hk : 0 < k) (M : Fin k → α) (u u' : α → R)
    {i_star j_star : Fin k}
    (hi : ∀ j, u (M j) ≤ u (M i_star)) (hj : ∀ i, u' (M i) ≤ u' (M j_star)) :
    menuRegret hk u M (M j_star) + menuRegret hk u' M (M i_star) =
      (u (M i_star) - u (M j_star)) - (u' (M i_star) - u' (M j_star)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hmu : finMax (fun j => u (M j)) = u (M i_star) :=
    le_antisymm (finMax_le_iff.mpr hi) (le_finMax (fun j => u (M j)) i_star)
  have hmu' : finMax (fun i => u' (M i)) = u' (M j_star) :=
    le_antisymm (finMax_le_iff.mpr hj) (le_finMax (fun i => u' (M i)) j_star)
  simp only [menuRegret, hmu, hmu']; ring

/-- **Worst-Case Future-Menu Regret Bounded by Disagreement Diameter:**
If locking into `U' ⊆ U_H` chooses a `u'`-optimal option `M j₀`, the regret incurred by ANY
ground-truth completion `u ∈ U_H` is bounded above by `menuDisagreementDiam hk M u u'`. -/
theorem lockin_regret_le_disagreementDiam {k : ℕ} (hk : 0 < k) (M : Fin k → α)
    {u u' : α → R} {j₀ : Fin k} (hopt : ∀ i, u' (M i) ≤ u' (M j₀)) :
    menuRegret hk u M (M j₀) ≤ menuDisagreementDiam hk M u u' := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i_star, hi_star⟩ := finMax_exists (fun i : Fin k => u (M i))
  have hsum := mutual_regret_eq_disagreement hk M u u'
    (fun j => hi_star ▸ le_finMax (fun i => u (M i)) j) hopt
  have hnn := menuRegret_nonneg hk u' M i_star
  have hle_d : (u (M i_star) - u (M j₀)) - (u' (M i_star) - u' (M j₀)) ≤
      menuDisagreementDiam hk M u u' :=
    le_finMax (fun p : Fin k × Fin k => (u (M p.1) - u (M p.2)) - (u' (M p.1) - u' (M p.2)))
      (i_star, j₀)
  linarith

omit [IsStrictOrderedRing R] in
/-- **Surviving Completions Have Zero Forced Regret:**
Every `u ∈ U'` surviving into the committed sub-cone retains a zero-regret `U'`-admissible
option on every future finite menu `M`. -/
theorem surviving_completion_zero_regret {k : ℕ} (hk : 0 < k) (M : Fin k → α)
    {U' : Set (α → R)} {u : α → R} (hu : u ∈ U') :
    ∃ i : Fin k, menuRegret hk u M (M i) = 0 ∧
      ∃ v ∈ U', ∀ j : Fin k, v (M j) ≤ v (M i) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  obtain ⟨i, hi⟩ := finMax_exists (fun j : Fin k => u (M j))
  exact ⟨i, by simp [menuRegret, hi], u, hu, fun j => hi ▸ le_finMax (fun j => u (M j)) j⟩

/-- **Exact Criterion for Positive Forced Lock-In Regret:**
When `U'` forces `M j₀` on `M`, a completion `u` incurs strictly positive regret iff `u` strictly
prefers some rival `M i` over `M j₀` (which can only occur if `u` was pruned from `U'`). -/
theorem lockin_forced_regret_pos_iff {k : ℕ} (hk : 0 < k) (M : Fin k → α)
    {U' : Set (α → R)} {j₀ : Fin k}
    (hforce : ∀ u' ∈ U', ∀ i : Fin k, u' (M i) ≤ u' (M j₀)) (u : α → R) :
    (0 < menuRegret hk u M (M j₀) ↔ ∃ i : Fin k, u (M j₀) < u (M i)) ∧
    (0 < menuRegret hk u M (M j₀) → u ∉ U') := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hiff : 0 < menuRegret hk u M (M j₀) ↔ ∃ i : Fin k, u (M j₀) < u (M i) := by
    simp only [menuRegret, sub_pos]
    exact ⟨fun hlt => by
      obtain ⟨i, hi⟩ := finMax_exists (fun j : Fin k => u (M j))
      exact ⟨i, by rwa [← hi]⟩,
      fun ⟨i, hi⟩ => lt_of_lt_of_le hi (le_finMax (fun j => u (M j)) i)⟩
  exact ⟨hiff, fun hpos hu' => by obtain ⟨i, hi⟩ := hiff.mp hpos; exact hi.not_ge (hforce u hu' i)⟩

end SlackAndRegret

/-! ### §4. Arbitrary-Length Cycle Pumps & Interval Orders / Semiorders -/

section ArbitraryLengthCycles

variable {α : Type*}

/-- **Arbitrary-Length Myopic Cycle Money Pump (pure `Type*`, zero numbers):**
Any finite strict improvement cycle `x₀ ≺ x₁ ≺ ⋯ ≺ x_m ≺ x₀` yields a myopic strict-swap
trajectory ending strictly worse than its starting point and violates acyclicity. -/
theorem myopic_cycle_money_pump_general {rel : α → α → Prop} {m : ℕ}
    (traj : Fin (m + 1) → α)
    (hsteps : ∀ k : Fin m, StrictPref rel (traj k.castSucc) (traj k.succ))
    (hclose : StrictPref rel (traj (Fin.last m)) (traj 0)) :
    IsMyopicStrictTrajectory rel traj ∧
    StrictPref rel (traj (Fin.last m)) (traj 0) ∧
    ¬ IsAcyclicRel (StrictPref rel) := by
  refine ⟨hsteps, hclose, fun hacyc => hacyc (traj 0) ?_⟩
  have hreach : ∀ (b : ℕ) (hb : b < m + 1),
      Relation.ReflTransGen (StrictPref rel) (traj 0) (traj ⟨b, hb⟩) := by
    intro b hb
    induction b with
    | zero => exact Relation.ReflTransGen.refl
    | succ b ih =>
      exact Relation.ReflTransGen.tail (ih (Nat.lt_of_succ_lt hb))
        (hsteps ⟨b, Nat.lt_of_succ_lt_succ hb⟩)
  exact Relation.TransGen.tail' (hreach m (Nat.lt_succ_self m)) hclose

private theorem transGen_to_fin_chain {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ (m : ℕ) (traj : Fin (m + 1) → α),
      0 < m ∧ traj 0 = a ∧ traj (Fin.last m) = b ∧
      ∀ k : Fin m, r (traj k.castSucc) (traj k.succ) := by
  induction h with
  | @single b' hab =>
    exact ⟨1, ![a, b'], Nat.zero_lt_one, rfl, rfl, fun k => by fin_cases k; exact hab⟩
  | @tail b' c _ hbc ih =>
    obtain ⟨m, traj, _, h0, hlast, hsteps⟩ := ih
    let traj' : Fin (m + 2) → α := fun i => if h : i.1 < m + 1 then traj ⟨i.1, h⟩ else c
    refine ⟨m + 1, traj', Nat.succ_pos m, ?_, ?_, ?_⟩
    · simp only [traj', Fin.val_zero, Nat.zero_lt_succ, ↓reduceDIte]; exact h0
    · simp [traj']
    · intro k
      by_cases hk : k.1 < m
      · have h1 : k.castSucc.1 < m + 1 := k.2
        have h2 : k.succ.1 < m + 1 := Nat.succ_lt_succ hk
        simp only [traj', h1, h2, ↓reduceDIte]
        exact hsteps ⟨k.1, hk⟩
      · have hkm : k.1 = m := by omega
        have h1 : k.castSucc.1 < m + 1 := k.2
        have h2 : ¬ k.succ.1 < m + 1 := by simp; omega
        have hcast : (⟨k.castSucc.1, h1⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [hkm])
        simp only [traj', h1, h2, ↓reduceDIte, hcast, hlast]
        exact hbc

/-- **Exact Characterization of Myopic Money-Pumpability (pure `Type*`):**
A relation admits an arbitrary-length myopic strict-swap money pump iff `StrictPref rel` is
cyclic (and hence iff `undominatedChoice rel` can be empty on a nonempty finite menu). -/
theorem exists_myopic_money_pump_iff_not_acyclic (rel : α → α → Prop) :
    (∃ (m : ℕ) (traj : Fin (m + 1) → α),
      0 < m ∧ IsMyopicStrictTrajectory rel traj ∧ StrictPref rel (traj (Fin.last m)) (traj 0)) ↔
      ¬ IsAcyclicRel (StrictPref rel) := by
  constructor
  · rintro ⟨_, traj, _, hsteps, hclose⟩
    exact (myopic_cycle_money_pump_general traj hsteps hclose).2.2
  · intro hnot
    unfold IsAcyclicRel at hnot
    push Not at hnot
    obtain ⟨x, hcyc⟩ := hnot
    cases hcyc with
    | single hxx => exact (strictPref_irrefl x hxx).elim
    | tail hxy hyx =>
      obtain ⟨m, traj, hm, h0, hlast, hsteps⟩ := transGen_to_fin_chain hxy
      exact ⟨m, traj, hm, hsteps, by rwa [h0, hlast]⟩

theorem exists_myopic_money_pump_iff_undom_empty (rel : α → α → Prop) :
    (∃ (m : ℕ) (traj : Fin (m + 1) → α),
      0 < m ∧ IsMyopicStrictTrajectory rel traj ∧ StrictPref rel (traj (Fin.last m)) (traj 0)) ↔
      ¬ (undominatedChoice rel).NonemptyOnFin := by
  rw [exists_myopic_money_pump_iff_not_acyclic, undominatedChoice_nonempty_iff_acyclic]

end ArbitraryLengthCycles

section IntervalAndSemiorders

variable {X : Type*}

/-- **Interval Order** (Fishburn): reflexive, complete, and satisfying the Ferrers (`2+2`-free)
axiom. `StrictPref` is automatically transitive and acyclic, while `Indiff` need not be. -/
structure IsIntervalOrder (rel : X → X → Prop) : Prop where
  refl : ∀ x, rel x x
  total : ∀ x y, rel x y ∨ rel y x
  ferrers : ∀ ⦃a b c d⦄, StrictPref rel a b → StrictPref rel c d →
    StrictPref rel a d ∨ StrictPref rel c b

/-- **Semiorder** (Luce 1956, Scott–Suppes 1958): an interval order also satisfying
semitransitivity (`3+1`-free), capturing constant-threshold / JND preferences. -/
structure IsSemiorder (rel : X → X → Prop) : Prop extends IsIntervalOrder rel where
  semitrans : ∀ ⦃a b c d⦄, StrictPref rel a b → StrictPref rel b c →
    StrictPref rel a d ∨ StrictPref rel d c

/-- Every complete preorder is a semiorder. -/
theorem IsCompletePreorder.toSemiorder {rel : X → X → Prop} (hcp : IsCompletePreorder rel) :
    IsSemiorder rel where
  refl := hcp.refl
  total := hcp.total
  ferrers _ _ _ _ hab hcd :=
    (hcp.total _ _).elim
      (fun hac => Or.inl ⟨hcp.trans hac hcd.1, fun hda => hcd.2 (hcp.trans hda hac)⟩)
      (fun hca => Or.inr ⟨hcp.trans hca hab.1, fun hbc => hab.2 (hcp.trans hbc hca)⟩)
  semitrans _ _ _ _ hab hbc :=
    (hcp.total _ _).elim
      (fun hbd => Or.inl ⟨hcp.trans hab.1 hbd, fun hda => hab.2 (hcp.trans hbd hda)⟩)
      (fun hdb => Or.inr ⟨hcp.trans hdb hbc.1, fun hcd => hbc.2 (hcp.trans hcd hdb)⟩)

theorem IsIntervalOrder.strictPref_trans {rel : X → X → Prop} (hio : IsIntervalOrder rel)
    {a b c : X} (hab : StrictPref rel a b) (hbc : StrictPref rel b c) :
    StrictPref rel a c :=
  (hio.ferrers hab hbc).elim id fun hbb => (strictPref_irrefl b hbb).elim

theorem IsIntervalOrder.strictPref_acyclic {rel : X → X → Prop} (hio : IsIntervalOrder rel) :
    IsAcyclicRel (StrictPref rel) := by
  intro x hcyc
  have hsingle : ∀ {a b}, Relation.TransGen (StrictPref rel) a b → StrictPref rel a b := by
    intro a b h; induction h with
    | single hab => exact hab
    | tail _ hbc ih => exact hio.strictPref_trans ih hbc
  exact strictPref_irrefl x (hsingle hcyc)

private theorem exists_maximal_of_strictTrans {rel : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, StrictPref rel x y → StrictPref rel y z → StrictPref rel x z)
    (s : Finset X) (hs : s.Nonempty) :
    ∃ z ∈ s, ∀ y ∈ s, ¬ StrictPref rel z y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨w, hwt, hwmax⟩ := ih ht
      by_cases hwa : StrictPref rel w a
      · refine ⟨a, Finset.mem_insert_self a t, fun y hy hay => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact strictPref_irrefl y hay
        · exact hwmax y hyt (htrans hwa hay)
      · refine ⟨w, Finset.mem_insert_of_mem hwt, fun y hy hwy => ?_⟩
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hwa hwy
        · exact hwmax y hyt hwy
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy hay =>
        strictPref_irrefl a ((Finset.mem_singleton.mp hy) ▸ hay)⟩

/-- Every finite-menu option is undominated or strictly beaten by an undominated option under ANY
relation with transitive `StrictPref` (generalizing preorders to interval orders & semiorders). -/
theorem exists_undominated_ge_of_strictTrans {rel : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, StrictPref rel x y → StrictPref rel y z → StrictPref rel x z)
    (s : Finset X) {x : X} (hx : x ∈ s) :
    ∃ z ∈ undominatedChoice rel (s : Set X), z = x ∨ StrictPref rel x z := by
  classical
  let up : Finset X := s.filter (fun y => y = x ∨ StrictPref rel x y)
  obtain ⟨z, hz_up, hz_max⟩ := exists_maximal_of_strictTrans htrans up
    ⟨x, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz_up
  refine ⟨z, ⟨hzs, fun y hys hzy => hz_max y (Finset.mem_filter.mpr ⟨hys, Or.inr ?_⟩) hzy⟩, hzx⟩
  exact hzx.elim (fun h => h ▸ hzy) (fun hxz => htrans hxz hzy)

/-- **Plott Path-Independence Extends Beyond Preorders to All Transitive-Strict Relations
(Including All Interval Orders & Semiorders).** -/
theorem undominatedChoice_pathIndependent_of_strictTrans [DecidableEq X] {rel : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, StrictPref rel x y → StrictPref rel y z → StrictPref rel x z) :
    (undominatedChoice rel).PlottPathIndep := by
  intro A B; ext x
  constructor
  · rintro ⟨hxAB, hxmax⟩
    refine ⟨?_, fun y hy => hy.elim
      (fun h => hxmax y (Finset.mem_union_left B h.1))
      (fun h => hxmax y (Finset.mem_union_right A h.1))⟩
    rcases Finset.mem_union.mp hxAB with hxA | hxB
    · exact Or.inl ⟨hxA, fun y hy => hxmax y (Finset.mem_union_left B hy)⟩
    · exact Or.inr ⟨hxB, fun y hy => hxmax y (Finset.mem_union_right A hy)⟩
  · rintro ⟨hx_sub, hxmax⟩
    refine ⟨hx_sub.elim (fun h => Finset.mem_union_left B h.1)
      (fun h => Finset.mem_union_right A h.1), fun y hyAB hxy => ?_⟩
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · obtain ⟨z, hzA, hzy⟩ := exists_undominated_ge_of_strictTrans htrans A hyA
      exact hxmax z (Or.inl hzA) (hzy.elim (fun h => h ▸ hxy) (htrans hxy))
    · obtain ⟨z, hzB, hzy⟩ := exists_undominated_ge_of_strictTrans htrans B hyB
      exact hxmax z (Or.inr hzB) (hzy.elim (fun h => h ▸ hxy) (htrans hxy))

theorem IsIntervalOrder.undominatedChoice_nonemptyOnFin {rel : X → X → Prop}
    (hio : IsIntervalOrder rel) : (undominatedChoice rel).NonemptyOnFin :=
  (undominatedChoice_nonempty_iff_acyclic rel).mpr hio.strictPref_acyclic

theorem IsIntervalOrder.undominatedChoice_pathIndependent [DecidableEq X] {rel : X → X → Prop}
    (hio : IsIntervalOrder rel) : (undominatedChoice rel).PlottPathIndep :=
  undominatedChoice_pathIndependent_of_strictTrans fun _ _ _ => hio.strictPref_trans

/-- Weak preference induced by interval valuations `[lo x, hi x]`: `lo x ≤ hi y`. -/
def intervalRel {R : Type*} [LE R] (lo hi : X → R) (x y : X) : Prop := lo x ≤ hi y

theorem intervalRel_strictPref_iff {R : Type*} [LinearOrder R] {lo hi : X → R}
    (hle : ∀ x, lo x ≤ hi x) (x y : X) :
    StrictPref (intervalRel lo hi) x y ↔ hi x < lo y := by
  simp only [StrictPref, intervalRel, not_le]
  exact ⟨fun h => h.2, fun h => ⟨le_trans (hle x) (le_trans h.le (hle y)), h⟩⟩

theorem intervalRel_isIntervalOrder {R : Type*} [LinearOrder R] {lo hi : X → R}
    (hle : ∀ x, lo x ≤ hi x) : IsIntervalOrder (intervalRel lo hi) where
  refl x := hle x
  total x y := (le_total (lo x) (lo y)).elim
    (fun h => Or.inl (le_trans h (hle y))) (fun h => Or.inr (le_trans h (hle x)))
  ferrers a b c d hab hcd := by
    simp only [intervalRel_strictPref_iff hle] at hab hcd ⊢
    exact (le_total (hi a) (hi c)).elim
      (fun hac => Or.inl (lt_of_le_of_lt hac hcd))
      (fun hca => Or.inr (lt_of_le_of_lt hca hab))

/-- **Interval Orders Strictly Generalize Semiorders:**
Intervals `[0,0], [1,1], [2,2], [0,2]` form an interval order that fails semitransitivity. -/
theorem intervalOrder_not_semiorder_witness {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] :
    ∃ rel : Fin 4 → Fin 4 → Prop, IsIntervalOrder rel ∧ ¬ IsSemiorder rel := by
  let lo : Fin 4 → R := ![0, 1, 2, 0]
  let hi : Fin 4 → R := ![0, 1, 2, 2]
  have hle : ∀ x, lo x ≤ hi x := fun x => by fin_cases x <;> simp [lo, hi]
  refine ⟨intervalRel lo hi, intervalRel_isIntervalOrder hle, fun hsemi => ?_⟩
  have h01 : StrictPref (intervalRel lo hi) 0 1 := by
    rw [intervalRel_strictPref_iff hle]; simp [lo, hi]
  have h12 : StrictPref (intervalRel lo hi) 1 2 := by
    rw [intervalRel_strictPref_iff hle]; simp [lo, hi]
  rcases hsemi.semitrans (d := (3 : Fin 4)) h01 h12 with h03 | h32
  · rw [intervalRel_strictPref_iff hle] at h03; simp [lo, hi] at h03
  · rw [intervalRel_strictPref_iff hle] at h32; simp [lo, hi] at h32

/-- Constant-threshold (JND) weak preference: `u x ≤ u y + δ`. -/
def thresholdRel {R : Type*} [Add R] [LE R] (u : X → R) (δ : R) (x y : X) : Prop :=
  u x ≤ u y + δ

section OrderedThreshold

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem thresholdRel_strictPref_iff (u : X → R) {δ : R} (hδ : 0 ≤ δ) (x y : X) :
    StrictPref (thresholdRel u δ) x y ↔ u x + δ < u y := by
  simp only [StrictPref, thresholdRel, not_le]
  exact ⟨fun h => h.2, fun h => ⟨by linarith, h⟩⟩

theorem thresholdRel_indiff_iff (u : X → R) (δ : R) (x y : X) :
    Indiff (thresholdRel u δ) x y ↔ |u x - u y| ≤ δ := by
  simp only [Indiff, thresholdRel, abs_le]
  exact ⟨fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => ⟨by linarith, by linarith⟩⟩

/-- **Threshold Utility Preferences Are Semiorders:**
For any `u : X → R` and `δ ≥ 0`, `thresholdRel u δ` is a semiorder, keeping `StrictPref`
transitive and acyclic and `undominatedChoice` nonempty and Plott path-independent. -/
theorem thresholdRel_isSemiorder (u : X → R) {δ : R} (hδ : 0 ≤ δ) :
    IsSemiorder (thresholdRel u δ) where
  refl x := by simp [thresholdRel, hδ]
  total x y := (le_total (u x) (u y)).elim
    (fun h => Or.inl (by dsimp only [thresholdRel]; linarith))
    (fun h => Or.inr (by dsimp only [thresholdRel]; linarith))
  ferrers a b c d hab hcd := by
    simp only [thresholdRel_strictPref_iff u hδ] at hab hcd ⊢
    exact (le_total (u a) (u c)).elim
      (fun _ => Or.inl (by linarith)) (fun _ => Or.inr (by linarith))
  semitrans a b c d hab hbc := by
    simp only [thresholdRel_strictPref_iff u hδ] at hab hbc ⊢
    exact (le_total (u b) (u d)).elim
      (fun _ => Or.inl (by linarith)) (fun _ => Or.inr (by linarith))

theorem thresholdRel_undominatedChoice_nonempty (u : X → R) {δ : R} (hδ : 0 ≤ δ) :
    (undominatedChoice (thresholdRel u δ)).NonemptyOnFin :=
  (thresholdRel_isSemiorder u hδ).toIsIntervalOrder.undominatedChoice_nonemptyOnFin

/-- **Sharp Intermediate Rung Witness (Semiorder vs. Preorder & Cyclic Relations):**
With `u = ![0, 1, 2]` and `δ = 1`, `thresholdRel u 1` is a semiorder with acyclic `StrictPref`
and nonempty Plott path-independent `undominatedChoice`, yet `Indiff` is non-transitive
(`0 ~ 1`, `1 ~ 2`, `0 ≺ 2`), `IsPreorderRel` fails, and Sen `β` fails. -/
theorem thresholdRel_nontrans_indiff_witness :
    ∃ (u : Fin 3 → R),
      let rel := thresholdRel u 1
      IsSemiorder rel ∧
      IsAcyclicRel (StrictPref rel) ∧
      (undominatedChoice rel).NonemptyOnFin ∧
      (undominatedChoice rel).PlottPathIndep ∧
      Indiff rel 0 1 ∧ Indiff rel 1 2 ∧ StrictPref rel 0 2 ∧
      ¬ IsPreorderRel rel ∧
      ¬ (undominatedChoice rel).SenBetaFin := by
  let u : Fin 3 → R := ![0, 1, 2]
  let rel := thresholdRel u 1
  have hsemi : IsSemiorder rel := thresholdRel_isSemiorder u zero_le_one
  have h01 : Indiff rel 0 1 := by rw [thresholdRel_indiff_iff]; simp [u]
  have h12 : Indiff rel 1 2 := by rw [thresholdRel_indiff_iff]; simp [u]; norm_num
  have h02 : StrictPref rel 0 2 := by rw [thresholdRel_strictPref_iff u zero_le_one]; simp [u]
  refine ⟨u, hsemi, hsemi.toIsIntervalOrder.strictPref_acyclic,
    hsemi.toIsIntervalOrder.undominatedChoice_nonemptyOnFin,
    hsemi.toIsIntervalOrder.undominatedChoice_pathIndependent,
    h01, h12, h02, fun hp => h02.2 (hp.trans h12.2 h01.2), fun hβ => ?_⟩
  have hsub : ({(0 : Fin 3), 1} : Finset (Fin 3)) ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
    intro a ha; simp at ha ⊢; tauto
  have h0_s : (0 : Fin 3) ∈ undominatedChoice rel (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y hy h0y => ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    exact hy.elim (fun h => strictPref_irrefl 0 (h ▸ h0y)) (fun h => (h ▸ h0y).2 h01.2)
  have h1_s : (1 : Fin 3) ∈ undominatedChoice rel (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y hy h1y => ?_⟩
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hy
    exact hy.elim (fun h => (h ▸ h1y).2 h01.1) (fun h => strictPref_irrefl 1 (h ▸ h1y))
  have h1_b : (1 : Fin 3) ∈ undominatedChoice rel (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y _ h1y => ?_⟩
    fin_cases y
    · exact h1y.2 h01.1
    · exact strictPref_irrefl 1 h1y
    · exact h1y.2 h12.2
  exact (hβ hsub h0_s h1_s h1_b).2 2 (by simp) h02

end OrderedThreshold

end IntervalAndSemiorders

end Rati.Values
