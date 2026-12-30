/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Channel
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Relation
import Mathlib.Order.Setoid.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Foundations of Incomplete, Cyclic, and Path-Dependent Preferences

A non-scalar baseline for human values and decision-making that avoids assuming
completeness, transitivity, or real-valued utility from the start.

The central perspective is that even if ground-truth evaluation is consequentialist
over rich causal histories, an agent operating under incomplete information,
unfinished reflection, or a coarse ontology necessarily faces **unresolved cones**
of completions, **apparent incomparabilities**, **cyclic tradeoffs**, and
**path-dependent** commitments.

## Structure & Headline Results

1. **Menu Choice Rules & Binary Relations (§1, pure `Type*`, zero numbers):**
   * `ChoiceRule`, `SenAlpha`, `SenBeta`, `PlottPathIndep`, `undominatedChoice`,
     `greatestChoice`.
   * `sen_alpha_beta_fin_iff_completePreorder`: exact characterization of finite-menu
     `SenAlphaFin ∧ SenBetaFin` as greatest-element choice of a complete preorder.
   * `undominatedChoice_nonempty_iff_acyclic`: Sen's acyclicity theorem on finite menus.
   * `undominatedChoice_pathIndependent` & `undominatedChoice_fails_senBeta`:
     incomplete preorders satisfy Sen α and Plott path-independence on finite menus,
     sharply separating from complete preorders at Sen β.
   * `sweetening_breaks_indiff_of_preorder`: under any preorder, sweetening breaks
     indifference (contrasting with cone incomparability in §2).

2. **Unresolved Cones over Mixtures & Belief–Value Rotation (§2, arbitrary ordered field `R`):**
   * `coneLe`, `coneUniformStrict`, `posAffineHull` on `ProbDist X R`.
   * `coneLe_mix_iff`, `coneLe_posAffineHull_iff`, `coneLe_reindex_surj`: vNM mixture
     independence, positive-affine/convex-hull invariance, and automatic invariance under
     cloning/duplicating valuations.
   * `cone_sweetening_stays_incomp` & `cone_sweetening_witness`: epistemic/reflective
     uncertainty over standard scalar consequentialist utilities automatically produces
     sweetening-resistant incomparability over mixtures.
   * Exact boundary of **belief–value rotation**: `belief_value_rotation_static`,
     `credal_belief_eq_value_cone`, and `credal_belief_eq_value_cone_cond` (rotation
     survives static choice AND conditioning under unanimity cones!), sharply separated from
     `rotation_breaks_under_intervention` and `rotation_breaks_maximin_after_cond`.

3. **Sequential Decision Trees, Cycles, & Sophisticated vs. Myopic Choice (§3):**
   * `DecTree`, `Plan`, `Plan.lottery`, `offerChain`, `evalOfferChain`.
   * `myopic_cycle_money_pump` vs. `sophisticated_never_pumped_chain`: myopic cyclic
     choice is money-pumped to a strictly worse outcome, whereas sophisticated backward
     induction is unconditionally immune to every finite offer-chain pump even with cycles —
     pushing the pathology instead onto offer-order dependence (`sophisticated_order_dependent`).

4. **Acyclic Cone Pump, Negative VOI, Monotone Cone Commitment, & Foreign Lock-In (§4):**
   * `acyclic_cone_pump`: even with **zero cycles** (a 2-utility cone `U = {u₁, u₂}`),
     myopic `U`-undominated swaps pump the agent to a strictly `U`-dominated outcome.
   * `cone_negative_voi_strict_dominance` vs. `consistent_plan_nonneg_voi`: state-by-state
     `U`-undominated choice after free information can be strictly `U`-dominated even by
     paying to destroy the information, whereas cross-branch cone consistency guarantees
     free information never causes strict `U`-dominance.
   * `monotone_cone_never_strictly_dominated`, `bewley_never_moves_incomp`, and
     `monotone_cone_beats_bewley`: path-dependent revealed-cone commitment (`revealedCone`)
     blocks every strict `U₀`-dominated sequential pump over arbitrary horizons without
     premature scalarization and without Bewley status-quo paralysis.
   * `foreign_tiebreak_early_lockin`: alignment warning showing how a foreign value `F`
     steering one unit-stakes incomparable tie-break under monotone commitment permanently
     prunes `U_H` and forces arbitrarily large regret `M` on later high-stakes choices.

5. **Minimal History-Lifting (§5, pure `Type*`):**
   * `HistoryRule`, `LiftsThrough`, `history_summary_iff`, and
     `monotone_cone_lifts_to_revealedCone`: exact quotient criterion for restoring
     Markovian consistency by lifting states to sufficient history summaries.
-/

namespace Rati.Values

open Rati.Learning Rati.Math

/-! ### §1. Menu Choice Rules & Non-Scalar Preference Relations (`Type*`, zero numbers) -/

section OrderAndChoice

variable {X : Type*}

/-- A menu choice correspondence selecting admissible options from any menu `M : Set X`. -/
abbrev ChoiceRule (X : Type*) := Set X → Set X

/-- Every chosen option belongs to the offered menu. -/
def ChoiceRule.IsSound (C : ChoiceRule X) : Prop :=
  ∀ M, C M ⊆ M

/-- Every nonempty finite menu has at least one chosen option. -/
def ChoiceRule.NonemptyOnFin (C : ChoiceRule X) : Prop :=
  ∀ s : Finset X, s.Nonempty → (C (s : Set X)).Nonempty

/-- Sen's contraction property `α` (Chernoff) on arbitrary menus. -/
def ChoiceRule.SenAlpha (C : ChoiceRule X) : Prop :=
  ∀ ⦃M₁ M₂ : Set X⦄ ⦃x : X⦄, M₁ ⊆ M₂ → x ∈ M₁ → x ∈ C M₂ → x ∈ C M₁

/-- Sen's expansion property `β` on arbitrary menus. -/
def ChoiceRule.SenBeta (C : ChoiceRule X) : Prop :=
  ∀ ⦃M₁ M₂ : Set X⦄ ⦃x y : X⦄, M₁ ⊆ M₂ → x ∈ C M₁ → y ∈ C M₁ → y ∈ C M₂ → x ∈ C M₂

/-- Sen's contraction property `α` restricted to finite menus. -/
def ChoiceRule.SenAlphaFin (C : ChoiceRule X) : Prop :=
  ∀ ⦃s₁ s₂ : Finset X⦄ ⦃x : X⦄, s₁ ⊆ s₂ → x ∈ s₁ → x ∈ C (s₂ : Set X) → x ∈ C (s₁ : Set X)

/-- Sen's expansion property `β` restricted to finite menus. -/
def ChoiceRule.SenBetaFin (C : ChoiceRule X) : Prop :=
  ∀ ⦃s₁ s₂ : Finset X⦄ ⦃x y : X⦄, s₁ ⊆ s₂ →
    x ∈ C (s₁ : Set X) → y ∈ C (s₁ : Set X) → y ∈ C (s₂ : Set X) → x ∈ C (s₂ : Set X)

/-- Plott's path-independence on finite menus: choosing from `A ∪ B` equals choosing from the
union of the sub-choices. -/
def ChoiceRule.PlottPathIndep [DecidableEq X] (C : ChoiceRule X) : Prop :=
  ∀ A B : Finset X,
    C ((A ∪ B : Finset X) : Set X) = C (C (A : Set X) ∪ C (B : Set X))

/-- Base pairwise weak preference revealed by binary menus: `y` is at least as good as `x`. -/
def ChoiceRule.baseRel (C : ChoiceRule X) (x y : X) : Prop :=
  y ∈ C ({x, y} : Set X)

/-- Strict preference induced by an arbitrary binary weak preference `rel`
(`rel x y` means "`y` is weakly preferred to `x`"). Neither transitivity nor completeness
is assumed. -/
def StrictPref (rel : X → X → Prop) (x y : X) : Prop :=
  rel x y ∧ ¬ rel y x

/-- Mutual weak preference (indifference). -/
def Indiff (rel : X → X → Prop) (x y : X) : Prop :=
  rel x y ∧ rel y x

/-- Neither option weakly beats the other (incomparability). -/
def Incomp (rel : X → X → Prop) (x y : X) : Prop :=
  ¬ rel x y ∧ ¬ rel y x

/-- Maximal / undominated elements of a menu under `rel`. -/
def undominatedChoice (rel : X → X → Prop) : ChoiceRule X :=
  fun M => {x ∈ M | ∀ y ∈ M, ¬ StrictPref rel x y}

/-- Greatest / best elements of a menu under `rel`. -/
def greatestChoice (rel : X → X → Prop) : ChoiceRule X :=
  fun M => {x ∈ M | ∀ y ∈ M, rel y x}

/-- Preorder relation (reflexive and transitive, possibly incomplete). -/
structure IsPreorderRel (rel : X → X → Prop) : Prop where
  refl : ∀ x, rel x x
  trans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z

/-- Complete preorder relation (reflexive, transitive, and total). -/
structure IsCompletePreorder (rel : X → X → Prop) : Prop extends IsPreorderRel rel where
  total : ∀ x y, rel x y ∨ rel y x

/-- A relation `r` is acyclic if it has no finite directed cycle `x →⁺ x`. -/
def IsAcyclicRel (r : X → X → Prop) : Prop :=
  ∀ x, ¬ Relation.TransGen r x x

theorem ChoiceRule.SenAlpha.toFin {C : ChoiceRule X} (h : C.SenAlpha) : C.SenAlphaFin :=
  fun _ _ _ hsub hx => h (Finset.coe_subset.mpr hsub) hx

theorem ChoiceRule.SenBeta.toFin {C : ChoiceRule X} (h : C.SenBeta) : C.SenBetaFin :=
  fun _ _ _ _ hsub => h (Finset.coe_subset.mpr hsub)

theorem undominatedChoice_isSound (rel : X → X → Prop) :
    (undominatedChoice rel).IsSound :=
  fun _ _ hx => hx.1

theorem greatestChoice_isSound (rel : X → X → Prop) :
    (greatestChoice rel).IsSound :=
  fun _ _ hx => hx.1

theorem undominatedChoice_senAlpha (rel : X → X → Prop) :
    (undominatedChoice rel).SenAlpha :=
  fun _ _ _ hsub hxM₁ hxM₂ => ⟨hxM₁, fun y hy => hxM₂.2 y (hsub hy)⟩

theorem greatestChoice_senAlpha (rel : X → X → Prop) :
    (greatestChoice rel).SenAlpha :=
  fun _ _ _ hsub hxM₁ hxM₂ => ⟨hxM₁, fun y hy => hxM₂.2 y (hsub hy)⟩

theorem greatestChoice_senBeta {rel : X → X → Prop}
    (htrans : ∀ ⦃x y z⦄, rel x y → rel y z → rel x z) :
    (greatestChoice rel).SenBeta :=
  fun _ _ _ _ hsub hxM₁ hyM₁ hyM₂ =>
    ⟨hsub hxM₁.1, fun z hz => htrans (hyM₂.2 z hz) (hxM₁.2 _ hyM₁.1)⟩

theorem greatestChoice_nonemptyOnFin {rel : X → X → Prop} (hcp : IsCompletePreorder rel) :
    (greatestChoice rel).NonemptyOnFin := by
  classical
  intro s hs
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨x, hx⟩ := ih ht
      rcases hcp.total x a with hxa | hax
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hcp.refl y
        · exact hcp.trans (hx.2 y hyt) hxa
      · refine ⟨x, Finset.mem_insert_of_mem hx.1, ?_⟩
        intro y hy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hax
        · exact hx.2 y hyt
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      refine ⟨a, by simp, ?_⟩
      intro y hy
      have : y = a := by simpa using hy
      subst this
      exact hcp.refl y

/-- **Sen's Theorem (`α + β ⇔ Complete Preorder` on finite menus):**
A sound choice rule nonempty on finite menus satisfies Sen's `α` and `β` on finite menus
iff on every finite menu it coincides with `greatestChoice` of a complete preorder. -/
theorem sen_alpha_beta_fin_iff_completePreorder {C : ChoiceRule X}
    (hsound : C.IsSound) (hfin : C.NonemptyOnFin) :
    (C.SenAlphaFin ∧ C.SenBetaFin) ↔
      ∃ rel : X → X → Prop, IsCompletePreorder rel ∧
        ∀ s : Finset X, C (s : Set X) = greatestChoice rel (s : Set X) := by
  classical
  constructor
  · rintro ⟨hα, hβ⟩
    refine ⟨C.baseRel, ?_, ?_⟩
    · refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro x
        obtain ⟨y, hy⟩ := hfin {x} (Finset.singleton_nonempty x)
        have hyx : y = x := by simpa using hsound _ hy
        subst hyx
        simpa [ChoiceRule.baseRel] using hy
      · intro x y z hxy hyz
        have h3 : (C (({x, y, z} : Finset X) : Set X)).Nonempty :=
          hfin {x, y, z} (Finset.insert_nonempty x _)
        obtain ⟨w, hw⟩ := h3
        have hw_mem : w ∈ ({x, y, z} : Finset X) := hsound _ hw
        have hxy' : y ∈ C (({x, y} : Finset X) : Set X) := by
          simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hxy
        have hyz' : z ∈ C (({y, z} : Finset X) : Set X) := by
          simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hyz
        have hz_in_3 : z ∈ C (({x, y, z} : Finset X) : Set X) := by
          rcases Finset.mem_insert.mp hw_mem with hwx | hw'
          · rw [hwx] at hw
            have hx_xy : x ∈ C (({x, y} : Finset X) : Set X) :=
              hα (by intro u hu; simp at hu ⊢; tauto) (by simp) hw
            have hy_3 : y ∈ C (({x, y, z} : Finset X) : Set X) :=
              hβ (by intro u hu; simp at hu ⊢; tauto) hxy' hx_xy hw
            have hy_yz : y ∈ C (({y, z} : Finset X) : Set X) :=
              hα (by intro u hu; simp at hu ⊢; tauto) (by simp) hy_3
            exact hβ (by intro u hu; simp at hu ⊢; tauto) hyz' hy_yz hy_3
          · rcases Finset.mem_insert.mp hw' with hwy | hw''
            · rw [hwy] at hw
              have hy_yz : y ∈ C (({y, z} : Finset X) : Set X) :=
                hα (by intro u hu; simp at hu ⊢; tauto) (by simp) hw
              exact hβ (by intro u hu; simp at hu ⊢; tauto) hyz' hy_yz hw
            · have hzw : w = z := Finset.mem_singleton.mp hw''
              rwa [hzw] at hw
        have hz_xz : z ∈ C (({x, z} : Finset X) : Set X) :=
          hα (by intro u hu; simp at hu ⊢; tauto) (by simp) hz_in_3
        simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hz_xz
      · intro x y
        obtain ⟨w, hw⟩ := hfin {x, y} (Finset.insert_nonempty x _)
        have hw_mem : w ∈ ({x, y} : Finset X) := hsound _ hw
        rcases Finset.mem_insert.mp hw_mem with hwx | hw'
        · right
          rw [hwx] at hw
          have hpair : (({x, y} : Finset X) : Set X) = ({y, x} : Set X) := by
            ext u; simp [or_comm]
          rwa [ChoiceRule.baseRel, ← hpair]
        · have hwy : w = y := Finset.mem_singleton.mp hw'
          rw [hwy] at hw
          left
          simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hw
    · intro s
      by_cases hs : s.Nonempty
      · ext x
        constructor
        · intro hx
          refine ⟨hsound _ hx, fun y hy => ?_⟩
          have hx_s : x ∈ s := hsound _ hx
          have hsub : ({y, x} : Finset X) ⊆ s := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hy
            · exact (Finset.mem_singleton.mp hu') ▸ hx_s
          have hx_yx := hα hsub (by simp) hx
          simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hx_yx
        · rintro ⟨hx_s, hxbest⟩
          obtain ⟨y, hy⟩ := hfin s hs
          have hy_s : y ∈ s := hsound _ hy
          have hsub : ({y, x} : Finset X) ⊆ s := by
            intro u hu
            rcases Finset.mem_insert.mp hu with rfl | hu'
            · exact hy_s
            · exact (Finset.mem_singleton.mp hu') ▸ hx_s
          have hy_yx : y ∈ C (({y, x} : Finset X) : Set X) := hα hsub (by simp) hy
          have hx_yx : x ∈ C (({y, x} : Finset X) : Set X) := by
            simpa [ChoiceRule.baseRel, Finset.coe_insert, Finset.coe_singleton] using hxbest y hy_s
          exact hβ hsub hx_yx hy_yx hy
      · have hemp : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hemp
        ext x
        constructor
        · intro hx
          have := hsound _ hx
          simp at this
        · intro hx
          have := hx.1
          simp at this
  · rintro ⟨rel, hcp, heq⟩
    refine ⟨?_, ?_⟩
    · intro s₁ s₂ x hsub hx₁ hx₂
      rw [heq s₂] at hx₂
      rw [heq s₁]
      exact (greatestChoice_senAlpha rel).toFin hsub hx₁ hx₂
    · intro s₁ s₂ x y hsub hx₁ hy₁ hy₂
      rw [heq s₁] at hx₁ hy₁
      rw [heq s₂] at hy₂ ⊢
      exact (greatestChoice_senBeta hcp.trans).toFin hsub hx₁ hy₁ hy₂

/-- Every nonempty finite set admits a maximal element under any irreflexive transitive relation. -/
private theorem exists_maximal_of_irrefl_trans {r : X → X → Prop}
    (hirr : ∀ x, ¬ r x x) (htrans : ∀ ⦃x y z⦄, r x y → r y z → r x z)
    (s : Finset X) (hs : s.Nonempty) :
    ∃ x ∈ s, ∀ y ∈ s, ¬ r x y := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t _ ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨x, hxt, hxmax⟩ := ih ht
      by_cases hxa : r x a
      · refine ⟨a, Finset.mem_insert_self a t, ?_⟩
        intro y hy hay
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hirr y hay
        · exact hxmax y hyt (htrans hxa hay)
      · refine ⟨x, Finset.mem_insert_of_mem hxt, ?_⟩
        intro y hy hxy
        rcases Finset.mem_insert.mp hy with rfl | hyt
        · exact hxa hxy
        · exact hxmax y hyt hxy
    · rw [Finset.not_nonempty_iff_eq_empty.mp ht]
      exact ⟨a, Finset.mem_singleton_self a, fun y hy hay =>
        hirr a ((Finset.mem_singleton.mp hy) ▸ hay)⟩

/-- Helper: every directed path `a →⁺ b` lives inside a finite vertex set whose elements
other than `b` each have an outgoing edge inside the set. -/
private theorem transGen_support {r : X → X → Prop} {a b : X} (h : Relation.TransGen r a b) :
    ∃ s : Finset X, a ∈ s ∧ b ∈ s ∧ ∀ u ∈ s, u ≠ b → ∃ v ∈ s, r u v := by
  classical
  induction h with
  | @single b' hab =>
    refine ⟨{a, b'}, by simp, by simp, fun u hu hub => ?_⟩
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact ⟨b', by simp, hab⟩
    · exact (hub (Finset.mem_singleton.mp hu')).elim
  | @tail b' c _ hbc ih =>
    obtain ⟨s, ha, hb, hs⟩ := ih
    refine ⟨insert c s, Finset.mem_insert_of_mem ha, Finset.mem_insert_self c s, ?_⟩
    intro u hu huc
    rcases Finset.mem_insert.mp hu with rfl | hus
    · exact (huc rfl).elim
    · by_cases hub : u = b'
      · subst hub
        exact ⟨c, Finset.mem_insert_self c s, hbc⟩
      · obtain ⟨v, hvs, huv⟩ := hs u hus hub
        exact ⟨v, Finset.mem_insert_of_mem hvs, huv⟩

/-- **Sen's Acyclicity Theorem:**
`undominatedChoice rel` is nonempty on every nonempty finite menu iff `StrictPref rel`
is acyclic. -/
theorem undominatedChoice_nonempty_iff_acyclic (rel : X → X → Prop) :
    (undominatedChoice rel).NonemptyOnFin ↔ IsAcyclicRel (StrictPref rel) := by
  classical
  constructor
  · intro hne x hcyc
    cases hcyc with
    | single hxx =>
      obtain ⟨u, hu⟩ := hne {x} (Finset.singleton_nonempty x)
      have hux : u = x := by simpa using hu.1
      subst hux
      exact hu.2 u (by simp) hxx
    | tail hxy hyx =>
      rename_i y
      obtain ⟨s, hxs, hys, hs⟩ := transGen_support hxy
      obtain ⟨u, hu⟩ := hne s ⟨x, hxs⟩
      by_cases huy : u = y
      · subst huy
        exact hu.2 x hxs hyx
      · obtain ⟨v, hvs, huv⟩ := hs u hu.1 huy
        exact hu.2 v hvs huv
  · intro hacyc s hs
    obtain ⟨x, hxs, hxmax⟩ := exists_maximal_of_irrefl_trans
      (r := Relation.TransGen (StrictPref rel)) hacyc
      (fun _ _ _ h1 h2 => Relation.TransGen.trans h1 h2) s hs
    exact ⟨x, hxs, fun y hys hxy => hxmax y hys (Relation.TransGen.single hxy)⟩

/-- Strict preference of a preorder is irreflexive and transitive. -/
theorem strictPref_irrefl {rel : X → X → Prop} (x : X) : ¬ StrictPref rel x x :=
  fun h => h.2 h.1

theorem strictPref_trans_of_preorder {rel : X → X → Prop} (hp : IsPreorderRel rel)
    {x y z : X} (hxy : StrictPref rel x y) (hyz : StrictPref rel y z) :
    StrictPref rel x z :=
  ⟨hp.trans hxy.1 hyz.1, fun hzx => hxy.2 (hp.trans hyz.1 hzx)⟩

/-- Every element of a finite menu is either `rel`-undominated or strictly beaten by an
undominated element (for any preorder `rel`). -/
theorem exists_undominated_ge_of_preorder {rel : X → X → Prop} (hp : IsPreorderRel rel)
    (s : Finset X) {x : X} (hx : x ∈ s) :
    ∃ z ∈ undominatedChoice rel (s : Set X), z = x ∨ StrictPref rel x z := by
  classical
  let up : Finset X := s.filter (fun y => y = x ∨ StrictPref rel x y)
  have hup_ne : up.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨hx, Or.inl rfl⟩⟩
  obtain ⟨z, hz_up, hz_max⟩ := exists_maximal_of_irrefl_trans
    (r := StrictPref rel) strictPref_irrefl (fun _ _ _ => strictPref_trans_of_preorder hp)
    up hup_ne
  obtain ⟨hzs, hzx⟩ := Finset.mem_filter.mp hz_up
  refine ⟨z, ⟨hzs, ?_⟩, hzx⟩
  intro y hys hzy
  have hy_up : y ∈ up := by
    refine Finset.mem_filter.mpr ⟨hys, Or.inr ?_⟩
    rcases hzx with rfl | hxz
    · exact hzy
    · exact strictPref_trans_of_preorder hp hxz hzy
  exact hz_max y hy_up hzy

/-- **Plott Path-Independence for Incomplete Preorders:**
For any preorder `rel` (even incomplete!), `undominatedChoice rel` satisfies Plott's
path-independence on all finite menus. -/
theorem undominatedChoice_pathIndependent [DecidableEq X] {rel : X → X → Prop}
    (hp : IsPreorderRel rel) :
    (undominatedChoice rel).PlottPathIndep := by
  intro A B
  ext x
  constructor
  · rintro ⟨hxAB, hxmax⟩
    have hx_sub : x ∈ undominatedChoice rel (A : Set X) ∪ undominatedChoice rel (B : Set X) := by
      rcases Finset.mem_union.mp hxAB with hxA | hxB
      · exact Or.inl ⟨hxA, fun y hy => hxmax y (Finset.mem_union_left B hy)⟩
      · exact Or.inr ⟨hxB, fun y hy => hxmax y (Finset.mem_union_right A hy)⟩
    refine ⟨hx_sub, fun y hy => ?_⟩
    rcases hy with hyA | hyB
    · exact hxmax y (Finset.mem_union_left B hyA.1)
    · exact hxmax y (Finset.mem_union_right A hyB.1)
  · rintro ⟨hx_sub, hxmax⟩
    have hxAB : x ∈ ((A ∪ B : Finset X) : Set X) := by
      rcases hx_sub with hxA | hxB
      · exact Finset.mem_union_left B hxA.1
      · exact Finset.mem_union_right A hxB.1
    refine ⟨hxAB, fun y hyAB hxy => ?_⟩
    rcases Finset.mem_union.mp hyAB with hyA | hyB
    · obtain ⟨z, hzA, hzy⟩ := exists_undominated_ge_of_preorder hp A hyA
      have hxz : StrictPref rel x z := by
        rcases hzy with rfl | hyz
        · exact hxy
        · exact strictPref_trans_of_preorder hp hxy hyz
      exact hxmax z (Or.inl hzA) hxz
    · obtain ⟨z, hzB, hzy⟩ := exists_undominated_ge_of_preorder hp B hyB
      have hxz : StrictPref rel x z := by
        rcases hzy with rfl | hyz
        · exact hxy
        · exact strictPref_trans_of_preorder hp hxy hyz
      exact hxmax z (Or.inr hzB) hxz

/-- **Sharp separation at Sen `β`:** an incomplete preorder (`0 ≺ 1`, with `2` incomparable to both)
satisfies Sen `α` and Plott path-independence, yet fails Sen `β`. -/
theorem undominatedChoice_fails_senBeta :
    ∃ rel : Fin 3 → Fin 3 → Prop,
      IsPreorderRel rel ∧
      (undominatedChoice rel).SenAlpha ∧
      (undominatedChoice rel).PlottPathIndep ∧
      ¬ (undominatedChoice rel).SenBetaFin := by
  let rel : Fin 3 → Fin 3 → Prop := fun a b => a = b ∨ (a = 0 ∧ b = 1)
  have hp : IsPreorderRel rel := by
    refine ⟨fun a => Or.inl rfl, ?_⟩
    intro a b c hab hbc
    rcases hab with rfl | ⟨rfl, rfl⟩
    · exact hbc
    · rcases hbc with rfl | ⟨h10, _⟩
      · exact Or.inr ⟨rfl, rfl⟩
      · exact ((by decide : (1 : Fin 3) ≠ 0) h10).elim
  refine ⟨rel, hp, undominatedChoice_senAlpha rel, undominatedChoice_pathIndependent hp, ?_⟩
  intro hβ
  have hsub : ({(0 : Fin 3), 2} : Finset (Fin 3)) ⊆ ({0, 1, 2} : Finset (Fin 3)) := by
    intro u hu; simp at hu ⊢; tauto
  have h0_in : (0 : Fin 3) ∈ undominatedChoice rel (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y hy h0y => ?_⟩
    rcases h0y.1 with h0eq | ⟨_, rfl⟩
    · exact h0y.2 (Or.inl h0eq.symm)
    · simp at hy
  have h2_in : (2 : Fin 3) ∈ undominatedChoice rel (({0, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y _ h2y => ?_⟩
    rcases h2y.1 with h2eq | ⟨h20, _⟩
    · exact h2y.2 (Or.inl h2eq.symm)
    · exact (by decide : (2 : Fin 3) ≠ 0) h20
  have h2_big :
      (2 : Fin 3) ∈ undominatedChoice rel (({0, 1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    refine ⟨by simp, fun y _ h2y => ?_⟩
    rcases h2y.1 with h2eq | ⟨h20, _⟩
    · exact h2y.2 (Or.inl h2eq.symm)
    · exact (by decide : (2 : Fin 3) ≠ 0) h20
  have h0_big := hβ hsub h0_in h2_in h2_big
  have h01 : StrictPref rel 0 1 :=
    ⟨Or.inr ⟨rfl, rfl⟩, fun h => by
      rcases h with h | ⟨h, _⟩ <;> exact (by decide : (1 : Fin 3) ≠ 0) h⟩
  exact h0_big.2 1 (by simp) h01

/-- **Sweetening breaks indifference under any preorder:**
If `x` and `y` are indifferent (`Indiff rel x y`) and `x⁺` strictly sweetens `x`,
then `x⁺` necessarily strictly beats `y`. -/
theorem sweetening_breaks_indiff_of_preorder {rel : X → X → Prop} (hp : IsPreorderRel rel)
    {x y x_plus : X} (hind : Indiff rel x y) (hsweet : StrictPref rel x x_plus) :
    StrictPref rel y x_plus :=
  ⟨hp.trans hind.2 hsweet.1, fun h => hsweet.2 (hp.trans h hind.2)⟩

end OrderAndChoice

/-! ### §2. Unresolved Cones over Mixtures & Belief–Value Rotation (arbitrary ordered field `R`) -/

section ConesAndRotation

variable {X S A R : Type*} [Fintype X] [Fintype S]
variable [Field R] [LinearOrder R]

/-- Unanimous cone weak preference over mixtures `ProbDist X R`:
`q` weakly beats `p` under every candidate utility `u ∈ U`. -/
def coneLe (U : Set (X → R)) (p q : ProbDist X R) : Prop :=
  ∀ u ∈ U, p.expect u ≤ q.expect u

/-- Uniform strict dominance across all completions in `U`. -/
def coneUniformStrict (U : Set (X → R)) (p q : ProbDist X R) : Prop :=
  ∀ u ∈ U, p.expect u < q.expect u

/-- Positive-affine and nonnegative linear-combination hull of a utility family `U`. -/
def posAffineHull (U : Set (X → R)) : Set (X → R) :=
  {v | ∃ (k : ℕ) (u : Fin k → X → R) (α : Fin k → R) (d : R),
    (∀ i, u i ∈ U) ∧ (∀ i, 0 ≤ α i) ∧ ∀ x, v x = (∑ i, α i * u i x) + d}

theorem coneLe_isPreorder (U : Set (X → R)) : IsPreorderRel (coneLe U) :=
  ⟨fun _ _ _ => le_rfl, fun _ _ _ h1 h2 u hu => le_trans (h1 u hu) (h2 u hu)⟩

theorem coneUniformStrict_imp_strict {U : Set (X → R)} (hU : U.Nonempty)
    {p q : ProbDist X R} (h : coneUniformStrict U p q) :
    StrictPref (coneLe U) p q := by
  refine ⟨fun u hu => (h u hu).le, fun hqp => ?_⟩
  obtain ⟨u, hu⟩ := hU
  exact (h u hu).not_ge (hqp u hu)

/-- **Automatic Concept/Valuation Cloning Invariance:**
duplicating valuations via any surjection `f : J → I` leaves the cone preference invariant. -/
theorem coneLe_reindex_surj {I J : Type*} (u : I → X → R) (f : J → I)
    (hf : Function.Surjective f) (p q : ProbDist X R) :
    coneLe (Set.range (u ∘ f)) p q ↔ coneLe (Set.range u) p q := by
  have hrange : Set.range (u ∘ f) = Set.range u := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨f j, rfl⟩
    · rintro ⟨i, rfl⟩; obtain ⟨j, rfl⟩ := hf i; exact ⟨j, rfl⟩
  rw [hrange]

section OrderedCones

variable [IsStrictOrderedRing R]

lemma expect_dirac [DecidableEq X] (a : X) (f : X → R) :
    (ProbDist.dirac (R := R) a).expect f = f a := by
  simp [ProbDist.expect, ProbDist.dirac_apply]

lemma expect_mix (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (p q : ProbDist X R) (f : X → R) :
    (ProbDist.mix t ht0 ht1 p q).expect f = (1 - t) * p.expect f + t * q.expect f := by
  simp only [ProbDist.expect, ProbDist.mix_apply, add_mul, Finset.sum_add_distrib, Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun a _ => by ring

/-- **vNM Mixture Independence for Unresolved Cones:**
mixing with any background lottery `r` at weight `1 - t` (`0 < t ≤ 1`) preserves `coneLe U`. -/
theorem coneLe_mix_iff (U : Set (X → R)) {t : R} (ht0 : 0 < t) (ht1 : t ≤ 1)
    (r p q : ProbDist X R) :
    coneLe U (ProbDist.mix t ht0.le ht1 r p) (ProbDist.mix t ht0.le ht1 r q) ↔ coneLe U p q := by
  constructor
  · intro h u hu
    have hu' := h u hu
    rw [expect_mix, expect_mix] at hu'
    have hmul : t * p.expect u ≤ t * q.expect u := by linarith
    exact (mul_le_mul_iff_right₀ ht0).mp hmul
  · intro h u hu
    rw [expect_mix, expect_mix]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (h u hu) ht0.le) _

/-- **Positive-Affine & Convex-Hull Invariance:**
closing `U` under positive rescaling, constant shifts, and nonnegative linear combinations
leaves `coneLe U` completely unchanged. -/
theorem coneLe_posAffineHull_iff (U : Set (X → R)) (p q : ProbDist X R) :
    coneLe (posAffineHull U) p q ↔ coneLe U p q := by
  constructor
  · intro h u hu
    refine h u ⟨1, fun _ => u, fun _ => 1, 0, fun _ => hu, fun _ => zero_le_one, ?_⟩
    intro x; simp
  · rintro h v ⟨k, u, α, d, hu, hα, hv⟩
    have hexp : ∀ r : ProbDist X R, r.expect v = (∑ i, α i * r.expect (u i)) + d := by
      intro r
      have h1 : r.expect v = r.expect (fun x => (∑ i, α i * u i x) + d) :=
        r.expect_congr hv
      rw [h1, r.expect_add, r.expect_const]
      congr 1
      simp only [ProbDist.expect, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun x _ => by ring
    rw [hexp p, hexp q]
    exact add_le_add_left
      (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h (u i) (hu i)) (hα i)) d

/-- **Sweetening-Resistant Incomparability from Pure Scalar Consequentialism:**
Even when every `u ∈ U` is a completely ordinary scalar utility, unresolved uncertainty over `U`
automatically produces incomparability over mixtures that survives strict uniform sweetening. -/
theorem cone_sweetening_stays_incomp {U : Set (X → R)} (hU : U.Nonempty)
    {p q p_plus : ProbDist X R} {δ : R}
    (hsweet : ∀ u ∈ U, p.expect u < p_plus.expect u ∧ p_plus.expect u ≤ p.expect u + δ)
    (h1 : ∃ u₁ ∈ U, q.expect u₁ < p.expect u₁)
    (h2 : ∃ u₂ ∈ U, p.expect u₂ + δ < q.expect u₂) :
    coneUniformStrict U p p_plus ∧
    StrictPref (coneLe U) p p_plus ∧
    Incomp (coneLe U) p q ∧
    Incomp (coneLe U) p_plus q := by
  have hunif : coneUniformStrict U p p_plus := fun u hu => (hsweet u hu).1
  obtain ⟨u₁, hu₁, hq_lt_p⟩ := h1
  obtain ⟨u₂, hu₂, hpδ_lt_q⟩ := h2
  have hδ_pos : 0 < δ := by
    have ⟨hlo, hhi⟩ := hsweet u₁ hu₁
    linarith
  refine ⟨hunif, coneUniformStrict_imp_strict hU hunif, ?_, ?_⟩
  · refine ⟨fun hpq => ?_, fun hqp => ?_⟩
    · exact hq_lt_p.not_ge (hpq u₁ hu₁)
    · have : p.expect u₂ < q.expect u₂ := by linarith
      exact this.not_ge (hqp u₂ hu₂)
  · refine ⟨fun hppq => ?_, fun hqpp => ?_⟩
    · have : q.expect u₁ < p_plus.expect u₁ := lt_trans hq_lt_p (hsweet u₁ hu₁).1
      exact this.not_ge (hppq u₁ hu₁)
    · have : p_plus.expect u₂ < q.expect u₂ := lt_of_le_of_lt (hsweet u₂ hu₂).2 hpδ_lt_q
      exact this.not_ge (hqpp u₂ hu₂)

/-- Concrete witness over any ordered field `R`: two scalar utilities on `Fin 3` produce
`p ≺_U p⁺` while both `p` and `p⁺` remain incomparable with `q`. -/
theorem cone_sweetening_witness :
    ∃ (U : Set (Fin 3 → R)) (p q p_plus : ProbDist (Fin 3) R),
      coneUniformStrict U p p_plus ∧
      Incomp (coneLe U) p q ∧
      Incomp (coneLe U) p_plus q := by
  let u₁ : Fin 3 → R := ![10, 0, 11]
  let u₂ : Fin 3 → R := ![0, 10, 1]
  let U : Set (Fin 3 → R) := {u₁, u₂}
  refine ⟨U, ProbDist.dirac 0, ProbDist.dirac 1, ProbDist.dirac 2, ?_⟩
  have h := cone_sweetening_stays_incomp (U := U) ⟨u₁, by simp [U]⟩
    (p := ProbDist.dirac 0) (q := ProbDist.dirac 1) (p_plus := ProbDist.dirac 2) (δ := 1)
    (by
      intro u hu
      rcases hu with rfl | rfl <;>
        · rw [expect_dirac, expect_dirac]
          simp only [u₁, u₂, Matrix.cons_val_zero, Matrix.cons_val_two]
          constructor <;> norm_num)
    ⟨u₁, by simp [U], by rw [expect_dirac, expect_dirac]; simp [u₁]⟩
    ⟨u₂, by simp [U], by rw [expect_dirac, expect_dirac]; simp [u₂]⟩
  exact ⟨h.1, h.2.2.1, h.2.2.2⟩

/-! #### Belief–Value Rotation and Its Exact Boundary -/

/-- Expected value of act `a` under state belief `μ` and state-dependent utility `u`. -/
def actValue (μ : ProbDist S R) (u : S → A → R) (a : A) : R :=
  μ.expect (fun s => u s a)

/-- Reweight belief `μ` by strictly positive state factors `ρ`. -/
def rotateBelief (μ : ProbDist S R) (ρ : S → R) (hρ : ∀ s, 0 < ρ s)
    (hpos : 0 < ∑ s : S, μ s * ρ s) : ProbDist S R :=
  ProbDist.ofNonnegWeights (fun s => μ s * ρ s)
    (fun s => mul_nonneg (μ.nonneg s) (hρ s).le) hpos

/-- Inverse statewise utility rescaling paired with `rotateBelief`. -/
def rotateUtil (u : S → A → R) (ρ : S → R) (s : S) (a : A) : R :=
  u s a / ρ s

/-- **Static Belief–Value Rotation Invariance:**
Rotating any strictly positive state weights `ρ` between belief `μ` and state-dependent
utility `u` rescales all act values by the same positive constant, preserving all rankings. -/
theorem belief_value_rotation_static (μ : ProbDist S R) (u : S → A → R) (ρ : S → R)
    (hρ : ∀ s, 0 < ρ s) (hpos : 0 < ∑ s : S, μ s * ρ s) (a : A) :
    actValue (rotateBelief μ ρ hρ hpos) (rotateUtil u ρ) a =
      (∑ s : S, μ s * ρ s)⁻¹ * actValue μ u a := by
  unfold actValue rotateBelief rotateUtil ProbDist.expect
  simp only [ProbDist.ofNonnegWeights_apply]
  have hterm : ∀ s : S,
      μ s * ρ s / (∑ x : S, μ x * ρ x) * (u s a / ρ s) =
        (∑ x : S, μ x * ρ x)⁻¹ * (μ s * u s a) := by
    intro s
    have hρs : ρ s ≠ 0 := (hρ s).ne'
    have hZ : (∑ x : S, μ x * ρ x) ≠ 0 := hpos.ne'
    field_simp [hρs, hZ]
  simp_rw [hterm, ← Finset.mul_sum]

theorem actValue_rotation_iff (μ : ProbDist S R) (u : S → A → R) (ρ : S → R)
    (hρ : ∀ s, 0 < ρ s) (hpos : 0 < ∑ s : S, μ s * ρ s) (a b : A) :
    actValue (rotateBelief μ ρ hρ hpos) (rotateUtil u ρ) a ≤
      actValue (rotateBelief μ ρ hρ hpos) (rotateUtil u ρ) b ↔
      actValue μ u a ≤ actValue μ u b := by
  rw [belief_value_rotation_static, belief_value_rotation_static]
  exact mul_le_mul_iff_right₀ (inv_pos.mpr hpos)

/-- Condition a distribution `μ` on an event `E` with positive mass. -/
def condProb (μ : ProbDist S R) (E : S → Prop) [DecidablePred E]
    (hE : 0 < ∑ s : S, if E s then μ s else 0) : ProbDist S R :=
  ProbDist.ofNonnegWeights (fun s => if E s then μ s else 0)
    (fun s => by
      split_ifs
      · exact μ.nonneg s
      · exact le_rfl) hE

/-- Value cone obtained by absorbing a credal set of beliefs `M` into state-dependent utilities
relative to a fixed full-support reference belief `μ₀`. -/
def rotatedValueCone (μ₀ : ProbDist S R) (M : Set (ProbDist S R)) (u : S → A → R) :
    Set (S → A → R) :=
  {v | ∃ μ ∈ M, ∀ s a, v s a = (μ s / μ₀ s) * u s a}

omit [IsStrictOrderedRing R] in
/-- **Credal-Belief ↔ Value-Cone Duality (Static):**
Unanimity over a credal belief set `M` with fixed utility `u` is identically equal to
unanimity over `rotatedValueCone μ₀ M u` with a single reference belief `μ₀`. -/
theorem credal_belief_eq_value_cone (μ₀ : ProbDist S R) (hμ₀ : ∀ s, 0 < μ₀ s)
    (M : Set (ProbDist S R)) (u : S → A → R) (a b : A) :
    (∀ μ ∈ M, actValue μ u a ≤ actValue μ u b) ↔
      (∀ v ∈ rotatedValueCone μ₀ M u, actValue μ₀ v a ≤ actValue μ₀ v b) := by
  have heq : ∀ (μ : ProbDist S R) (v : S → A → R),
      (∀ s x, v s x = (μ s / μ₀ s) * u s x) → ∀ x, actValue μ₀ v x = actValue μ u x := by
    intro μ v hv x
    unfold actValue ProbDist.expect
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp only
    rw [hv s x]
    have h0 : μ₀ s ≠ 0 := (hμ₀ s).ne'
    field_simp [h0]
  constructor
  · rintro h v ⟨μ, hμ, hv⟩
    rw [heq μ v hv a, heq μ v hv b]
    exact h μ hμ
  · intro h μ hμ
    let v : S → A → R := fun s x => (μ s / μ₀ s) * u s x
    have hv := h v ⟨μ, hμ, fun _ _ => rfl⟩
    rwa [heq μ v (fun _ _ => rfl) a, heq μ v (fun _ _ => rfl) b] at hv

/-- **Credal-Belief ↔ Value-Cone Duality Survives Conditioning (for Unanimity!):**
Because conditioning rescales each `μ ∈ M` by its own positive event probability `μ(E)`,
unanimous pairwise rankings STILL coincide with conditioning the single reference `μ₀` under
`rotatedValueCone μ₀ M u`. -/
theorem credal_belief_eq_value_cone_cond (μ₀ : ProbDist S R) (hμ₀ : ∀ s, 0 < μ₀ s)
    (M : Set (ProbDist S R)) (u : S → A → R) (E : S → Prop) [DecidablePred E]
    (hE₀ : 0 < ∑ s : S, if E s then μ₀ s else 0)
    (hEM : ∀ μ ∈ M, 0 < ∑ s : S, if E s then μ s else 0) (a b : A) :
    (∀ μ, (hμ : μ ∈ M) →
      actValue (condProb μ E (hEM μ hμ)) u a ≤ actValue (condProb μ E (hEM μ hμ)) u b) ↔
    (∀ v ∈ rotatedValueCone μ₀ M u,
      actValue (condProb μ₀ E hE₀) v a ≤ actValue (condProb μ₀ E hE₀) v b) := by
  have hcond_eq : ∀ (μ : ProbDist S R) (hE : 0 < ∑ s : S, if E s then μ s else 0) (x : A),
      actValue (condProb μ E hE) u x =
        (∑ s : S, if E s then μ s else 0)⁻¹ *
          ∑ s : S, (if E s then μ s else 0) * u s x := by
    intro μ hE x
    unfold actValue condProb ProbDist.expect
    simp only [ProbDist.ofNonnegWeights_apply, div_eq_mul_inv, mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => by ring
  have hrot_eq : ∀ (μ : ProbDist S R) (v : S → A → R),
      (∀ s x, v s x = (μ s / μ₀ s) * u s x) → ∀ x,
      actValue (condProb μ₀ E hE₀) v x =
        (∑ s : S, if E s then μ₀ s else 0)⁻¹ *
          ∑ s : S, (if E s then μ s else 0) * u s x := by
    intro μ v hv x
    unfold actValue condProb ProbDist.expect
    simp only [ProbDist.ofNonnegWeights_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hv s x]
    have h0 : μ₀ s ≠ 0 := (hμ₀ s).ne'
    have hZ : (∑ y : S, if E y then μ₀ y else 0) ≠ 0 := hE₀.ne'
    split_ifs
    · field_simp [h0, hZ]
    · simp
  constructor
  · rintro h v ⟨μ, hμ, hv⟩
    rw [hrot_eq μ v hv a, hrot_eq μ v hv b, mul_le_mul_iff_right₀ (inv_pos.mpr hE₀)]
    have hμ' := h μ hμ
    rw [hcond_eq μ (hEM μ hμ) a, hcond_eq μ (hEM μ hμ) b,
      mul_le_mul_iff_right₀ (inv_pos.mpr (hEM μ hμ))] at hμ'
    exact hμ'
  · intro h μ hμ
    let v : S → A → R := fun s x => (μ s / μ₀ s) * u s x
    have hv := h v ⟨μ, hμ, fun _ _ => rfl⟩
    rw [hrot_eq μ v (fun _ _ => rfl) a, hrot_eq μ v (fun _ _ => rfl) b,
      mul_le_mul_iff_right₀ (inv_pos.mpr hE₀)] at hv
    rw [hcond_eq μ (hEM μ hμ) a, hcond_eq μ (hEM μ hμ) b,
      mul_le_mul_iff_right₀ (inv_pos.mpr (hEM μ hμ))]
    exact hv

/-- **Break 1 of Belief–Value Rotation (Causal Interventions):**
When an agent compares two causal interventions inducing *different* physical state
distributions `ν₁, ν₂`, evaluating them with rotated utility `u' s = u s / ρ s` reverses
the ranking of `ν₁` vs. `ν₂` even though `(μ, u)` and `(μ', u')` agree on every passive act. -/
theorem rotation_breaks_under_intervention :
    ∃ (u : Bool → R) (ρ : Bool → R) (_ : ∀ s, 0 < ρ s)
      (ν₁ ν₂ : ProbDist Bool R),
      ν₂.expect u < ν₁.expect u ∧
      ν₁.expect (fun s => u s / ρ s) < ν₂.expect (fun s => u s / ρ s) := by
  let u : Bool → R := fun b => if b then 3 else 2
  let ρ : Bool → R := fun b => if b then 2 else (1 / 2 : R)
  have hρ : ∀ s, 0 < ρ s := by
    intro s; cases s <;> norm_num [ρ]
  refine ⟨u, ρ, hρ, ProbDist.dirac true, ProbDist.dirac false, ?_, ?_⟩
  · rw [expect_dirac, expect_dirac]; simp [u]; norm_num
  · rw [expect_dirac, expect_dirac]; simp [u, ρ]; norm_num

/-- **Break 2 of Belief–Value Rotation (Conditioned Maximin):**
Static maximin and conditioned unanimity both preserve the rotation `(M, u) ↔ (μ₀, U_M)`,
yet **conditioned maximin reverses**: Bayesian renormalization rescales each `μ ∈ M` by
its own event probability `μ(E)`, which does not cancel across `min`. -/
theorem rotation_breaks_maximin_after_cond :
    ∃ (μ₀ μ₁ μ₂ : ProbDist (Fin 3) R) (_hμ₀ : ∀ s, 0 < μ₀ s)
      (u : Fin 3 → Bool → R) (E : Fin 3 → Prop) (_ : DecidablePred E)
      (hE₀ : 0 < ∑ s : Fin 3, if E s then μ₀ s else 0)
      (hE₁ : 0 < ∑ s : Fin 3, if E s then μ₁ s else 0)
      (hE₂ : 0 < ∑ s : Fin 3, if E s then μ₂ s else 0),
      let v₁ : Fin 3 → Bool → R := fun s a => (μ₁ s / μ₀ s) * u s a
      let v₂ : Fin 3 → Bool → R := fun s a => (μ₂ s / μ₀ s) * u s a
      (∀ a, actValue μ₀ v₁ a = actValue μ₁ u a ∧ actValue μ₀ v₂ a = actValue μ₂ u a) ∧
      min (actValue (condProb μ₁ E hE₁) u false) (actValue (condProb μ₂ E hE₂) u false) <
        min (actValue (condProb μ₁ E hE₁) u true) (actValue (condProb μ₂ E hE₂) u true) ∧
      min (actValue (condProb μ₀ E hE₀) v₁ true) (actValue (condProb μ₀ E hE₀) v₂ true) <
        min (actValue (condProb μ₀ E hE₀) v₁ false) (actValue (condProb μ₀ E hE₀) v₂ false) := by
  let μ₀ : ProbDist (Fin 3) R :=
    ⟨![(1 / 3 : R), 1 / 3, 1 / 3],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; ring⟩
  let μ₁ : ProbDist (Fin 3) R :=
    ⟨![(1 / 2 : R), 1 / 4, 1 / 4],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; ring⟩
  let μ₂ : ProbDist (Fin 3) R :=
    ⟨![(1 / 8 : R), 1 / 8, 3 / 4],
      fun i => by fin_cases i <;> norm_num,
      by simp [Fin.sum_univ_three]; ring⟩
  have hμ₀ : ∀ s, 0 < μ₀ s := fun s => by fin_cases s <;> norm_num [μ₀]
  let u : Fin 3 → Bool → R := fun s a =>
    if a then (if s = 0 then 4 else 0) else (if s = 1 then 5 else 0)
  let E : Fin 3 → Prop := fun s => s ≠ 2
  have hE₀ : 0 < ∑ s : Fin 3, if E s then μ₀ s else 0 := by
    simp [E, μ₀, Fin.sum_univ_three]
  have hE₁ : 0 < ∑ s : Fin 3, if E s then μ₁ s else 0 := by
    simp [E, μ₁, Fin.sum_univ_three]; norm_num
  have hE₂ : 0 < ∑ s : Fin 3, if E s then μ₂ s else 0 := by
    simp [E, μ₂, Fin.sum_univ_three]
  refine ⟨μ₀, μ₁, μ₂, hμ₀, u, E, inferInstance, hE₀, hE₁, hE₂, ?_, ?_, ?_⟩
  · intro a
    constructor <;>
      · unfold actValue ProbDist.expect
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp only
        have h0 : μ₀ s ≠ 0 := (hμ₀ s).ne'
        field_simp [h0]
  · have h1f : actValue (condProb μ₁ E hE₁) u false = (5 / 3 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₁, u, Fin.sum_univ_three]; ring
    have h2f : actValue (condProb μ₂ E hE₂) u false = (5 / 2 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₂, u, Fin.sum_univ_three]; ring
    have h1t : actValue (condProb μ₁ E hE₁) u true = (8 / 3 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₁, u, Fin.sum_univ_three]; ring
    have h2t : actValue (condProb μ₂ E hE₂) u true = (2 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₂, u, Fin.sum_univ_three]; ring
    rw [h1f, h2f, h1t, h2t]
    rw [min_eq_left (by norm_num : (5 / 3 : R) ≤ 5 / 2),
      min_eq_right (by norm_num : (2 : R) ≤ 8 / 3)]
    norm_num
  · have h1t :
        actValue (condProb μ₀ E hE₀) (fun s a => (μ₁ s / μ₀ s) * u s a) true = (3 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₀, μ₁, u, Fin.sum_univ_three]; ring
    have h2t :
        actValue (condProb μ₀ E hE₀) (fun s a => (μ₂ s / μ₀ s) * u s a) true = (3 / 4 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₀, μ₂, u, Fin.sum_univ_three]; ring
    have h1f :
        actValue (condProb μ₀ E hE₀) (fun s a => (μ₁ s / μ₀ s) * u s a) false = (15 / 8 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₀, μ₁, u, Fin.sum_univ_three]; ring
    have h2f :
        actValue (condProb μ₀ E hE₀) (fun s a => (μ₂ s / μ₀ s) * u s a) false = (15 / 16 : R) := by
      unfold actValue condProb ProbDist.expect
      simp [E, μ₀, μ₂, u, Fin.sum_univ_three]; ring
    rw [h1t, h2t, h1f, h2f]
    rw [min_eq_right (by norm_num : (3 / 4 : R) ≤ 3),
      min_eq_right (by norm_num : (15 / 16 : R) ≤ 15 / 8)]
    norm_num

end OrderedCones

end ConesAndRotation

/-! ### §3. Sequential Decision Trees, Cycles, & Sophisticated vs. Myopic Choice -/

section SequentialTrees

variable {X R : Type*} [Fintype X] [DecidableEq X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Finite sequential decision tree with agent choice nodes and chance nodes over `R`. -/
inductive DecTree (X R : Type*) [Field R] [LinearOrder R] where
  | leaf (x : X)
  | choice {n : ℕ} (hn : 0 < n) (branches : Fin n → DecTree X R)
  | chance {n : ℕ} (prob : ProbDist (Fin n) R) (branches : Fin n → DecTree X R)

/-- A complete contingent strategy (plan) for a decision tree. -/
inductive Plan : DecTree X R → Type _ where
  | leaf (x : X) : Plan (.leaf x)
  | choice {n : ℕ} {hn : 0 < n} {branches : Fin n → DecTree X R}
      (i : Fin n) (cont : Plan (branches i)) : Plan (.choice hn branches)
  | chance {n : ℕ} (prob : ProbDist (Fin n) R) {branches : Fin n → DecTree X R}
      (cont : ∀ i : Fin n, Plan (branches i)) : Plan (.chance prob branches)

/-- Reduced terminal lottery induced by following a contingent plan `Plan t`. -/
def Plan.lottery : {t : DecTree X R} → Plan t → ProbDist X R
  | _, .leaf x => ProbDist.dirac x
  | _, .choice _ cont => cont.lottery
  | _, .chance prob cont => prob.bind (fun i => (cont i).lottery)

/-- Bellman optimal value of a decision tree `t` for a utility `u : X → R`. -/
def DecTree.optVal (u : X → R) : DecTree X R → R
  | .leaf x => u x
  | .choice (n := n) hn branches =>
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    finMax fun i => (branches i).optVal u
  | .chance prob branches => prob.expect fun i => (branches i).optVal u

/-- Every contingent plan's expected utility is bounded above by `DecTree.optVal u`. -/
theorem Plan.expect_lottery_le_optVal (u : X → R) :
    ∀ {t : DecTree X R} (π : Plan t), π.lottery.expect u ≤ t.optVal u
  | _, .leaf x => by simp [Plan.lottery, DecTree.optVal]
  | _, .choice (n := n) (hn := hn) (branches := branches) i cont => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    simp only [Plan.lottery, DecTree.optVal]
    exact le_trans (cont.expect_lottery_le_optVal u) (le_finMax (fun j => (branches j).optVal u) i)
  | _, .chance prob cont => by
    simp only [Plan.lottery, DecTree.optVal, ProbDist.expect_bind]
    exact prob.expect_mono fun i => (cont i).expect_lottery_le_optVal u

/-- Subtree-level dynamic consistency for a utility `u`: the plan achieves `optVal u` at the
root and recursively at every visited subtree. -/
def Plan.IsSubtreeOptimal (u : X → R) : {t : DecTree X R} → Plan t → Prop
  | .leaf _, .leaf _ => True
  | .choice hn branches, .choice _ cont =>
    cont.lottery.expect u = (DecTree.choice hn branches).optVal u ∧ cont.IsSubtreeOptimal u
  | .chance prob branches, .chance _ cont =>
    (prob.bind fun i => (cont i).lottery).expect u = (DecTree.chance prob branches).optVal u ∧
    ∀ i, (cont i).IsSubtreeOptimal u

/-- Subtree-level weak `coneLe U`-undominatedness: at every visited subtree, no alternative
plan strictly dominates the continuation uniformly across all `u ∈ U`. -/
def Plan.IsSubtreeWeaklyUndom (U : Set (X → R)) : {t : DecTree X R} → Plan t → Prop
  | .leaf _, .leaf _ => True
  | .choice hn branches, .choice _ cont =>
    (∀ π' : Plan (.choice hn branches), ¬ coneUniformStrict U cont.lottery π'.lottery) ∧
    cont.IsSubtreeWeaklyUndom U
  | .chance prob branches, .chance _ cont =>
    (∀ π' : Plan (.chance prob branches),
      ¬ coneUniformStrict U (prob.bind fun i => (cont i).lottery) π'.lottery) ∧
    ∀ i, (cont i).IsSubtreeWeaklyUndom U

/-- Subtree-level strict `coneLe U`-undominatedness: at every visited subtree, no alternative
plan strictly Pareto-dominates the continuation under `coneLe U`. -/
def Plan.IsSubtreeStrictlyUndom (U : Set (X → R)) : {t : DecTree X R} → Plan t → Prop
  | .leaf _, .leaf _ => True
  | .choice hn branches, .choice _ cont =>
    (∀ π' : Plan (.choice hn branches), ¬ StrictPref (coneLe U) cont.lottery π'.lottery) ∧
    cont.IsSubtreeStrictlyUndom U
  | .chance prob branches, .chance _ cont =>
    (∀ π' : Plan (.chance prob branches),
      ¬ StrictPref (coneLe U) (prob.bind fun i => (cont i).lottery) π'.lottery) ∧
    ∀ i, (cont i).IsSubtreeStrictlyUndom U

/-- **Dynamic Consistency (Bellman Existence) for Scalar Completions:**
Every decision tree `t` and utility `u : X → R` admits a subtree-optimal plan achieving
`t.optVal u` at the root and every visited subtree. -/
theorem DecTree.exists_subtreeOptimal_plan (u : X → R) :
    ∀ t : DecTree X R, ∃ π : Plan t, π.lottery.expect u = t.optVal u ∧ π.IsSubtreeOptimal u
  | .leaf x => ⟨.leaf x, by simp [Plan.lottery, DecTree.optVal], trivial⟩
  | .choice (n := n) hn branches => by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i, hi⟩ := finMax_exists (fun j : Fin n => (branches j).optVal u)
    obtain ⟨cont, hval, hsub⟩ := (branches i).exists_subtreeOptimal_plan u
    have hroot : cont.lottery.expect u = (DecTree.choice hn branches).optVal u := by
      simp only [DecTree.optVal, hval, hi]
    exact ⟨.choice i cont, hroot, hroot, hsub⟩
  | .chance prob branches => by
    have h := fun i => (branches i).exists_subtreeOptimal_plan u
    choose cont hval hsub using h
    have heq : (prob.bind fun i => (cont i).lottery).expect u =
        (DecTree.chance prob branches).optVal u := by
      simp only [DecTree.optVal, ProbDist.expect_bind]
      exact prob.expect_congr hval
    exact ⟨.chance prob cont, heq, heq, hsub⟩

/-- Any subtree-optimal plan for a member `u ∈ U` is dynamically weakly `U`-undominated
at every visited subtree. -/
theorem Plan.isSubtreeWeaklyUndom_of_optimal {U : Set (X → R)} {u : X → R} (hu : u ∈ U) :
    ∀ {t : DecTree X R} {π : Plan t}, π.IsSubtreeOptimal u → π.IsSubtreeWeaklyUndom U
  | .leaf _, .leaf _, _ => trivial
  | .choice _ _, .choice _ cont, h =>
    ⟨fun π' hdom => (hdom u hu).not_ge (by rw [h.1]; exact π'.expect_lottery_le_optVal u),
      cont.isSubtreeWeaklyUndom_of_optimal hu h.2⟩
  | .chance _ _, .chance _ cont, h =>
    ⟨fun π' hdom => (hdom u hu).not_ge (by rw [h.1]; exact π'.expect_lottery_le_optVal u),
      fun i => (cont i).isSubtreeWeaklyUndom_of_optimal hu (h.2 i)⟩

/-- **Dynamically Consistent Weakly Undominated Plans Exist for Arbitrary Cones:**
Every nonempty cone `U` and finite decision tree `t` admits a plan that is never uniformly
`U`-dominated at the root or at any visited subtree. -/
theorem DecTree.exists_cone_weakly_undom_plan {U : Set (X → R)} (hU : U.Nonempty)
    (t : DecTree X R) :
    ∃ π : Plan t, π.IsSubtreeWeaklyUndom U := by
  obtain ⟨u, hu⟩ := hU
  obtain ⟨π, _, hsub⟩ := t.exists_subtreeOptimal_plan u
  exact ⟨π, π.isSubtreeWeaklyUndom_of_optimal hu hsub⟩

/-- For any finite family of utilities `u : Fin k → X → R`, any subtree-optimal plan for the
equal-weight sum `∑ i, u i` is **strictly** Pareto `coneLe`-undominated at every subtree! -/
theorem Plan.isSubtreeStrictlyUndom_of_sumOptimal {k : ℕ} (u : Fin k → X → R) :
    ∀ {t : DecTree X R} {π : Plan t},
      π.IsSubtreeOptimal (fun x => ∑ i, u i x) →
      π.IsSubtreeStrictlyUndom (Set.range u) := by
  let uSum : X → R := fun x => ∑ i, u i x
  have hexpSum : ∀ p : ProbDist X R, p.expect uSum = ∑ i, p.expect (u i) := by
    intro p
    simp only [uSum, ProbDist.expect, Finset.mul_sum]
    rw [Finset.sum_comm]
  have hnoStrict : ∀ {t : DecTree X R} {p : ProbDist X R},
      p.expect uSum = t.optVal uSum →
      ∀ π' : Plan t, ¬ StrictPref (coneLe (Set.range u)) p π'.lottery := by
    intro t p hroot π' hdom
    have hle : ∀ i, p.expect (u i) ≤ π'.lottery.expect (u i) :=
      fun i => hdom.1 (u i) ⟨i, rfl⟩
    have hex : ∃ i, p.expect (u i) < π'.lottery.expect (u i) := by
      by_contra! hall
      exact hdom.2 (by rintro _ ⟨i, rfl⟩; exact hall i)
    obtain ⟨i₀, hi₀⟩ := hex
    have hlt : p.expect uSum < π'.lottery.expect uSum := by
      rw [hexpSum, hexpSum]
      exact Finset.sum_lt_sum (fun i _ => hle i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
    exact hlt.not_ge (by rw [hroot]; exact π'.expect_lottery_le_optVal uSum)
  intro t π hopt
  induction π with
  | leaf _ => trivial
  | choice _ cont ih =>
    exact ⟨hnoStrict hopt.1, ih hopt.2⟩
  | chance _ cont ih =>
    exact ⟨hnoStrict hopt.1, fun i => ih i (hopt.2 i)⟩

/-- **Dynamically Consistent Strictly Pareto-Undominated Plans for Finite Cones:**
Every finite family of utilities `u : Fin k → X → R` and finite decision tree `t` admits a
plan that is strictly `coneLe`-undominated at the root and at every visited subtree. -/
theorem DecTree.exists_finCone_strictly_undom_plan {k : ℕ} (u : Fin k → X → R)
    (t : DecTree X R) :
    ∃ π : Plan t, π.IsSubtreeStrictlyUndom (Set.range u) := by
  obtain ⟨π, _, hsub⟩ := t.exists_subtreeOptimal_plan (fun x => ∑ i, u i x)
  exact ⟨π, π.isSubtreeStrictlyUndom_of_sumOptimal u hsub⟩

/-- Sequential binary offer chain: at each step either stop at the current endowment or move
on to the next offer, culminating in `final`. -/
def offerChain (a : X) : List X → X → DecTree X R
  | [], final => .choice (n := 2) (by decide) ![DecTree.leaf a, DecTree.leaf final]
  | b :: rest, final => .choice (n := 2) (by decide) ![DecTree.leaf a, offerChain b rest final]

/-- A binary selector `sel` chooses one of its two arguments and always picks the strict winner
when one strictly beats the other under `rel`. -/
structure ValidBinSel {α : Type*} (rel : α → α → Prop) (sel : α → α → α) : Prop where
  sound : ∀ x y, sel x y = x ∨ sel x y = y
  respects_left : ∀ x y, StrictPref rel y x → sel x y = x
  respects_right : ∀ x y, StrictPref rel x y → sel x y = y

/-- Sophisticated backward-induction evaluation of an `offerChain` using binary selector `sel`
on outcome lotteries. -/
def evalOfferChain (sel : ProbDist X R → ProbDist X R → ProbDist X R)
    (a : X) : List X → X → ProbDist X R
  | [], final => sel (ProbDist.dirac a) (ProbDist.dirac final)
  | b :: rest, final => sel (ProbDist.dirac a) (evalOfferChain sel b rest final)

/-- A myopic strict-swap trajectory: every consecutive step strictly improves under `rel`. -/
def IsMyopicStrictTrajectory {α : Type*} (rel : α → α → Prop) {m : ℕ}
    (traj : Fin (m + 1) → α) : Prop :=
  ∀ k : Fin m, StrictPref rel (traj k.castSucc) (traj k.succ)

/-- **Myopic Cycle Money Pump (pure `Type*`, arbitrary length):**
Whenever a relation admits a strict improvement chain `a ≺ b ≺ c ≺ a⁻` whose endpoint
is strictly worse than its start (`a⁻ ≺ a`), a myopic strict-swap agent is pumped from
`a` to the strictly worse `a⁻`. -/
theorem myopic_cycle_money_pump {α : Type*} {rel : α → α → Prop}
    {a b c a_minus : α}
    (hab : StrictPref rel a b) (hbc : StrictPref rel b c)
    (hca : StrictPref rel c a_minus) (hloss : StrictPref rel a_minus a) :
    let traj : Fin 4 → α := ![a, b, c, a_minus]
    IsMyopicStrictTrajectory rel traj ∧
    traj 0 = a ∧ traj 3 = a_minus ∧ StrictPref rel (traj 3) (traj 0) := by
  refine ⟨fun k => ?_, rfl, rfl, hloss⟩
  fin_cases k
  · exact hab
  · exact hbc
  · exact hca

/-- **Sophisticated Backward Induction Is Unconditionally Immune to Finite Offer-Chain Pumps:**
Even when `rel` has arbitrary cycles, NO finite offer chain starting at `a` and terminating at
`a⁻` (with `a⁻ ≺ a`) can ever pump a sophisticated agent to `a⁻`. -/
theorem sophisticated_never_pumped_chain
    {rel : ProbDist X R → ProbDist X R → Prop}
    {sel : ProbDist X R → ProbDist X R → ProbDist X R}
    (hsel : ValidBinSel rel sel)
    {a a_minus : X} (hloss : StrictPref rel (ProbDist.dirac a_minus) (ProbDist.dirac a))
    (offers : List X) :
    evalOfferChain sel a offers a_minus ≠ ProbDist.dirac a_minus := by
  have hne : ProbDist.dirac (R := R) a ≠ ProbDist.dirac a_minus := by
    intro heq
    rw [heq] at hloss
    exact hloss.2 hloss.1
  cases offers with
  | nil =>
    simp only [evalOfferChain]
    rw [hsel.respects_left _ _ hloss]
    exact hne
  | cons b rest =>
    simp only [evalOfferChain]
    set w := evalOfferChain sel b rest a_minus
    by_cases hw : w = ProbDist.dirac a_minus
    · rw [hw, hsel.respects_left _ _ hloss]
      exact hne
    · rcases hsel.sound (ProbDist.dirac a) w with h | h
      · rw [h]; exact hne
      · rw [h]; exact hw

/-- **The Residual Automatic Push on Cyclic Sophisticated Agents (Offer-Order Dependence):**
Blocking money pumps via sophistication does not eliminate cyclic instability: on the exact
same 3-option set `{0, 1, 2}` with strict cycle `0 ≺ 1 ≺ 2 ≺ 0`, every option is uniquely
selected depending solely on the order of binary offers. -/
theorem sophisticated_order_dependent :
    ∃ (rel : ProbDist (Fin 3) R → ProbDist (Fin 3) R → Prop),
      ∀ (sel : ProbDist (Fin 3) R → ProbDist (Fin 3) R → ProbDist (Fin 3) R),
        ValidBinSel rel sel →
        evalOfferChain sel 0 [1] 2 = ProbDist.dirac 0 ∧
        evalOfferChain sel 1 [2] 0 = ProbDist.dirac 1 ∧
        evalOfferChain sel 2 [0] 1 = ProbDist.dirac 2 := by
  let rel : ProbDist (Fin 3) R → ProbDist (Fin 3) R → Prop := fun p q =>
    (p = ProbDist.dirac 0 ∧ q = ProbDist.dirac 1) ∨
    (p = ProbDist.dirac 1 ∧ q = ProbDist.dirac 2) ∨
    (p = ProbDist.dirac 2 ∧ q = ProbDist.dirac 0)
  have hne01 : ProbDist.dirac (R := R) (0 : Fin 3) ≠ ProbDist.dirac 1 := by
    intro h
    have := congrArg (fun d : ProbDist (Fin 3) R => d 0) h
    simp at this
  have hne12 : ProbDist.dirac (R := R) (1 : Fin 3) ≠ ProbDist.dirac 2 := by
    intro h
    have := congrArg (fun d : ProbDist (Fin 3) R => d 1) h
    simp at this
  have hne20 : ProbDist.dirac (R := R) (2 : Fin 3) ≠ ProbDist.dirac 0 := by
    intro h
    have := congrArg (fun d : ProbDist (Fin 3) R => d 2) h
    simp at this
  have h01 : StrictPref rel (ProbDist.dirac 0) (ProbDist.dirac 1) := by
    refine ⟨Or.inl ⟨rfl, rfl⟩, ?_⟩
    rintro (⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩)
    · exact hne01.symm h1
    · exact hne20 h2.symm
    · exact hne12 h1
  have h12 : StrictPref rel (ProbDist.dirac 1) (ProbDist.dirac 2) := by
    refine ⟨Or.inr (Or.inl ⟨rfl, rfl⟩), ?_⟩
    rintro (⟨h1, _⟩ | ⟨h1, _⟩ | ⟨_, h2⟩)
    · exact hne20 h1
    · exact hne12.symm h1
    · exact hne01 h2.symm
  have h20 : StrictPref rel (ProbDist.dirac 2) (ProbDist.dirac 0) := by
    refine ⟨Or.inr (Or.inr ⟨rfl, rfl⟩), ?_⟩
    rintro (⟨_, h2⟩ | ⟨h1, _⟩ | ⟨h1, _⟩)
    · exact hne12 h2.symm
    · exact hne01 h1
    · exact hne20.symm h1
  refine ⟨rel, fun sel hsel => ?_⟩
  refine ⟨?_, ?_, ?_⟩
  · simp only [evalOfferChain]
    rw [hsel.respects_right _ _ h12, hsel.respects_left _ _ h20]
  · simp only [evalOfferChain]
    rw [hsel.respects_right _ _ h20, hsel.respects_left _ _ h01]
  · simp only [evalOfferChain]
    rw [hsel.respects_right _ _ h01, hsel.respects_left _ _ h12]

end SequentialTrees

/-! ### §4. Acyclic Cone Pump, Negative VOI, Monotone Cone Commitment, & Foreign Lock-In -/

section ConeDynamics

section PureOrderCone

variable {α R : Type*} [LinearOrder R]

/-- Pointwise cone weak dominance on an arbitrary option type `α`. -/
def valConeLe (U : Set (α → R)) (x y : α) : Prop :=
  ∀ u ∈ U, u x ≤ u y

/-- Uniform strict dominance on `α`: every `u ∈ U` strictly prefers `y` to `x`. -/
def valConeUniformStrict (U : Set (α → R)) (x y : α) : Prop :=
  ∀ u ∈ U, u x < u y

/-- A single pairwise step `x → y` is `U`-undominated if `x` does not strictly beat `y`
under `valConeLe U`. -/
def IsConeUndominatedStep (U : Set (α → R)) (x y : α) : Prop :=
  ¬ StrictPref (valConeLe U) y x

/-- The sub-cone of `U₀` still consistent with a history `h` of revealed pairwise choices
`(chosen, rejected)`, requiring `u rejected ≤ u chosen` for every past choice. -/
def revealedCone (U₀ : Set (α → R)) (h : List (α × α)) : Set (α → R) :=
  {u ∈ U₀ | ∀ c ∈ h, u c.2 ≤ u c.1}

/-- The list of pairwise step commitments `(traj (k+1), traj k)` along a trajectory. -/
def stepHistory {m : ℕ} (traj : Fin (m + 1) → α) : List (α × α) :=
  (List.finRange m).map fun k => (traj k.succ, traj k.castSucc)

/-- Monotonicity of `revealedCone` under appending new revealed commitments. -/
theorem revealedCone_append (U₀ : Set (α → R)) (h₁ h₂ : List (α × α)) :
    revealedCone U₀ (h₁ ++ h₂) = revealedCone (revealedCone U₀ h₁) h₂ := by
  ext u
  simp only [revealedCone, Set.mem_ofPred_eq, List.mem_append]
  exact ⟨fun ⟨hu, h⟩ => ⟨⟨hu, fun c hc => h c (Or.inl hc)⟩, fun c hc => h c (Or.inr hc)⟩,
    fun ⟨⟨hu, h1⟩, h2⟩ => ⟨hu, fun c hc => hc.elim (h1 c) (h2 c)⟩⟩

theorem revealedCone_subset (U₀ : Set (α → R)) (h₁ h₂ : List (α × α)) :
    revealedCone U₀ (h₁ ++ h₂) ⊆ revealedCone U₀ h₁ := by
  rw [revealedCone_append]
  exact fun _ hu => hu.1

/-- **Monotone Cone Commitment Blocks Every Strict `U₀`-Dominated Sequential Pump:**
Whenever a trajectory `traj : Fin (m + 1) → α` keeps `revealedCone U₀ (stepHistory traj)`
nonempty, NO later state `traj j` can EVER be strictly `U₀`-dominated by ANY earlier state
`traj i` (`i ≤ j`), over arbitrarily many steps and without collapsing `U₀` to a scalar! -/
theorem monotone_cone_never_strictly_dominated (U₀ : Set (α → R)) {m : ℕ}
    (traj : Fin (m + 1) → α)
    (hcons : (revealedCone U₀ (stepHistory traj)).Nonempty)
    {i j : Fin (m + 1)} (hij : i ≤ j) :
    (∃ u ∈ U₀, u (traj i) ≤ u (traj j)) ∧ ¬ valConeUniformStrict U₀ (traj j) (traj i) := by
  obtain ⟨u, huU, hstep⟩ := hcons
  have hmono : ∀ (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1), a ≤ b →
      u (traj ⟨a, ha⟩) ≤ u (traj ⟨b, hb⟩) := by
    intro a b ha hb hab
    induction b with
    | zero =>
      have : a = 0 := Nat.le_zero.mp hab
      subst this
      exact le_rfl
    | succ b ih =>
      rcases Nat.eq_or_lt_of_le hab with rfl | hlt
      · exact le_rfl
      · have hle : a ≤ b := Nat.le_of_lt_succ hlt
        have hb' : b < m + 1 := Nat.lt_of_succ_lt hb
        have hk : b < m := Nat.lt_of_succ_lt_succ hb
        have hprev := ih hb' hle
        have hmem : (traj ⟨b + 1, hb⟩, traj ⟨b, hb'⟩) ∈ stepHistory traj := by
          unfold stepHistory
          exact List.mem_map.mpr ⟨⟨b, hk⟩, List.mem_finRange _, rfl⟩
        exact le_trans hprev (hstep _ hmem)
  have hle : u (traj i) ≤ u (traj j) := hmono i.1 j.1 i.2 j.2 hij
  exact ⟨⟨u, huU, hle⟩, fun hdom => (hdom u huU).not_ge hle⟩

/-- **Bewley Status-Quo Inertia Never Moves Across Incomparable Options:**
A strict Bewley step (requiring every `u ∈ U₀` to weakly endorse the move) forbids moving
between any incomparable pair. -/
theorem bewley_never_moves_incomp (U₀ : Set (α → R)) {x y : α}
    (hincomp : Incomp (valConeLe U₀) x y) :
    ¬ valConeLe U₀ x y :=
  hincomp.1

end PureOrderCone

section FieldConeDynamics

variable {S A R : Type*} [Fintype S] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **The Acyclic Cone Pump (2 steps, zero cycles!):**
Even for a 2-utility cone `U = {u₁, u₂}` (completely transitive and acyclic!), an agent that
makes myopic `U`-undominated swaps can be pumped in two steps from `(0, 0)` to `(-1, -1)` —
strictly worse under EVERY `u ∈ U`. -/
theorem acyclic_cone_pump :
    ∃ (U : Set (Fin 3 → R)),
      U.Nonempty ∧
      IsPreorderRel (valConeLe U) ∧
      IsConeUndominatedStep U 0 1 ∧
      IsConeUndominatedStep U 1 2 ∧
      valConeUniformStrict U 2 0 := by
  let u₁ : Fin 3 → R := ![0, 2, -1]
  let u₂ : Fin 3 → R := ![0, -3, -1]
  let U : Set (Fin 3 → R) := {u₁, u₂}
  refine ⟨U, ⟨u₁, by simp [U]⟩,
    ⟨fun _ _ _ => le_rfl, fun _ _ _ h1 h2 u hu => le_trans (h1 u hu) (h2 u hu)⟩, ?_, ?_, ?_⟩
  · intro h10
    have := h10.1 u₁ (by simp [U])
    simp [u₁] at this
    linarith
  · intro h21
    have := h21.1 u₂ (by simp [U])
    simp [u₂] at this
  · intro u hu
    rcases hu with rfl | rfl <;> simp [u₁, u₂]

/-- **Cross-Branch Cone Consistency Guarantees Nonnegative Value of Information:**
If there exists at least one single completion `u ∈ U` that jointly rationalizes the informed
contingency plan `π : S → A` against the blind option `a₀` in every state `s`, then free
information can NEVER produce an informed plan strictly `U`-dominated by `a₀`. -/
theorem consistent_plan_nonneg_voi (p : ProbDist S R) (U : Set (S → A → R))
    (a₀ : A) (π : S → A)
    (hcons : ∃ u ∈ U, ∀ s, u s a₀ ≤ u s (π s)) :
    ¬ (∀ u ∈ U, p.expect (fun s => u s (π s)) < p.expect (fun s => u s a₀)) := by
  rintro hdom
  obtain ⟨u, hu, hrat⟩ := hcons
  have hle : p.expect (fun s => u s a₀) ≤ p.expect (fun s => u s (π s)) :=
    p.expect_mono hrat
  exact (hdom u hu).not_ge hle

/-- **Negative Value of Information for State-by-State Incomplete Choice:**
With a 2-utility cone `U = {u₁, u₂}` and a fair coin `S = Bool`, blind choice uniquely forces
the safe option `A = (2, 2)`, whereas free information lets state-by-state `U`-undominated
tie-breaking pick `B = (3, 0)` on `true` and `C = (0, 3)` on `false`, yielding `(3/2, 3/2)` —
strictly `U`-dominated even by paying a fee `1/4` to destroy the information (`7/4, 7/4`). -/
theorem cone_negative_voi_strict_dominance :
    ∃ (p : ProbDist Bool R) (U : Set (Bool → Fin 3 → R)) (π : Bool → Fin 3),
      (∀ u ∈ U, p.expect (fun s => u s 1) < p.expect (fun s => u s 0) ∧
                p.expect (fun s => u s 2) < p.expect (fun s => u s 0)) ∧
      (∀ s (a : Fin 3), ¬ StrictPref (valConeLe {f | ∃ u ∈ U, f = u s}) (π s) a) ∧
      (∀ u ∈ U, p.expect (fun s => u s (π s)) < p.expect (fun s => u s 0) - (1 / 4 : R)) := by
  let p : ProbDist Bool R :=
    ⟨fun _ => (1 / 2 : R), fun _ => by norm_num, by simp⟩
  let u₁ : Bool → Fin 3 → R := fun s =>
    if s then ![2, 3, -1] else ![2, -1, 0]
  let u₂ : Bool → Fin 3 → R := fun s =>
    if s then ![2, 0, -1] else ![2, -1, 3]
  let U : Set (Bool → Fin 3 → R) := {u₁, u₂}
  let π : Bool → Fin 3 := fun s => if s then 1 else 2
  refine ⟨p, U, π, ?_, ?_, ?_⟩
  · intro u hu
    rcases hu with rfl | rfl <;>
      · constructor <;> (simp [p, u₁, u₂, ProbDist.expect]; norm_num)
  · intro s a hdom
    cases s
    · have h2 := hdom.1 (u₂ false) ⟨u₂, by simp [U], rfl⟩
      fin_cases a
      · simp [π, u₂] at h2; linarith
      · simp [π, u₂] at h2; linarith
      · exact hdom.2 hdom.1
    · have h1 := hdom.1 (u₁ true) ⟨u₁, by simp [U], rfl⟩
      fin_cases a
      · simp [π, u₁] at h1; linarith
      · exact hdom.2 hdom.1
      · simp [π, u₁] at h1; linarith
  · intro u hu
    rcases hu with rfl | rfl <;>
      · simp [p, u₁, u₂, π, ProbDist.expect]; norm_num

/-- **Monotone Cone Commitment Strictly Separates from Both Myopic Tie-Breaking and Bewley
Paralysis:** on the exact `acyclic_cone_pump` cone `U = {u₁, u₂}`, monotone commitment
(1) *permits* moving across the incomparable pair `0 → 1` (which Bewley forbids), and
(2) *immediately blocks* the pump leg `1 → 2` (which myopic choice allows). -/
theorem monotone_cone_beats_bewley :
    ∃ (U : Set (Fin 3 → R)),
      Incomp (valConeLe U) 0 1 ∧
      (revealedCone U [(1, 0)]).Nonempty ∧
      revealedCone U [(1, 0), (2, 1)] = ∅ := by
  let u₁ : Fin 3 → R := ![0, 2, -1]
  let u₂ : Fin 3 → R := ![0, -3, -1]
  let U : Set (Fin 3 → R) := {u₁, u₂}
  refine ⟨U, ?_, ?_, ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h u₂ (by simp [U]); simp [u₂] at this; linarith
    · have := h u₁ (by simp [U]); simp [u₁] at this; linarith
  · refine ⟨u₁, by simp [U], ?_⟩
    intro c hc
    rcases List.mem_singleton.mp hc with rfl
    simp [u₁]
  · ext u
    simp only [revealedCone, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hu h
    rcases hu with rfl | rfl
    · have h21 := h (2, 1) (by simp)
      simp [u₁] at h21
      linarith
    · have h10 := h (1, 0) (by simp)
      simp [u₂] at h10
      linarith

/-- **Alignment Warning — Foreign Tie-Breaker Early Lock-In:**
For ANY high-stakes regret threshold `M > 0`, there is a human cone `U_H = {u₁, u₂}` where
steering a *single* unit-stakes incomparable tie-break (`0` vs. `1`) under monotone cone
commitment permanently eliminates `u₁`, forcing the agent on a later high-stakes decision
(`2` vs. `3`) to pick `3` — incurring regret `M` under `u₁ ∈ U_H` even though the agent
never violated monotone cone consistency! -/
theorem foreign_tiebreak_early_lockin (M : R) (hM : 0 < M) :
    ∃ (U_H : Set (Fin 4 → R)) (u₁ u₂ : Fin 4 → R),
      U_H = {u₁, u₂} ∧
      Incomp (valConeLe U_H) 0 1 ∧
      (∀ u ∈ U_H, |u 0 - u 1| ≤ 1) ∧
      revealedCone U_H [(1, 0)] = {u₂} ∧
      valConeUniformStrict (revealedCone U_H [(1, 0)]) 2 3 ∧
      u₁ 2 - u₁ 3 = M ∧ 0 < u₁ 2 - u₁ 3 := by
  let u₁ : Fin 4 → R := ![1, 0, M, 0]
  let u₂ : Fin 4 → R := ![0, 1, 0, 1]
  let U_H : Set (Fin 4 → R) := {u₁, u₂}
  have hlock : revealedCone U_H [(1, 0)] = {u₂} := by
    ext u
    simp only [revealedCone, Set.mem_ofPred_eq, Set.mem_singleton_iff, List.mem_singleton,
      forall_eq, U_H, Set.mem_insert_iff]
    constructor
    · rintro ⟨rfl | rfl, h10⟩
      · simp [u₁] at h10
        linarith
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by simp [u₂]⟩
  refine ⟨U_H, u₁, u₂, rfl, ?_, ?_, hlock, ?_, ?_, ?_⟩
  · refine ⟨fun h => ?_, fun h => ?_⟩
    · have := h u₁ (by simp [U_H]); simp [u₁] at this; linarith
    · have := h u₂ (by simp [U_H]); simp [u₂] at this; linarith
  · intro u hu
    rcases hu with rfl | rfl <;> simp [u₁, u₂]
  · rw [hlock]
    intro u hu
    rw [Set.mem_singleton_iff.mp hu]
    simp [u₂]
  · simp [u₁]
  · simpa [u₁] using hM

end FieldConeDynamics

end ConeDynamics

/-! ### §5. Minimal History-Lifting & Sufficient Summaries (`Type*`, zero numbers) -/

section HistoryLifting

variable {E X S : Type*}

/-- A history-dependent choice rule selecting from menus based on the recorded history `List E`. -/
abbrev HistoryRule (E X : Type*) := List E → ChoiceRule X

/-- `H` lifts cleanly to a Markovian rule on summary space `S` via `σ : List E → S`. -/
def LiftsThrough (H : HistoryRule E X) (σ : List E → S) : Prop :=
  ∃ C : S → ChoiceRule X, ∀ h, H h = C (σ h)

/-- Equivalence relation identifying histories with identical choice behavior on all menus. -/
def historyKer (H : HistoryRule E X) : Setoid (List E) :=
  Setoid.ker H

/-- **Exact History-Summary Criterion:**
A path-dependent choice rule `H` factors as a Markovian rule over summary `σ : List E → S`
iff `σ` distinguishes every pair of histories on which `H` behaves differently. -/
theorem history_summary_iff (H : HistoryRule E X) (σ : List E → S) :
    LiftsThrough H σ ↔ Setoid.ker σ ≤ historyKer H := by
  classical
  constructor
  · rintro ⟨C, hC⟩ h₁ h₂ hσ
    change H h₁ = H h₂
    rw [hC h₁, hC h₂, hσ]
  · intro hle
    refine ⟨fun s =>
      if hs : ∃ h, σ h = s then H hs.choose else fun _ => ∅, ?_⟩
    intro h
    have hex : ∃ h', σ h' = σ h := ⟨h, rfl⟩
    simp only [hex, ↓reduceDIte]
    exact (hle hex.choose_spec).symm

/-- Choice rule induced by monotone cone commitment: given past pairwise choices `h`, an option
`x ∈ M` is admissible iff committing to `x` over every rival `y ∈ M` leaves the revealed cone
nonempty. -/
def monotoneConeRule {α R : Type*} [LinearOrder R]
    (U₀ : Set (α → R)) : HistoryRule (α × α) α :=
  fun h M => {x ∈ M | ∃ u ∈ revealedCone U₀ h, ∀ y ∈ M, u y ≤ u x}

/-- **Revealed Cone Is a Sufficient History Summary:**
The path-dependent `monotoneConeRule U₀` lifts cleanly to a Markovian choice rule whose only
state is the surviving cone `revealedCone U₀ h ⊆ U₀` — forgetting the ordering and details
of past menus. -/
theorem monotone_cone_lifts_to_revealedCone
    {α R : Type*} [LinearOrder R]
    (U₀ : Set (α → R)) :
    LiftsThrough (monotoneConeRule U₀) (revealedCone U₀) :=
  ⟨fun U M => {x ∈ M | ∃ u ∈ U, ∀ y ∈ M, u y ≤ u x}, fun _ => rfl⟩

end HistoryLifting

end Rati.Values
