/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.PreferenceFoundations
import Rati.Irrationality.OntologyAndDrift
import Rati.Condensation.CommonPart
import Rati.Condensation.LearnablePart
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Value Ontology, Coarsening, Concept Splitting, and the Condensation Bridge

Builds directly on `Rati.Values.PreferenceFoundations` to formalize what happens when
preferences on a rich underlying space of histories/worlds `H` are projected through a
coarse ontology `φ : H → C` and then refined via a concept-splitting map `π : C' ↠ C`.

## Core Results

1. **Order-Theoretic Coarsening & Ontology Cracks (§1, pure `Type*`, zero numbers):**
   * `coarseUnanimous`, `coarseLe`, `IsValuePure`, `IsOntologyFaithful`.
   * `coarseUnanimous_refl_iff_valuePure`: a coarse concept is self-consistent under
     unanimous comparison iff it is value-pure (zero intra-fiber value disagreement).
   * `coarseLe_isPreorder_of_surj`: coarsening any preorder along a surjective `φ : H → C`
     always yields a (generally incomplete) preorder on `C`.
   * `isOntologyFaithful_iff_factors` & `isOntologyFaithful_util_iff`: exact equivalence
     between zero ontology cracks and `Function.FactorsThrough`.

2. **Coarsening Generates Unresolved Cones & Apparent Cycles (§2, ordered field `R`):**
   * `sectionCone` & `fiberBox`: the cone of valuations consistent with a fine scalar utility
     `u : H → R` up to coarsening `φ : H → C`.
   * `valConeLe_sectionCone_iff_coarseLe`: exact `↔` proving that coarsening a sharp scalar
     utility `u` along `φ` canonically equals the unresolved cone `sectionCone φ u`.
   * `fiberBox_anti_of_refines`, `valConeLe_fiberBox_mono_of_refines`,
     `fiberBox_eq_singleton_iff_faithful`, and `fiberBoxCone_anti_of_refines`: concept
     refinement monotonically shrinks the uncertainty cone, resolves incomparabilities
     without flipping settled strict preferences, commutes with reflective narrowing of `U`,
     and collapses to `{u}` iff `u` factors through `φ`.
   * `hasFiberBound_of_mem_fiberBox`: direct bridge to `Irrationality.HasFiberBound` and
     `ontology_mismatch_regret_le`.
   * `coarsening_induces_apparent_cycle` vs. `faithful_fiberMajority_isCompletePreorder`:
     a 100% transitive, scalar fine utility can project to a strict 3-cycle under pairwise
     fiber-majority comparison (Efron-style coarsening cycle), and refining to a
     value-faithful ontology restores a complete transitive preorder!

3. **Concept Cloning vs. Splitting, Share Collapse, & Weight Conservation (§3):**
   * `finMin_reindex_surj`: worst-case/objection aggregation (like cone unanimity in
     `coneLe_reindex_surj`) is automatically clone-proof.
   * `scalar_sum_clone_hijack` & `budget_share_clone_collapse`: naive scalar sums and
     equal-weight budget/geometric sharing (even with logarithmic pull `1`!) collapse under
     concept cloning, driving any rival concern's share below arbitrary `ε > 0`.
   * `no_anonymous_positive_share_cloneProof`: value-ontology twin of
     `CarvingInvariance.no_anonymous_pareto_cloneProof`.
   * `split_weight_conservation_iff`: exact characterization of bystander-share preservation
     under concept splitting via provenance-conserving weight splits `∑_{j ∈ S} w' j = w i₀`.

4. **First Formal `human-values` ↔ `condensation` Bridge (§4):**
   * `commonPart_valueFaithful_iff`: Gács–Körner `Condensation.part obs A` has zero value
     cracks for `u` iff every observer `i ∈ A` determines `u`.
   * `commonPart_refinement_shrinks_fiberBox`, `commonPart_more_readers_widens_fiberBox`,
     `commonPart_restrict_shrinks_fiberBox`: refining views or deductively restricting worlds
     shrinks the shared value-uncertainty cone, while requiring agreement across more readers
     widens it.
   * `commonPart_crack_lower_bound` & `commonPart_zero_regret_of_all_determine`: sharp
     shared-ontology regret dichotomy bridging `Condensation.part` and `OntologyAndDrift`.
   * `learnablePart_valueFaithful_iff`: asymptotic noisy-channel bridge to
     `Condensation.CommonRecovery.Learns` and `learnablePart`.
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Irrationality Rati.Condensation

/-! ### §1. Pure Order-Theoretic Coarsening & Ontology Cracks (`Type*`, zero numbers) -/

section PureCoarsening

variable {H C C' : Type*}

/-- Unanimous coarse preference induced by `(H, rel)` along `φ : H → C`:
every fine realization of `c₂` weakly beats every fine realization of `c₁`. -/
def coarseUnanimous (φ : H → C) (rel : H → H → Prop) (c₁ c₂ : C) : Prop :=
  ∀ h₁ h₂, φ h₁ = c₁ → φ h₂ = c₂ → rel h₁ h₂

/-- Reflexive coarse preorder induced by `(H, rel)` along `φ : H → C`. -/
def coarseLe (φ : H → C) (rel : H → H → Prop) (c₁ c₂ : C) : Prop :=
  c₁ = c₂ ∨ coarseUnanimous φ rel c₁ c₂

/-- A coarse concept `c` is **value-pure** (has no ontology crack) if all fine histories
in its fiber `φ⁻¹(c)` are mutually `rel`-indifferent. -/
def IsValuePure (φ : H → C) (rel : H → H → Prop) (c : C) : Prop :=
  ∀ h₁ h₂, φ h₁ = c → φ h₂ = c → Indiff rel h₁ h₂

/-- An ontology `φ : H → C` is **value-faithful** for `rel` if every coarse concept is
value-pure. -/
def IsOntologyFaithful (φ : H → C) (rel : H → H → Prop) : Prop :=
  ∀ c, IsValuePure φ rel c

/-- **Order-theoretic characterization of an ontology crack:**
A coarse concept `c` is self-consistent under `coarseUnanimous` iff `c` is value-pure. -/
theorem coarseUnanimous_refl_iff_valuePure (φ : H → C) (rel : H → H → Prop) (c : C) :
    coarseUnanimous φ rel c c ↔ IsValuePure φ rel c := by
  constructor
  · intro h h₁ h₂ h1 h2
    exact ⟨h h₁ h₂ h1 h2, h h₂ h₁ h2 h1⟩
  · intro h h₁ h₂ h1 h2
    exact (h h₁ h₂ h1 h2).1

/-- Coarsening any preorder along a surjective ontology map always yields a (generally
incomplete) preorder on coarse concepts `C`. -/
theorem coarseLe_isPreorder_of_surj {φ : H → C} (hsurj : Function.Surjective φ)
    {rel : H → H → Prop} (hp : IsPreorderRel rel) :
    IsPreorderRel (coarseLe φ rel) := by
  refine ⟨fun _ => Or.inl rfl, ?_⟩
  intro c₁ c₂ c₃ h12 h23
  rcases h12 with rfl | h12
  · exact h23
  · rcases h23 with rfl | h23
    · exact Or.inr h12
    · right
      intro h₁ h₃ hφ1 hφ3
      obtain ⟨h₂, hφ2⟩ := hsurj c₂
      exact hp.trans (h12 h₁ h₂ hφ1 hφ2) (h23 h₂ h₃ hφ2 hφ3)

/-- **Exact Factorization Theorem for Preorders:**
For any preorder `rel` on `H`, an ontology `φ : H → C` is value-faithful iff `rel` factors
exactly through `φ` (`rel h₁ h₂ ↔ relC (φ h₁) (φ h₂)` for some relation `relC` on `C`). -/
theorem isOntologyFaithful_iff_factors (φ : H → C) {rel : H → H → Prop} (hp : IsPreorderRel rel) :
    IsOntologyFaithful φ rel ↔
      ∃ relC : C → C → Prop, ∀ h₁ h₂, rel h₁ h₂ ↔ relC (φ h₁) (φ h₂) := by
  constructor
  · intro hfaith
    refine ⟨fun c₁ c₂ => ∃ x y, φ x = c₁ ∧ φ y = c₂ ∧ rel x y, fun h₁ h₂ => ?_⟩
    constructor
    · intro hrel
      exact ⟨h₁, h₂, rfl, rfl, hrel⟩
    · rintro ⟨x, y, hx, hy, hxy⟩
      have h1x : rel h₁ x := (hfaith (φ h₁) h₁ x rfl hx).1
      have hy2 : rel y h₂ := (hfaith (φ h₂) y h₂ hy rfl).1
      exact hp.trans (hp.trans h1x hxy) hy2
  · rintro ⟨relC, hfac⟩ c h₁ h₂ h1 h2
    have hrefl : relC c c := by
      have := (hfac h₁ h₁).mp (hp.refl h₁)
      rwa [h1] at this
    refine ⟨(hfac h₁ h₂).mpr ?_, (hfac h₂ h₁).mpr ?_⟩
    · rwa [h1, h2]
    · rwa [h1, h2]

/-- For a linearly ordered valuation `u : H → R`, `φ : H → C` is value-faithful iff `u`
factors cleanly through `φ` (`Function.FactorsThrough u φ`). -/
theorem isOntologyFaithful_util_iff {R : Type*} [LinearOrder R] (φ : H → C) (u : H → R) :
    IsOntologyFaithful φ (fun x y => u x ≤ u y) ↔ Function.FactorsThrough u φ := by
  constructor
  · intro hfaith h₁ h₂ heq
    have hind := hfaith (φ h₁) h₁ h₂ rfl heq.symm
    exact le_antisymm hind.1 hind.2
  · intro hfac c h₁ h₂ h1 h2
    have heq : u h₁ = u h₂ := hfac (h1.trans h2.symm)
    exact ⟨heq.le, heq.ge⟩

/-- Refining an ontology (`φ` factors through `φ'`) preserves value-faithfulness. -/
theorem isOntologyFaithful_of_refines {φ : H → C} {φ' : H → C'}
    (href : Function.FactorsThrough φ φ') {rel : H → H → Prop}
    (hfaith : IsOntologyFaithful φ rel) :
    IsOntologyFaithful φ' rel :=
  fun _ h₁ h₂ h1 h2 => hfaith (φ h₁) h₁ h₂ rfl (href (h2.trans h1.symm))

end PureCoarsening

/-! ### §2. Coarsening Generates Unresolved Cones & Apparent Cycles (arbitrary ordered field `R`) -/

section CoarseningConesAndCycles

section FiberCones

variable {H C C' R : Type*} [LinearOrder R]

/-- The cone of coarse utilities `v : C → R` obtained by pulling `u : H → R` back along
all possible fiber sections `s : C → H` (`φ ∘ s = id`). -/
def sectionCone (φ : H → C) (u : H → R) : Set (C → R) :=
  {v | ∃ s : C → H, (∀ c, φ (s c) = c) ∧ v = u ∘ s}

/-- **Coarsening a Sharp Scalar Utility Canonically Produces an Unresolved Cone (`↔`):**
For any surjective coarsening `φ : H → C` and any fine scalar utility `u : H → R`,
the cone preference `valConeLe (sectionCone φ u)` coincides *identically* with the
order-theoretic coarse preorder `coarseLe φ (fun x y => u x ≤ u y)`! -/
theorem valConeLe_sectionCone_iff_coarseLe {φ : H → C} (hsurj : Function.Surjective φ)
    (u : H → R) (c₁ c₂ : C) :
    valConeLe (sectionCone φ u) c₁ c₂ ↔ coarseLe φ (fun x y => u x ≤ u y) c₁ c₂ := by
  classical
  constructor
  · intro hcone
    by_cases heq : c₁ = c₂
    · exact Or.inl heq
    · right
      intro h₁ h₂ hφ1 hφ2
      choose s₀ hs₀ using hsurj
      let s : C → H := fun c => if c = c₁ then h₁ else if c = c₂ then h₂ else s₀ c
      have hs : ∀ c, φ (s c) = c := by
        intro c
        by_cases hc1 : c = c₁
        · subst hc1; simp [s, hφ1]
        · by_cases hc2 : c = c₂
          · subst hc2; simp [s, hc1, hφ2]
          · simp [s, hc1, hc2, hs₀ c]
      have hle := hcone (u ∘ s) ⟨s, hs, rfl⟩
      simpa [s, heq, Ne.symm heq] using hle
  · rintro hcoarse v ⟨s, hs, rfl⟩
    rcases hcoarse with rfl | hunan
    · exact le_rfl
    · exact hunan (s c₁) (s c₂) (hs c₁) (hs c₂)

/-- The **fiber-box cone** on `H` induced by coarsening `u : H → R` through `φ : H → C`:
every valuation `w : H → R` whose value at each `h` lies between two realizations in
the same `φ`-fiber `φ⁻¹(φ h)`. -/
def fiberBox (φ : H → C) (u : H → R) : Set (H → R) :=
  {w | ∀ h : H, ∃ h₁ h₂ : H, φ h₁ = φ h ∧ φ h₂ = φ h ∧ u h₁ ≤ w h ∧ w h ≤ u h₂}

/-- The true utility `u` always lies inside its own coarsened cone `fiberBox φ u`. -/
theorem mem_fiberBox_self (φ : H → C) (u : H → R) : u ∈ fiberBox φ u :=
  fun h => ⟨h, h, rfl, rfl, le_rfl, le_rfl⟩

/-- **Concept Splitting Monotonically Shrinks the Uncertainty Cone:**
Whenever `φ' : H → C'` refines `φ : H → C` (`Function.FactorsThrough φ φ'`), the refined
fiber-box cone is contained in the coarse fiber-box cone. -/
theorem fiberBox_anti_of_refines {φ : H → C} {φ' : H → C'}
    (href : Function.FactorsThrough φ φ') (u : H → R) :
    fiberBox φ' u ⊆ fiberBox φ u := by
  intro w hw h
  obtain ⟨h₁, h₂, h1, h2, hlo, hhi⟩ := hw h
  exact ⟨h₁, h₂, href h1, href h2, hlo, hhi⟩

/-- **Concept Splitting Resolves Incomparabilities Without Flipping Settled Preferences:**
Refining `φ` to `φ'` monotonically extends both the unanimous weak order `valConeLe` and
uniform strict dominance `valConeUniformStrict` on `H`. -/
theorem valConeLe_fiberBox_mono_of_refines {φ : H → C} {φ' : H → C'}
    (href : Function.FactorsThrough φ φ') (u : H → R) {x y : H} :
    valConeLe (fiberBox φ u) x y → valConeLe (fiberBox φ' u) x y :=
  fun h w hw => h w (fiberBox_anti_of_refines href u hw)

theorem valConeUniformStrict_fiberBox_mono_of_refines {φ : H → C} {φ' : H → C'}
    (href : Function.FactorsThrough φ φ') (u : H → R) {x y : H} :
    valConeUniformStrict (fiberBox φ u) x y → valConeUniformStrict (fiberBox φ' u) x y :=
  fun h w hw => h w (fiberBox_anti_of_refines href u hw)

/-- **Exact Collapse iff Value-Faithful:**
`fiberBox φ u` collapses to the exact singleton `{u}` iff `u` factors through `φ`
(zero ontology cracks). -/
theorem fiberBox_eq_singleton_iff_faithful (φ : H → C) (u : H → R) :
    fiberBox φ u = {u} ↔ Function.FactorsThrough u φ := by
  classical
  constructor
  · intro hsing h₁ h₂ hφ
    have hmem : ∀ a b : H, φ a = φ b → u a ≤ u b := by
      intro a b hab
      let w : H → R := fun h => if h = a then u b else u h
      have hw : w ∈ fiberBox φ u := by
        intro h
        by_cases ha : h = a
        · subst ha
          exact ⟨b, b, hab.symm, hab.symm, by simp [w], by simp [w]⟩
        · exact ⟨h, h, rfl, rfl, by simp [w, ha], by simp [w, ha]⟩
      have hwu : w = u := by
        rw [hsing] at hw
        exact Set.mem_singleton_iff.mp hw
      have hval := congrFun hwu a
      simp only [w, ↓reduceIte] at hval
      exact hval.ge
    exact le_antisymm (hmem h₁ h₂ hφ) (hmem h₂ h₁ hφ.symm)
  · intro hfac
    ext w
    constructor
    · intro hw
      rw [Set.mem_singleton_iff]
      funext h
      obtain ⟨h₁, h₂, h1, h2, hlo, hhi⟩ := hw h
      rw [hfac h1] at hlo
      rw [hfac h2] at hhi
      exact le_antisymm hhi hlo
    · intro hw
      rw [Set.mem_singleton_iff.mp hw]
      exact mem_fiberBox_self φ u

/-- Joint uncertainty cone merging unresolved value uncertainty `U` with ontology coarsening `φ`. -/
def fiberBoxCone (φ : H → C) (U : Set (H → R)) : Set (H → R) :=
  ⋃ u ∈ U, fiberBox φ u

/-- **Ontology Refinement and Reflective Value Narrowing Commute Inside the Cone Lattice:**
Refining `φ → φ'` and narrowing `U → U'` both monotonically shrink `fiberBoxCone`. -/
theorem fiberBoxCone_anti_of_refines {φ : H → C} {φ' : H → C'}
    (href : Function.FactorsThrough φ φ') {U U' : Set (H → R)} (hU : U' ⊆ U) :
    fiberBoxCone φ' U' ⊆ fiberBoxCone φ U := by
  intro w hw
  rcases Set.mem_iUnion₂.mp hw with ⟨u, huU', hwu⟩
  exact Set.mem_iUnion₂.mpr ⟨u, hU huU', fiberBox_anti_of_refines href u hwu⟩

theorem subset_fiberBoxCone (φ : H → C) (U : Set (H → R)) :
    U ⊆ fiberBoxCone φ U :=
  fun u hu => Set.mem_iUnion₂.mpr ⟨u, hu, mem_fiberBox_self φ u⟩

end FiberCones

section FiberBoundsAndCycles

variable {H C R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Bridge to `Irrationality.OntologyAndDrift.HasFiberBound`:**
If `u` varies by at most `Δ` within every `φ`-fiber, then every coarse proxy `r_coarse ∘ φ`
lying in `fiberBox φ u` satisfies `HasFiberBound φ u r_coarse Δ`, immediately bounding
coarse-optimal regret by `2 * Δ` via `ontology_mismatch_regret_le`. -/
theorem hasFiberBound_of_mem_fiberBox (φ : H → C) (u : H → R) (r_coarse : C → R) {Δ : R}
    (hvar : ∀ h₁ h₂, φ h₁ = φ h₂ → |u h₁ - u h₂| ≤ Δ)
    (hmem : liftReward φ r_coarse ∈ fiberBox φ u) :
    HasFiberBound φ u r_coarse Δ := by
  intro h
  obtain ⟨h₁, h₂, h1, h2, hlo, hhi⟩ := hmem h
  have hd1 := abs_le.mp (hvar h h₁ h1.symm)
  have hd2 := abs_le.mp (hvar h h₂ h2.symm)
  rw [liftReward] at hlo hhi
  rw [abs_le]
  constructor <;> linarith

omit [Field R] [IsStrictOrderedRing R] in
/-- **Why Cones Beat Premature Scalarization Before a Concept Splits:**
Suppose coarse ontology `φ : H → C` conflates `h_good` and `h_bad` inside one cracked concept
(`φ h_bad = φ h_good`), with `u h_bad < u h_safe < u h_good`.
1. **Premature scalarization** (`r_coarse (φ h_safe) < r_coarse (φ h_good)`) ranks `h_bad`
   strictly above `h_safe`, inviting crack Goodharting of size `u h_safe - u h_bad`.
2. **Keeping the unresolved cone `fiberBox φ u`** refuses to rank `h_bad` above `h_safe`
   (`Incomp (valConeLe (fiberBox φ u)) h_safe h_bad`), flagging the crack as incomparable.
3. **Splitting the concept** (`φ' : H → C'` making all three concepts value-pure) resolves
   the incomparability into exact uniform strict preferences `h_bad ≺ h_safe ≺ h_good`. -/
theorem premature_scalarization_vs_cone_split {C' : Type*}
    (φ : H → C) (φ' : H → C') (u : H → R) (r_coarse : C → R)
    {h_bad h_safe h_good : H}
    (hcrack : φ h_bad = φ h_good)
    (hord1 : u h_bad < u h_safe) (hord2 : u h_safe < u h_good)
    (hproxy : r_coarse (φ h_safe) < r_coarse (φ h_good))
    (hpure' : ∀ x, x ∈ ({h_bad, h_safe, h_good} : Set H) → ∀ h, φ' h = φ' x → u h = u x) :
    -- 1. Premature scalarization ranks the cracked `h_bad` strictly above `h_safe`.
    liftReward φ r_coarse h_safe < liftReward φ r_coarse h_bad ∧
    -- 2. The coarse cone `fiberBox φ u` refuses to endorse `h_bad` over `h_safe` (incomparable!).
    Incomp (valConeLe (fiberBox φ u)) h_safe h_bad ∧
    -- 3. After splitting into value-pure `φ'`, uniform dominance recovers
    --    `h_bad ≺ h_safe ≺ h_good`.
    valConeUniformStrict (fiberBox φ' u) h_bad h_safe ∧
    valConeUniformStrict (fiberBox φ' u) h_safe h_good := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [liftReward, hcrack] using hproxy
  · refine ⟨fun hle => ?_, fun hle => ?_⟩
    · -- `u ∈ fiberBox φ u` already shows `u h_bad < u h_safe`.
      exact hord1.not_ge (hle u (mem_fiberBox_self φ u))
    · -- Putting `h_bad` at the optimistic fiber value `u h_good` stays inside `fiberBox φ u`.
      let w : H → R := fun h => if h = h_bad then u h_good else u h
      have hw : w ∈ fiberBox φ u := by
        intro h
        by_cases hb : h = h_bad
        · subst hb
          exact ⟨h_good, h_good, hcrack.symm, hcrack.symm, by simp [w], by simp [w]⟩
        · exact ⟨h, h, rfl, rfl, by simp [w, hb], by simp [w, hb]⟩
      have hws : w h_safe = u h_safe := by
        have hne : h_safe ≠ h_bad := fun heq => hord1.ne' (congrArg u heq)
        simp [w, hne]
      have hwb : w h_bad = u h_good := by simp [w]
      have hbad_le := hle w hw
      rw [hwb, hws] at hbad_le
      exact hord2.not_ge hbad_le
  · intro w hw
    obtain ⟨a₁, a₂, ha1, ha2, _, hhi_b⟩ := hw h_bad
    obtain ⟨b₁, b₂, hb1, hb2, hlo_s, _⟩ := hw h_safe
    rw [hpure' h_bad (by simp) a₂ ha2] at hhi_b
    rw [hpure' h_safe (by simp) b₁ hb1] at hlo_s
    exact lt_of_le_of_lt hhi_b (lt_of_lt_of_le hord1 hlo_s)
  · intro w hw
    obtain ⟨a₁, a₂, ha1, ha2, _, hhi_s⟩ := hw h_safe
    obtain ⟨b₁, b₂, hb1, hb2, hlo_g, _⟩ := hw h_good
    rw [hpure' h_safe (by simp) a₂ ha2] at hhi_s
    rw [hpure' h_good (by simp) b₁ hb1] at hlo_g
    exact lt_of_le_of_lt hhi_s (lt_of_lt_of_le hord2 hlo_g)

/-- Pairwise fiber-majority strict preference on finite realizations: given a coarse ontology
`φ : H → C` on a finite space `[Fintype H]`, concept `c₂` strictly beats `c₁` by fiber
majority if strictly more pairs `(h₁, h₂) ∈ φ⁻¹(c₁) × φ⁻¹(c₂)` have `u h₁ < u h₂` than
`u h₂ < u h₁`. -/
def fiberMajorityStrict [Fintype H] [DecidableEq C] (φ : H → C) (u : H → R) (c₁ c₂ : C) : Prop :=
  (Finset.univ.filter fun p : H × H => φ p.1 = c₁ ∧ φ p.2 = c₂ ∧ u p.2 < u p.1).card <
  (Finset.univ.filter fun p : H × H => φ p.1 = c₁ ∧ φ p.2 = c₂ ∧ u p.1 < u p.2).card

/-- Weak fiber-majority relation: `c₂` weakly beats `c₁` iff `c₁` does not strictly beat `c₂`. -/
def fiberMajorityLe [Fintype H] [DecidableEq C] (φ : H → C) (u : H → R) (c₁ c₂ : C) : Prop :=
  ¬ fiberMajorityStrict φ u c₂ c₁

/-- **Coarsening Induces Apparent Cyclic Tradeoffs from a Transitive Scalar Utility:**
Over any ordered field `R`, a completely transitive scalar fine utility `u : Fin 3 × Fin 3 → R`
projected through `φ := Prod.fst : Fin 3 × Fin 3 → Fin 3` produces a strict 3-cycle
`0 ≺ 2 ≺ 1 ≺ 0` under pairwise fiber-majority comparison (Efron-style coarsening cycle). -/
theorem coarsening_induces_apparent_cycle :
    ∃ (u : Fin 3 × Fin 3 → R),
      let φ : Fin 3 × Fin 3 → Fin 3 := Prod.fst
      StrictPref (fiberMajorityLe φ u) 0 2 ∧
      StrictPref (fiberMajorityLe φ u) 2 1 ∧
      StrictPref (fiberMajorityLe φ u) 1 0 := by
  let vals : Fin 3 → Fin 3 → R :=
    ![![(2 : R), 6, 7], ![(1 : R), 5, 9], ![(3 : R), 4, 8]]
  let u : Fin 3 × Fin 3 → R := fun p => vals p.1 p.2
  let φ : Fin 3 × Fin 3 → Fin 3 := Prod.fst
  have hStrict : ∀ c₁ c₂, fiberMajorityStrict φ u c₁ c₂ →
      StrictPref (fiberMajorityLe φ u) c₁ c₂ := by
    intro c₁ c₂ h
    refine ⟨?_, fun h21 => h21 h⟩
    intro hrev
    unfold fiberMajorityStrict at h hrev
    -- Swapping `(p.1, p.2)` maps `{φ p.1 = c₂ ∧ φ p.2 = c₁ ∧ u p.1 < u p.2}` bijectively
    -- onto `{φ p.1 = c₁ ∧ φ p.2 = c₂ ∧ u p.2 < u p.1}`.
    have hswap : ∀ a b : Fin 3,
        (Finset.univ.filter fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
          φ p.1 = a ∧ φ p.2 = b ∧ u p.1 < u p.2).card =
        (Finset.univ.filter fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
          φ p.1 = b ∧ φ p.2 = a ∧ u p.2 < u p.1).card := by
      intro a b
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hp.2.1, hp.1, hp.2.2⟩
      · intro p₁ _ p₂ _ heq
        exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
      · intro q hq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
        exact ⟨(q.2, q.1), by simp [hq.1, hq.2.1, hq.2.2], rfl⟩
    rw [← hswap c₁ c₂, hswap c₂ c₁] at hrev
    exact lt_asymm h hrev
  -- Count the 3×3 pairwise wins directly via `Fin 3 × Fin 3` indexing.
  have hcount : ∀ a b : Fin 3,
      (Finset.univ.filter fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        φ p.1 = a ∧ φ p.2 = b ∧ u p.1 < u p.2).card =
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => vals a q.1 < vals b q.2).card := by
    intro a b
    refine Finset.card_bij (fun p _ => (p.1.2, p.2.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, u] at hp ⊢
      rcases p with ⟨⟨pa1, pa2⟩, ⟨pb1, pb2⟩⟩
      dsimp only at hp ⊢
      rw [hp.1, hp.2.1] at hp
      exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hp₁ hp₂
      rcases p₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      rcases p₂ with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
      dsimp only at hp₁ hp₂ heq
      have h1 : a2 = c2 := congrArg Prod.fst heq
      have h2 : b2 = d2 := congrArg Prod.snd heq
      have ha : a1 = c1 := hp₁.1.trans hp₂.1.symm
      have hb : b1 = d1 := hp₁.2.1.trans hp₂.2.1.symm
      subst h1; subst h2; subst ha; subst hb; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨((a, q.1), (b, q.2)), by simp [φ, u, hq], rfl⟩
  have hcountRev : ∀ a b : Fin 3,
      (Finset.univ.filter fun p : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) =>
        φ p.1 = a ∧ φ p.2 = b ∧ u p.2 < u p.1).card =
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => vals b q.2 < vals a q.1).card := by
    intro a b
    refine Finset.card_bij (fun p _ => (p.1.2, p.2.2)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ, u] at hp ⊢
      rcases p with ⟨⟨pa1, pa2⟩, ⟨pb1, pb2⟩⟩
      dsimp only at hp ⊢
      rw [hp.1, hp.2.1] at hp
      exact hp.2.2
    · intro p₁ hp₁ p₂ hp₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ] at hp₁ hp₂
      rcases p₁ with ⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩
      rcases p₂ with ⟨⟨c1, c2⟩, ⟨d1, d2⟩⟩
      dsimp only at hp₁ hp₂ heq
      have h1 : a2 = c2 := congrArg Prod.fst heq
      have h2 : b2 = d2 := congrArg Prod.snd heq
      have ha : a1 = c1 := hp₁.1.trans hp₂.1.symm
      have hb : b1 = d1 := hp₁.2.1.trans hp₂.2.1.symm
      subst h1; subst h2; subst ha; subst hb; rfl
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨((a, q.1), (b, q.2)), by simp [φ, u, hq], rfl⟩
  -- Use natural-number shadow of `vals` so cardinality comparisons are completely uniform over `R`.
  let nvals : Fin 3 → Fin 3 → ℕ := ![![2, 6, 7], ![1, 5, 9], ![3, 4, 8]]
  have hcast : ∀ i j : Fin 3, vals i j = (nvals i j : R) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [vals, nvals]
  have hfilt : ∀ a b : Fin 3,
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => vals a q.1 < vals b q.2) =
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => nvals a q.1 < nvals b q.2) := by
    intro a b
    ext q
    simp [hcast, Nat.cast_lt]
  have hfiltRev : ∀ a b : Fin 3,
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => vals b q.2 < vals a q.1) =
      (Finset.univ.filter fun q : Fin 3 × Fin 3 => nvals b q.2 < nvals a q.1) := by
    intro a b
    ext q
    simp [hcast, Nat.cast_lt]
  refine ⟨u, hStrict 0 2 ?_, hStrict 2 1 ?_, hStrict 1 0 ?_⟩ <;>
    · unfold fiberMajorityStrict
      rw [hcount, hcountRev, hfilt, hfiltRev]
      decide

omit [Field R] [IsStrictOrderedRing R] in
/-- **Concept Splitting Breaks Coarsening Cycles:**
Once an ontology `φ : H → C` is surjective and value-faithful for `u : H → R` (every fiber
is value-pure), pairwise fiber-majority comparison collapses back to the exact complete
transitive order induced by `u` — eliminating all coarsening cycles. -/
theorem faithful_fiberMajority_isCompletePreorder [Fintype H] [DecidableEq C]
    {φ : H → C} (hsurj : Function.Surjective φ) (u : H → R)
    (hfac : Function.FactorsThrough u φ) :
    IsCompletePreorder (fiberMajorityLe φ u) := by
  -- Extract the exact factored coarse utility `uC : C → R`.
  choose s hs using hsurj
  let uC : C → R := u ∘ s
  have huC : ∀ h, u h = uC (φ h) := fun h => hfac (hs (φ h)).symm
  have hiff : ∀ c₁ c₂, fiberMajorityLe φ u c₁ c₂ ↔ uC c₁ ≤ uC c₂ := by
    intro c₁ c₂
    unfold fiberMajorityLe fiberMajorityStrict
    have hpos : ∀ a b : C,
        0 < (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b).card := by
      intro a b
      exact Finset.card_pos.mpr ⟨(s a, s b), by simp [hs a, hs b]⟩
    have hflt_eq : ∀ a b : C, uC a < uC b →
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b ∧ u p.1 < u p.2) =
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b) := by
      intro a b hlt
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2, by rw [huC p.1, huC p.2, h1, h2]; exact hlt⟩⟩
    have hflt_empty : ∀ a b : C, ¬ uC a < uC b →
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b ∧ u p.1 < u p.2) = ∅ := by
      intro a b hnot
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, hlt⟩
      rw [huC p.1, huC p.2, h1, h2] at hlt
      exact hnot hlt
    have hrev_eq : ∀ a b : C, uC b < uC a →
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b ∧ u p.2 < u p.1) =
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b) := by
      intro a b hlt
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨h1, h2, _⟩ => ⟨h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨h1, h2, by rw [huC p.1, huC p.2, h1, h2]; exact hlt⟩⟩
    have hrev_empty : ∀ a b : C, ¬ uC b < uC a →
        (Finset.univ.filter fun p : H × H => φ p.1 = a ∧ φ p.2 = b ∧ u p.2 < u p.1) = ∅ := by
      intro a b hnot
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rintro ⟨h1, h2, hlt⟩
      rw [huC p.1, huC p.2, h1, h2] at hlt
      exact hnot hlt
    rcases lt_trichotomy (uC c₁) (uC c₂) with hlt | heq | hgt
    · rw [hrev_eq c₂ c₁ hlt, hflt_empty c₂ c₁ hlt.asymm]
      simp [hlt.le]
    · rw [hrev_empty c₂ c₁ (by simp [heq]), hflt_empty c₂ c₁ (by simp [heq])]
      simp [heq]
    · rw [hflt_eq c₂ c₁ hgt, hrev_empty c₂ c₁ hgt.asymm]
      simp [hpos c₂ c₁, hgt.not_ge]
  refine ⟨⟨fun c => (hiff c c).mpr le_rfl,
    fun a b c hab hbc => (hiff a c).mpr (le_trans ((hiff a b).mp hab) ((hiff b c).mp hbc))⟩,
    fun a b => ?_⟩
  rcases le_total (uC a) (uC b) with h | h
  · exact Or.inl ((hiff a b).mpr h)
  · exact Or.inr ((hiff b a).mpr h)

end FiberBoundsAndCycles

end CoarseningConesAndCycles

/-! ### §3. Concept Cloning vs. Splitting, Share Collapse, & Weight Conservation -/

section ConceptCloningAndWeights

variable {X R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Field R] [IsStrictOrderedRing R] in
/-- **Worst-Case / Objection Aggregation Is Automatically Clone-Proof:**
Like cone unanimity (`coneLe_reindex_surj`), taking the worst-off concern `finMin` over
a finite family of concerns `I` is completely invariant under any surjective cloning `f : J → I`. -/
theorem finMin_reindex_surj {I J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    (v : I → X → R) (f : J → I) (hf : Function.Surjective f) (x : X) :
    finMin (fun j => v (f j) x) = finMin (fun i => v i x) := by
  apply le_antisymm
  · rw [le_finMin_iff]
    intro i
    obtain ⟨j, rfl⟩ := hf i
    exact finMin_le (fun j => v (f j) x) j
  · rw [le_finMin_iff]
    intro j
    exact finMin_le (fun i => v i x) (f j)

/-- **Scalar Sum Clone Hijack:**
Suppose option `x` beats option `y` on concern `A` by `δ > 0`, while `y` beats `x` on
concern `B` by an arbitrary margin `M > 0`. Cloning concern `A` into `k` equal-weight copies
flips the additive sum in favor of `x` as soon as `k * δ > M`. -/
theorem scalar_sum_clone_hijack {δ M : R} {k : ℕ} (hk : M < (k : R) * δ)
    {vA vB : X → R} {x y : X}
    (hA : vA x - vA y = δ) (hB : vB y - vB x = M) :
    ((k : R) * vA y + vB y) < ((k : R) * vA x + vB x) := by
  have h1 : (k : R) * (vA x - vA y) = (k : R) * δ := by rw [hA]
  linarith

/-- **Budget / Geometric Share Collapse Under Concept Cloning (Archimedean):**
Even when every value has logarithmic pull `1` (where `Pull.lean` guarantees share
`w_h / (w_h + ∑ w_i)`), cloning a single foreign concept of weight `w_f > 0` into `k`
equal-weight copies drives the human share `w_h / (w_h + k * w_f)` strictly below ANY
target `ε > 0`! -/
theorem budget_share_clone_collapse [Archimedean R] {w_h w_f ε : R}
    (hh : 0 < w_h) (hf : 0 < w_f) (hε : 0 < ε) :
    ∃ k : ℕ, w_h / (w_h + (k : R) * w_f) < ε := by
  obtain ⟨k, hk⟩ := exists_nat_gt (w_h / (ε * w_f))
  refine ⟨k, ?_⟩
  have hden : 0 < w_h + (k : R) * w_f :=
    add_pos_of_pos_of_nonneg hh (mul_nonneg (Nat.cast_nonneg k) hf.le)
  rw [div_lt_iff₀ hden]
  have hεf : 0 < ε * w_f := mul_pos hε hf
  have hmul : w_h < (k : R) * (ε * w_f) := (div_lt_iff₀ hεf).mp hk
  have hεh : 0 < ε * w_h := mul_pos hε hh
  linarith

/-- **No Anonymous Positive Share Rule Is Clone-Proof:**
Value-ontology twin of `CarvingInvariance.no_anonymous_pareto_cloneProof`: any rule assigning
equal positive shares summing to `1` across `n` concepts strictly increases the combined share
of a concept whenever it clones itself into `k ≥ 2` copies (for `n ≥ 2`). -/
theorem no_anonymous_positive_share_cloneProof
    (share : ∀ n : ℕ, Fin n → R)
    (hsum : ∀ n, 0 < n → ∑ i : Fin n, share n i = 1)
    (hanon : ∀ n (i j : Fin n), share n i = share n j)
    {n k : ℕ} (hn : 2 ≤ n) (hk : 2 ≤ k) (i₀ : Fin n) :
    share n i₀ < (k : R) * share (n - 1 + k) ⟨0, by omega⟩ := by
  have hval : ∀ m (hm : 0 < m) (i : Fin m), share m i = (m : R)⁻¹ := by
    intro m hm i
    have h1 := hsum m hm
    have hconst : ∑ j : Fin m, share m j = (m : R) * share m i := by
      have : ∀ j : Fin m, share m j = share m i := fun j => hanon m j i
      simp_rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hconst] at h1
    have hm0 : (m : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    exact (eq_inv_of_mul_eq_one_right h1)
  have hm1 : 0 < n := by omega
  have hm2 : 0 < n - 1 + k := by omega
  rw [hval n hm1 i₀, hval (n - 1 + k) hm2 ⟨0, by omega⟩]
  have hn_pos : (0 : R) < (n : R) := Nat.cast_pos.mpr hm1
  have hm2_pos : (0 : R) < ((n - 1 + k : ℕ) : R) := Nat.cast_pos.mpr hm2
  have hkn : n + k ≤ k * n := by nlinarith
  have hlt_nat : n - 1 + k < k * n := by omega
  have hlt_R : ((n - 1 + k : ℕ) : R) < (k : R) * (n : R) := by
    exact_mod_cast hlt_nat
  calc
    (n : R)⁻¹ = ((n - 1 + k : ℕ) : R) / ((n : R) * ((n - 1 + k : ℕ) : R)) := by
      field_simp [hn_pos.ne', hm2_pos.ne']
    _ < ((k : R) * (n : R)) / ((n : R) * ((n - 1 + k : ℕ) : R)) :=
      div_lt_div_of_pos_right hlt_R (mul_pos hn_pos hm2_pos)
    _ = (k : R) * ((n - 1 + k : ℕ) : R)⁻¹ := by
      field_simp [hn_pos.ne', hm2_pos.ne']

/-- **Exact Provenance-Conserving Weight-Split Criterion:**
When concept `i₀` (with weight `w i₀`) splits into a finite set of sub-concepts with weights
`w' : Fin k → R`, the normalized budget share `w j / ∑ w` of every bystander `j ≠ i₀`
(with `w j > 0`) is preserved **iff** total weight is conserved: `∑ r, w' r = w i₀`. -/
theorem split_weight_conservation_iff {I : Type*} [Fintype I] [DecidableEq I]
    (w : I → R) (i₀ : I) {k : ℕ} (w' : Fin k → R)
    (hW : 0 < ∑ i : I, w i)
    (hW' : 0 < (∑ i ∈ Finset.univ.erase i₀, w i) + ∑ r : Fin k, w' r)
    {j : I} (hj : 0 < w j) :
    (w j / ((∑ i ∈ Finset.univ.erase i₀, w i) + ∑ r : Fin k, w' r) = w j / ∑ i : I, w i) ↔
      ∑ r : Fin k, w' r = w i₀ := by
  have hsplit : ∑ i : I, w i = (∑ i ∈ Finset.univ.erase i₀, w i) + w i₀ :=
    (Finset.sum_erase_add Finset.univ w (Finset.mem_univ i₀)).symm
  constructor
  · intro heq
    have hmul : w j * ∑ i : I, w i =
        w j * ((∑ i ∈ Finset.univ.erase i₀, w i) + ∑ r : Fin k, w' r) := by
      have h1 := (div_eq_div_iff hW'.ne' hW.ne').mp heq
      linarith
    have hden : ∑ i : I, w i = (∑ i ∈ Finset.univ.erase i₀, w i) + ∑ r : Fin k, w' r :=
      mul_left_cancel₀ hj.ne' hmul
    linarith
  · intro hcons
    rw [hcons, ← hsplit]

end ConceptCloningAndWeights

/-! ### §4. First Formal `human-values` ↔ `condensation` Bridge -/

section CondensationBridge

section CommonPartBridge

variable {I J E R : Type} {X : I → Type} [LinearOrder R]

/-- **Gács–Körner Common Part Value-Faithfulness Criterion:**
The shared condensed concept `Condensation.part obs A` is value-faithful for `u : E → R`
(i.e. `fiberBox (part obs A) u = {u}`, zero shared-ontology cracks) **iff** every observer
`i ∈ A` separately determines `u`. -/
theorem commonPart_valueFaithful_iff (obs : (i : I) → E → X i) (A : Finset I) (u : E → R) :
    fiberBox (part obs A) u = {u} ↔ ∀ i ∈ A, Function.FactorsThrough u (obs i) := by
  rw [fiberBox_eq_singleton_iff_faithful, universal]

/-- **Refining Individual Views Shrinks the Shared Value-Uncertainty Cone:**
If each observer `i ∈ A` refines their observation map `obs i` to `new i`, then the
shared-concept value cone `fiberBox (part new A) u` shrinks monotonically inside
`fiberBox (part obs A) u`. -/
theorem commonPart_refinement_shrinks_fiberBox {Y : I → Type}
    (obs : (i : I) → E → X i) (new : (i : I) → E → Y i) (A : Finset I)
    (href : ∀ i ∈ A, Function.FactorsThrough (obs i) (new i)) (u : E → R) :
    fiberBox (part new A) u ⊆ fiberBox (part obs A) u :=
  fiberBox_anti_of_refines (Condensation.refine obs A new href) u

/-- **Adding More Observers Can Only Widen the Shared Value-Uncertainty Cone:**
Requiring common-part agreement across a larger set of readers `A ⊆ B` coarsens the shared
concept, monotonically widening `fiberBox`. -/
theorem commonPart_more_readers_widens_fiberBox (obs : (i : I) → E → X i)
    {A B : Finset I} (hAB : A ⊆ B) (u : E → R) :
    fiberBox (part obs A) u ⊆ fiberBox (part obs B) u :=
  fiberBox_anti_of_refines (Condensation.more_readers obs A hAB) u

/-- **Deductive World-Restriction Shrinks the Shared Value-Uncertainty Cone:**
Restricting to a sub-universe `embed : D → E` breaks cross-observer Gács–Körner paths and
shrinks the shared value-uncertainty cone on `D`. -/
theorem commonPart_restrict_shrinks_fiberBox {D : Type} (obs : (i : I) → E → X i)
    (A : Finset I) (embed : D → E) (u : E → R) :
    fiberBox (part (fun i => obs i ∘ embed) A) (u ∘ embed) ⊆
      fiberBox (part obs A ∘ embed) (u ∘ embed) :=
  fiberBox_anti_of_refines (Condensation.restrict obs A embed) (u ∘ embed)

/-- **Joint Value-Cone Refinement for Multiple Observers:**
Refining individual observer views shrinks the combined value-plus-ontology cone
`fiberBoxCone` for ANY unresolved human value cone `U : Set (E → R)`. -/
theorem commonPart_refinement_shrinks_fiberBoxCone {Y : I → Type}
    (obs : (i : I) → E → X i) (new : (i : I) → E → Y i) (A : Finset I)
    (href : ∀ i ∈ A, Function.FactorsThrough (obs i) (new i)) (U : Set (E → R)) :
    fiberBoxCone (part new A) U ⊆ fiberBoxCone (part obs A) U :=
  fiberBoxCone_anti_of_refines (Condensation.refine obs A new href) (Set.Subset.refl U)

end CommonPartBridge

section CommonPartRegret

variable {I E R : Type} {X : I → Type}
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Zero Shared-Ontology Regret:**
If every observer `i ∈ A` separately determines the true value `u : E → R`, then `u`
factors cleanly through `part obs A`, and any coarse proxy optimal on `part obs A` achieves
non-positive true regret (zero regret against any true-optimal outcome). -/
theorem commonPart_zero_regret_of_all_determine (obs : (i : I) → E → X i) (A : Finset I)
    (u : E → R) (hdet : ∀ i ∈ A, Function.FactorsThrough u (obs i)) :
    ∃ r_coarse : Set E → R,
      (∀ e, u e = r_coarse (part obs A e)) ∧
      ∀ e_hat e_star, (∀ e, r_coarse (part obs A e) ≤ r_coarse (part obs A e_hat)) →
        u e_star - u e_hat ≤ 0 := by
  classical
  have hfac : Function.FactorsThrough u (part obs A) := (universal obs A u).mpr hdet
  let r_coarse : Set E → R := fun s =>
    if hs : ∃ e, part obs A e = s then u hs.choose else 0
  have hmatch : ∀ e, u e = r_coarse (part obs A e) := by
    intro e
    have hex : ∃ e', part obs A e' = part obs A e := ⟨e, rfl⟩
    simp only [r_coarse, hex, ↓reduceDIte]
    exact hfac hex.choose_spec.symm
  exact ⟨r_coarse, hmatch, fun e_hat e_star hopt =>
    ontology_exact_factor_zero_regret (part obs A) u r_coarse hmatch hopt e_star⟩

/-- **Unavoidable Shared-Ontology Crack Lower Bound:**
Whenever two worlds `x, y` are linked in the Gács–Körner common part (`Linked obs A x y`)
yet differ in value (`u x ≠ u y`), EVERY coarse proxy `r_coarse` on `part obs A` suffers
worst-case approximation error at least `|u x - u y| / 2`. -/
theorem commonPart_crack_lower_bound (obs : (i : I) → E → X i) (A : Finset I)
    (u : E → R) {x y : E} (hlink : Linked obs A x y) (r_coarse : Set E → R) :
    |u x - u y| / 2 ≤ max |u x - r_coarse (part obs A x)| |u y - r_coarse (part obs A y)| := by
  have hpart : part obs A x = part obs A y := (part_eq_iff obs A x y).mpr hlink
  set c := r_coarse (part obs A x)
  have hcy : r_coarse (part obs A y) = c := by rw [← hpart]
  rw [hcy]
  have htri : |u x - u y| ≤ |u x - c| + |u y - c| := by
    have heq : u x - u y = (u x - c) - (u y - c) := by ring
    rw [heq]
    exact abs_sub (u x - c) (u y - c)
  have h1 : |u x - c| ≤ max |u x - c| |u y - c| := le_max_left _ _
  have h2 : |u y - c| ≤ max |u x - c| |u y - c| := le_max_right _ _
  linarith

end CommonPartRegret

section LearnablePartBridge

/-- **Noisy-Channel Condensation ↔ Value-Faithfulness Bridge (`LearnablePart`):**
For finite state space `Θ`, noisy time-varying observation channels `F i n` across readers
`i ∈ S`, and any finite-valued evaluation `u : Θ → A` (`LinearOrder A`), every noisy reader
can asymptotically learn `u` with vanishing worst-state error (`CommonRecovery.Learns S F u`)
**iff** the asymptotic condensed ontology `CommonRecovery.learnablePart S F` has zero
value-cracks (`fiberBox (learnablePart S F) u = {u}`)! -/
theorem learnablePart_valueFaithful_iff {I Θ A : Type}
    [Fintype Θ] [Nonempty Θ] [Fintype A] [Nonempty A] [DecidableEq A] [LinearOrder A]
    (S : Finset I) {Y : I → ℕ → Type} [∀ i n, Fintype (Y i n)]
    (F : ∀ i n, Channel Θ (Y i n) ℝ) (u : Θ → A) :
    CommonRecovery.Learns S F u ↔
      fiberBox (CommonRecovery.learnablePart S F) u = {u} := by
  rw [fiberBox_eq_singleton_iff_faithful, CommonRecovery.learns_iff]

end LearnablePartBridge

end CondensationBridge

end Rati.Values
