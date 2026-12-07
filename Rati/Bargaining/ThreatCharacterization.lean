/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ExtensiveContact

/-!
# Pinpointing Extensive-Form Threat-Resistance: IESDS Fixed Points, Branch Invariance, & Q2

Building on `ContactTime.lean` and `ExtensiveContact.lean`, this module gives a sharp
characterization of **which added actions and subtrees leave subgame-recursive floors and
supportable bargaining outcomes invariant**, pinpointing the exact boundaries across:
1. **Leaf-level strict dominance** (full IESDS fixed point vs. 1-round `undomFloor`),
2. **Stage-level acquired subtrees** (exact `↔` non-productive + non-predatory characterization),
3. **Conditional threats & Diffractor's Q2 / $G'_\varepsilon$ duality** (costly conditional
   threats, charitable-option reverse hostage-taking, endowed exact ties, and acquired
   zero-execution-cost conditional threats).

## Main Results

1. **§1 Full IESDS Fixed-Point Floor (`iesdsFix`, `iesdsFixFloor`, `iesdsFixFamily`)**:
   * `exists_undom_dominating₁` / `exists_undom_dominating₂`: every eliminated pure action is
     strictly dominated by a *surviving* action.
   * `iesdsSets_stabilize`: simultaneous pure IESDS stabilizes within `card A + card B` rounds,
     giving an exact fixed point `iesdsFix G` (`iesdsSets_eq_iesdsFix_of_ge`).
   * `iesdsFixFloor` / `iesdsFixFamily`: universally feasible, dominates every finite round
     `iesdsFloor k` (`iesdsSec_le_iesdsFixSec`), and evaluates `null` to `(0, 0)`.
2. **§2 Leaf-Level Strict-Dominance Invariance & 1-Round vs. Fixed-Point Separation**:
   * `iesdsSets_addAction₁_sandwich`: exact inductive sandwich for adding a strictly dominated
     action `none` (even conditional on `b` with arbitrary collateral harm `p₂ b`).
   * **`iesdsFixFloor_addAction₁_strictDom`** (and `iesdsFixFloor_addAction₂_strictDom`):
     adding *any* strictly dominated action leaves **both** `iesdsFixSec₁` and `iesdsFixSec₂`
     identically unchanged.
   * **`iesdsFixFloor_addAction₁_nonSurplus_invariant`**: if the added strictly dominated action
     also creates no new surplus, `(maxSurplus, iesdsFixSec₁, iesdsFixSec₂)` and the derived
     split are all invariant.
   * **`undomFloor_oneRound_drops_actor`**: sharp separation showing 1-round `undomFloor` can
     temporarily drop the actor's own floor (`v → 0`) when a suicidal action delays the
     opponent's elimination, whereas 2-round / `iesdsFixFloor` restores `(v, v)`.
3. **§3 Exact Extensive-Form Branch-Threat Characterization (`↔`)**:
   * `OneSidedTree.addStepBranch`: adds a new stage-0 option `(c_new, H)` to a stage node.
   * **`addStepBranch_maxSurplus_eq_iff`**, **`addStepBranch_goAlone₁_eq_iff`**, and
     **`addStepBranch_invariant_iff`**: adding `(c_new, H)` leaves `(maxSurplusRec, goAlone₁ Φ,
     floor₂ Φ)` — and hence the entire supportable interval — invariant **iff** `(c_new, H)` is
     **non-productive** (`H.maxSurplusRec - c_new ≤ T.maxSurplusRec`) and **non-predatory**
     (`H.goAlone₁ Φ - c_new ≤ T.goAlone₁ Φ`), with **zero** restriction on `H`'s harm to
     Player 2 (exact extensive-form analogue of ROSE's normal-form `IsNonProductive` cone).
4. **§4 Diffractor's Q2 / $G'_\varepsilon$ Conditional-Threat Taxonomy**:
   * `q2Base_iesdsFix_split`: base game $G$ gives `(0, v)`.
   * **`q2CostlyThreat_iesdsFix_split`**: endowed costly conditional threat (`ε > 0`, arbitrary
     `d ≥ 0`) gives `(0, v)` (2-round IESDS deletes the threat, then restores Bob's dominance).
   * **`q2CharityPerturb_iesdsFix_split`**: charitable-option perturbation (`ε > 0`, arbitrary
     `d > 0`) gives `(v, 0)` (immune to PDAI + Continuity's reverse hostage-taking).
   * **`q2CondThreat_endowed_split`**: endowed exact-tie conditional threat $G'$ (`ε = 0`) splits
     the difference at `(v / 2, v / 2)` (exact History-1 / History-2 ambiguity point).
   * **`q2CondThreat_acquired_earns_nothing`**: acquiring even the *zero-execution-cost*
     conditional threat $G'$ at *any* positive cost `c > 0` forces every feasible,
     `iesdsFixFloor`-secure, surplus-exhausting outcome to remain **`(0, v)`**.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Full IESDS Fixed-Point Floor (`iesdsFix`, `iesdsFixFloor`, `iesdsFixFamily`) -/

section IESDSFix

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

omit [Fintype A] [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem mem_undomStep₁_iff (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (a : A) :
    a ∈ undomStep₁ G S₁ S₂ ↔ a ∈ S₁ ∧ ¬ ∃ a' ∈ S₁, ∀ b ∈ S₂, G.u₁ a b < G.u₁ a' b := by
  classical
  simp [undomStep₁]

omit [Nonempty A] [Fintype B] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem mem_undomStep₂_iff (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (b : B) :
    b ∈ undomStep₂ G S₁ S₂ ↔ b ∈ S₂ ∧ ¬ ∃ b' ∈ S₂, ∀ a ∈ S₁, G.u₂ a b < G.u₂ a b' := by
  classical
  simp [undomStep₂]

omit [Fintype A] [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- **Maximal-dominator lemma (Player 1)**: every action eliminated by `undomStep₁` is strictly
dominated by some *surviving* action in `undomStep₁`. -/
theorem exists_undom_dominating₁ (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₂ : S₂.Nonempty) {a : A} (ha : a ∈ S₁) (hnot : a ∉ undomStep₁ G S₁ S₂) :
    ∃ aStar ∈ undomStep₁ G S₁ S₂, ∀ b ∈ S₂, G.u₁ a b < G.u₁ aStar b := by
  classical
  have hdom : ∃ a' ∈ S₁, ∀ b ∈ S₂, G.u₁ a b < G.u₁ a' b := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨ha, h⟩)
  let cone := S₁.filter fun y => ∀ b ∈ S₂, G.u₁ a b < G.u₁ y b
  have hcone : cone.Nonempty := by
    obtain ⟨a', ha', hlt⟩ := hdom
    exact ⟨a', Finset.mem_filter.mpr ⟨ha', hlt⟩⟩
  obtain ⟨b₀, hb₀⟩ := h₂
  obtain ⟨aStar, haStar, hmax⟩ := Finset.exists_mem_eq_sup' hcone (fun y => G.u₁ y b₀)
  have haStar_mem : aStar ∈ S₁ := (Finset.mem_filter.mp haStar).1
  have haStar_gt : ∀ b ∈ S₂, G.u₁ a b < G.u₁ aStar b := (Finset.mem_filter.mp haStar).2
  refine ⟨aStar, Finset.mem_filter.mpr ⟨haStar_mem, ?_⟩, haStar_gt⟩
  rintro ⟨a', ha', hlt⟩
  have ha'_cone : a' ∈ cone :=
    Finset.mem_filter.mpr ⟨ha', fun b hb => lt_trans (haStar_gt b hb) (hlt b hb)⟩
  have hle : G.u₁ a' b₀ ≤ G.u₁ aStar b₀ := by
    rw [← hmax]
    exact Finset.le_sup' (fun y => G.u₁ y b₀) ha'_cone
  exact not_lt.mpr hle (hlt b₀ hb₀)

omit [Nonempty A] [Fintype B] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- **Maximal-dominator lemma (Player 2)**: every action eliminated by `undomStep₂` is strictly
dominated by some *surviving* action in `undomStep₂`. -/
theorem exists_undom_dominating₂ (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) {b : B} (hb : b ∈ S₂) (hnot : b ∉ undomStep₂ G S₁ S₂) :
    ∃ bStar ∈ undomStep₂ G S₁ S₂, ∀ a ∈ S₁, G.u₂ a b < G.u₂ a bStar := by
  classical
  have hdom : ∃ b' ∈ S₂, ∀ a ∈ S₁, G.u₂ a b < G.u₂ a b' := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨hb, h⟩)
  let cone := S₂.filter fun y => ∀ a ∈ S₁, G.u₂ a b < G.u₂ a y
  have hcone : cone.Nonempty := by
    obtain ⟨b', hb', hlt⟩ := hdom
    exact ⟨b', Finset.mem_filter.mpr ⟨hb', hlt⟩⟩
  obtain ⟨a₀, ha₀⟩ := h₁
  obtain ⟨bStar, hbStar, hmax⟩ := Finset.exists_mem_eq_sup' hcone (fun y => G.u₂ a₀ y)
  have hbStar_mem : bStar ∈ S₂ := (Finset.mem_filter.mp hbStar).1
  have hbStar_gt : ∀ a ∈ S₁, G.u₂ a b < G.u₂ a bStar := (Finset.mem_filter.mp hbStar).2
  refine ⟨bStar, Finset.mem_filter.mpr ⟨hbStar_mem, ?_⟩, hbStar_gt⟩
  rintro ⟨b', hb', hlt⟩
  have hb'_cone : b' ∈ cone :=
    Finset.mem_filter.mpr ⟨hb', fun a ha => lt_trans (hbStar_gt a ha) (hlt a ha)⟩
  have hle : G.u₂ a₀ b' ≤ G.u₂ a₀ bStar := by
    rw [← hmax]
    exact Finset.le_sup' (fun y => G.u₂ a₀ y) hb'_cone
  exact not_lt.mpr hle (hlt a₀ ha₀)

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem iesdsSets_step_subset (G : TwoPlayerGame A B R) (k : ℕ) :
    (iesdsSets G (k + 1)).1 ⊆ (iesdsSets G k).1 ∧
    (iesdsSets G (k + 1)).2 ⊆ (iesdsSets G k).2 :=
  ⟨undomStep₁_subset G _ _, undomStep₂_subset G _ _⟩

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- Once `iesdsSets` stops shrinking at round `k`, it remains constant for all later rounds. -/
theorem iesdsSets_eq_of_eq_succ (G : TwoPlayerGame A B R) {k : ℕ}
    (h : iesdsSets G (k + 1) = iesdsSets G k) :
    ∀ m, k ≤ m → iesdsSets G m = iesdsSets G k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hm
    subst hk; rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hn := ih hkn
      change (undomStep₁ G (iesdsSets G n).1 (iesdsSets G n).2,
              undomStep₂ G (iesdsSets G n).1 (iesdsSets G n).2) = iesdsSets G k
      rw [hn]
      exact h
    · have hkeq : k = n + 1 := by omega
      rw [hkeq]

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- Total surviving cardinality strictly decreases whenever `iesdsSets` changes at round `k`. -/
private theorem iesdsSets_card_lt_of_ne (G : TwoPlayerGame A B R) {k : ℕ}
    (hne : iesdsSets G (k + 1) ≠ iesdsSets G k) :
    (iesdsSets G (k + 1)).1.card + (iesdsSets G (k + 1)).2.card <
      (iesdsSets G k).1.card + (iesdsSets G k).2.card := by
  have ⟨hsub₁, hsub₂⟩ := iesdsSets_step_subset G k
  have hle₁ := Finset.card_le_card hsub₁
  have hle₂ := Finset.card_le_card hsub₂
  by_contra hnot
  have heq₁ : (iesdsSets G (k + 1)).1.card = (iesdsSets G k).1.card := by omega
  have heq₂ : (iesdsSets G (k + 1)).2.card = (iesdsSets G k).2.card := by omega
  have hs₁ : (iesdsSets G (k + 1)).1 = (iesdsSets G k).1 :=
    Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have hs₂ : (iesdsSets G (k + 1)).2 = (iesdsSets G k).2 :=
    Finset.eq_of_subset_of_card_le hsub₂ (by omega)
  exact hne (Prod.ext hs₁ hs₂)

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
/-- Simultaneous pure IESDS stabilizes by round `Fintype.card A + Fintype.card B`. -/
theorem iesdsSets_stabilize (G : TwoPlayerGame A B R) :
    iesdsSets G (Fintype.card A + Fintype.card B + 1) =
      iesdsSets G (Fintype.card A + Fintype.card B) := by
  by_contra hne
  have hstrict : ∀ j ≤ Fintype.card A + Fintype.card B,
      iesdsSets G (j + 1) ≠ iesdsSets G j := by
    intro j hj heq
    have h1 := iesdsSets_eq_of_eq_succ G heq (Fintype.card A + Fintype.card B + 1) (by omega)
    have h2 := iesdsSets_eq_of_eq_succ G heq (Fintype.card A + Fintype.card B) hj
    exact hne (by rw [h1, h2])
  have hdrop : ∀ n ≤ Fintype.card A + Fintype.card B + 1,
      (iesdsSets G n).1.card + (iesdsSets G n).2.card + n ≤ Fintype.card A + Fintype.card B := by
    intro n hn
    induction n with
    | zero =>
      simp [iesdsSets]
    | succ m ih =>
      have hm := ih (by omega)
      have hlt := iesdsSets_card_lt_of_ne G (hstrict m (by omega))
      omega
  have hbad := hdrop (Fintype.card A + Fintype.card B + 1) le_rfl
  omega

/-- The **IESDS fixed point** of `G` (attained at round `Fintype.card A + Fintype.card B`). -/
noncomputable def iesdsFix (G : TwoPlayerGame A B R) : Finset A × Finset B :=
  iesdsSets G (Fintype.card A + Fintype.card B)

omit [Nonempty A] [Nonempty B] [Field R] [IsStrictOrderedRing R] in
theorem iesdsSets_eq_iesdsFix_of_ge (G : TwoPlayerGame A B R) {m : ℕ}
    (hm : Fintype.card A + Fintype.card B ≤ m) :
    iesdsSets G m = iesdsFix G :=
  iesdsSets_eq_of_eq_succ G (iesdsSets_stabilize G) m hm

/-- Player 1's full IESDS fixed-point security level. -/
noncomputable def iesdsFixSec₁ (G : TwoPlayerGame A B R) : R :=
  iesdsSec₁ G (Fintype.card A + Fintype.card B)

/-- Player 2's full IESDS fixed-point security level. -/
noncomputable def iesdsFixSec₂ (G : TwoPlayerGame A B R) : R :=
  iesdsSec₂ G (Fintype.card A + Fintype.card B)

/-- Full IESDS fixed-point security as a `ContinuationFloor`. -/
noncomputable def iesdsFixFloor : ContinuationFloor A B R where
  val₁ := iesdsFixSec₁
  val₂ := iesdsFixSec₂
  add_le_maxSurplus G := iesdsSec_add_le_maxSurplus G (Fintype.card A + Fintype.card B)

/-- Full IESDS fixed-point security as a `FloorFamily`. -/
noncomputable def iesdsFixFamily : FloorFamily R where
  floor _ _ := iesdsFixFloor

theorem iesdsSec₁_mono_le (G : TwoPlayerGame A B R) {j k : ℕ} (hjk : j ≤ k) :
    iesdsSec₁ G j ≤ iesdsSec₁ G k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (iesdsSec₁_mono G _)

theorem iesdsSec₂_mono_le (G : TwoPlayerGame A B R) {j k : ℕ} (hjk : j ≤ k) :
    iesdsSec₂ G j ≤ iesdsSec₂ G k := by
  induction hjk with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (iesdsSec₂_mono G _)

omit [Field R] [IsStrictOrderedRing R] in
theorem iesdsSec₁_eq_of_sets_eq (G : TwoPlayerGame A B R) {j k : ℕ}
    (h : iesdsSets G j = iesdsSets G k) : iesdsSec₁ G j = iesdsSec₁ G k := by
  unfold iesdsSec₁
  congr 1 <;> simp [h]

omit [Field R] [IsStrictOrderedRing R] in
theorem iesdsSec₂_eq_of_sets_eq (G : TwoPlayerGame A B R) {j k : ℕ}
    (h : iesdsSets G j = iesdsSets G k) : iesdsSec₂ G j = iesdsSec₂ G k := by
  unfold iesdsSec₂
  congr 1 <;> simp [h]

/-- `iesdsFixSec₁` dominates every finite round `iesdsSec₁ G k` (including `security₁` and
`undomFloor`). -/
theorem iesdsSec₁_le_iesdsFixSec₁ (G : TwoPlayerGame A B R) (k : ℕ) :
    iesdsSec₁ G k ≤ iesdsFixSec₁ G := by
  by_cases h : k ≤ Fintype.card A + Fintype.card B
  · exact iesdsSec₁_mono_le G h
  · unfold iesdsFixSec₁
    exact le_of_eq (iesdsSec₁_eq_of_sets_eq G (iesdsSets_eq_iesdsFix_of_ge G (by omega)))

/-- `iesdsFixSec₂` dominates every finite round `iesdsSec₂ G k`. -/
theorem iesdsSec₂_le_iesdsFixSec₂ (G : TwoPlayerGame A B R) (k : ℕ) :
    iesdsSec₂ G k ≤ iesdsFixSec₂ G := by
  by_cases h : k ≤ Fintype.card A + Fintype.card B
  · exact iesdsSec₂_mono_le G h
  · unfold iesdsFixSec₂
    exact le_of_eq (iesdsSec₂_eq_of_sets_eq G (iesdsSets_eq_iesdsFix_of_ge G (by omega)))

omit [IsStrictOrderedRing R] in
theorem iesdsFixSec₁_null : iesdsFixSec₁ (TwoPlayerGame.null : TwoPlayerGame A B R) = 0 :=
  iesdsSec₁_null (Fintype.card A + Fintype.card B)

omit [IsStrictOrderedRing R] in
theorem iesdsFixSec₂_null : iesdsFixSec₂ (TwoPlayerGame.null : TwoPlayerGame A B R) = 0 :=
  iesdsSec₂_null (Fintype.card A + Fintype.card B)

end IESDSFix

/-! ### §2 Leaf-Level Strict-Dominance Invariance & 1-Round vs. Fixed-Point Separation -/

section LeafThreatInvariance

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Augment a 2-player leaf game `G` with an extra pure action `none` for Player 1 having
payoffs `(p₁ b, p₂ b)` (which may depend conditionally on Player 2's action `b`). -/
def addAction₁ (G : TwoPlayerGame A B R) (p₁ p₂ : B → R) : TwoPlayerGame (Option A) B R where
  u₁
    | some a, b => G.u₁ a b
    | none, b => p₁ b
  u₂
    | some a, b => G.u₂ a b
    | none, b => p₂ b

/-- Augment a 2-player leaf game `G` with an extra pure action `none` for Player 2. -/
def addAction₂ (G : TwoPlayerGame A B R) (p₁ p₂ : A → R) : TwoPlayerGame A (Option B) R where
  u₁
    | a, some b => G.u₁ a b
    | a, none => p₁ a
  u₂
    | a, some b => G.u₂ a b
    | a, none => p₂ a

omit [Field R] [IsStrictOrderedRing R] in
/-- **Inductive sandwich for adding a strictly dominated action (Player 1)**:
When `none` is strictly dominated by some `a₀ : A` across all `b : B`, for every round `k ≥ 1`
the surviving sets of `addAction₁ G p₁ p₂` are sandwiched between rounds `k` and `k - 1` of `G`. -/
theorem iesdsSets_addAction₁_sandwich [DecidableEq A] (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    (hdom : ∃ a₀ : A, ∀ b : B, p₁ b < G.u₁ a₀ b) :
    ∀ k : ℕ,
      (iesdsSets G (k + 1)).1.image some ⊆ (iesdsSets (addAction₁ G p₁ p₂) (k + 1)).1 ∧
      (iesdsSets (addAction₁ G p₁ p₂) (k + 1)).1 ⊆ (iesdsSets G k).1.image some ∧
      (iesdsSets G (k + 1)).2 ⊆ (iesdsSets (addAction₁ G p₁ p₂) (k + 1)).2 ∧
      (iesdsSets (addAction₁ G p₁ p₂) (k + 1)).2 ⊆ (iesdsSets G k).2 := by
  let G' := addAction₁ G p₁ p₂
  intro k
  induction k with
  | zero =>
    obtain ⟨a₀, ha₀⟩ := hdom
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [iesdsSets, mem_undomStep₁_iff] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨x', _, hlt⟩
      cases x' with
      | some a' => exact ha.2 ⟨a', Finset.mem_univ a', fun b hb => hlt b hb⟩
      | none => exact ha.2 ⟨a₀, Finset.mem_univ a₀, fun b hb => lt_trans (hlt b hb) (ha₀ b)⟩
    · intro x hx
      rw [iesdsSets, mem_undomStep₁_iff] at hx
      cases x with
      | some a => exact Finset.mem_image_of_mem some (Finset.mem_univ a)
      | none => exact absurd ⟨some a₀, Finset.mem_univ _, fun b _ => ha₀ b⟩ hx.2
    · intro b hb
      rw [iesdsSets, mem_undomStep₂_iff] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨b', _, hlt⟩
      exact hb.2 ⟨b', Finset.mem_univ b', fun a _ => hlt (some a) (Finset.mem_univ _)⟩
    · intro b _
      exact Finset.mem_univ b
  | succ k ih =>
    rcases ih with ⟨hA_lo, hA_hi, hB_lo, hB_hi⟩
    set A_prev := (iesdsSets G k).1
    set B_prev := (iesdsSets G k).2
    set A_cur := (iesdsSets G (k + 1)).1
    set B_cur := (iesdsSets G (k + 1)).2
    set A'_cur := (iesdsSets G' (k + 1)).1
    set B'_cur := (iesdsSets G' (k + 1)).2
    have hneA_prev : A_prev.Nonempty := (iesdsSets_nonempty G k).1
    have hneB_prev : B_prev.Nonempty := (iesdsSets_nonempty G k).2
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `A_{k+2}.image some ⊆ A'_{k+2}`
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [iesdsSets, mem_undomStep₁_iff] at ha ⊢
      refine ⟨hA_lo (Finset.mem_image_of_mem some ha.1), ?_⟩
      rintro ⟨x', hx', hlt⟩
      rcases Finset.mem_image.mp (hA_hi hx') with ⟨a', ha'_prev, rfl⟩
      by_cases ha'_cur : a' ∈ A_cur
      · exact ha.2 ⟨a', ha'_cur, fun b hb => hlt b (hB_lo hb)⟩
      · obtain ⟨aStar, haStar, hgt⟩ :=
          exists_undom_dominating₁ G hneB_prev ha'_prev ha'_cur
        exact ha.2 ⟨aStar, haStar, fun b hb =>
          lt_trans (hlt b (hB_lo hb)) (hgt b (hB_hi (hB_lo hb)))⟩
    · -- `A'_{k+2} ⊆ A_{k+1}.image some`
      intro x hx
      rw [iesdsSets, mem_undomStep₁_iff] at hx
      rcases Finset.mem_image.mp (hA_hi hx.1) with ⟨a, ha_prev, rfl⟩
      by_contra hnot
      have ha_not : a ∉ A_cur := fun ha => hnot (Finset.mem_image_of_mem some ha)
      obtain ⟨aStar, haStar, hgt⟩ :=
        exists_undom_dominating₁ G hneB_prev ha_prev ha_not
      exact hx.2 ⟨some aStar, hA_lo (Finset.mem_image_of_mem some haStar),
        fun b hb => hgt b (hB_hi hb)⟩
    · -- `B_{k+2} ⊆ B'_{k+2}`
      intro b hb
      rw [iesdsSets, mem_undomStep₂_iff] at hb ⊢
      refine ⟨hB_lo hb.1, ?_⟩
      rintro ⟨b', hb', hlt⟩
      have hb'_prev : b' ∈ B_prev := hB_hi hb'
      by_cases hb'_cur : b' ∈ B_cur
      · exact hb.2 ⟨b', hb'_cur, fun a ha =>
          hlt (some a) (hA_lo (Finset.mem_image_of_mem some ha))⟩
      · obtain ⟨bStar, hbStar, hgt⟩ :=
          exists_undom_dominating₂ G hneA_prev hb'_prev hb'_cur
        exact hb.2 ⟨bStar, hbStar, fun a ha =>
          lt_trans (hlt (some a) (hA_lo (Finset.mem_image_of_mem some ha)))
            (hgt a (by
              have := hA_hi (hA_lo (Finset.mem_image_of_mem some ha))
              rcases Finset.mem_image.mp this with ⟨a', ha', heq⟩
              cases heq; exact ha'))⟩
    · -- `B'_{k+2} ⊆ B_{k+1}`
      intro b hb
      rw [iesdsSets, mem_undomStep₂_iff] at hb
      by_contra hb_not
      obtain ⟨bStar, hbStar, hgt⟩ :=
        exists_undom_dominating₂ G hneA_prev (hB_hi hb.1) hb_not
      refine hb.2 ⟨bStar, hB_lo hbStar, fun x hx => ?_⟩
      rcases Finset.mem_image.mp (hA_hi hx) with ⟨a, ha_prev, rfl⟩
      exact hgt a ha_prev

omit [Field R] [IsStrictOrderedRing R] in
/-- **Exact fixed-point set invariance under adding a strictly dominated action (Player 1)**. -/
theorem iesdsFix_addAction₁_strictDom [DecidableEq A] (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    (hdom : ∃ a₀ : A, ∀ b : B, p₁ b < G.u₁ a₀ b) :
    (iesdsFix (addAction₁ G p₁ p₂)).1 = (iesdsFix G).1.image some ∧
    (iesdsFix (addAction₁ G p₁ p₂)).2 = (iesdsFix G).2 := by
  let k := Fintype.card A + Fintype.card B
  have hsand := iesdsSets_addAction₁_sandwich G p₁ p₂ hdom k
  have hcard : Fintype.card (Option A) + Fintype.card B = k + 1 := by
    simp [k]; omega
  have hG_eq : iesdsSets G (k + 1) = iesdsFix G :=
    iesdsSets_eq_iesdsFix_of_ge G (by omega)
  have hG'_eq : iesdsSets (addAction₁ G p₁ p₂) (k + 1) = iesdsFix (addAction₁ G p₁ p₂) := by
    unfold iesdsFix
    rw [hcard]
  rcases hsand with ⟨hA_lo, hA_hi, hB_lo, hB_hi⟩
  rw [hG_eq, hG'_eq] at hA_lo hB_lo
  rw [hG'_eq] at hA_hi hB_hi
  exact ⟨Finset.Subset.antisymm hA_hi hA_lo, Finset.Subset.antisymm hB_hi hB_lo⟩

omit [Field R] [IsStrictOrderedRing R] in
/-- **Exact leaf-level strict-dominance invariance (`iesdsFixFloor`, Player 1)**:
Adding *any* strictly dominated pure action for Player 1 — even a conditional threat with
arbitrary collateral harm `p₂ b` — leaves **both** `iesdsFixSec₁` and `iesdsFixSec₂`
identically unchanged! -/
theorem iesdsFixFloor_addAction₁_strictDom (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    (hdom : ∃ a₀ : A, ∀ b : B, p₁ b < G.u₁ a₀ b) :
    iesdsFixSec₁ (addAction₁ G p₁ p₂) = iesdsFixSec₁ G ∧
    iesdsFixSec₂ (addAction₁ G p₁ p₂) = iesdsFixSec₂ G := by
  classical
  obtain ⟨hA, hB⟩ := iesdsFix_addAction₁_strictDom G p₁ p₂ hdom
  let G' := addAction₁ G p₁ p₂
  have hneA : (iesdsFix G).1.Nonempty := (iesdsSets_nonempty G _).1
  have hneB : (iesdsFix G).2.Nonempty := (iesdsSets_nonempty G _).2
  have hneA' : (iesdsFix G').1.Nonempty := (iesdsSets_nonempty G' _).1
  have hneB' : (iesdsFix G').2.Nonempty := (iesdsSets_nonempty G' _).2
  constructor
  · unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      have hx' : x ∈ (iesdsFix G).1.image some := hA ▸ hx
      rcases Finset.mem_image.mp hx' with ⟨a, ha, rfl⟩
      have hinf : (iesdsFix G').2.inf' hneB' (fun b => G'.u₁ (some a) b) ≤
          (iesdsFix G).2.inf' hneB (fun b => G.u₁ a b) :=
        Finset.le_inf' hneB _ fun b hb => Finset.inf'_le (fun b => G'.u₁ (some a) b) (hB.symm ▸ hb)
      exact le_trans hinf (Finset.le_sup'
        (fun a => (iesdsFix G).2.inf' hneB fun b => G.u₁ a b) ha)
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have ha' : some a ∈ (iesdsFix G').1 := hA.symm ▸ Finset.mem_image_of_mem some ha
      have hinf : (iesdsFix G).2.inf' hneB (fun b => G.u₁ a b) ≤
          (iesdsFix G').2.inf' hneB' (fun b => G'.u₁ (some a) b) :=
        Finset.le_inf' hneB' _ fun b hb => Finset.inf'_le (fun b => G.u₁ a b) (hB ▸ hb)
      exact le_trans hinf (Finset.le_sup'
        (fun x => (iesdsFix G').2.inf' hneB' fun b => G'.u₁ x b) ha')
  · unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b hb => ?_
      have hbG : b ∈ (iesdsFix G).2 := hB ▸ hb
      have hinf : (iesdsFix G').1.inf' hneA' (fun x => G'.u₂ x b) ≤
          (iesdsFix G).1.inf' hneA (fun a => G.u₂ a b) :=
        Finset.le_inf' hneA _ fun a ha =>
          Finset.inf'_le (fun x => G'.u₂ x b) (hA.symm ▸ Finset.mem_image_of_mem some ha)
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsFix G).1.inf' hneA fun a => G.u₂ a b) hbG)
    · refine Finset.sup'_le _ _ fun b hb => ?_
      have hb' : b ∈ (iesdsFix G').2 := hB.symm ▸ hb
      have hinf : (iesdsFix G).1.inf' hneA (fun a => G.u₂ a b) ≤
          (iesdsFix G').1.inf' hneA' (fun x => G'.u₂ x b) :=
        Finset.le_inf' hneA' _ fun x hx => by
          rcases Finset.mem_image.mp (hA ▸ hx) with ⟨a, ha, rfl⟩
          exact Finset.inf'_le (fun a => G.u₂ a b) ha
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsFix G').1.inf' hneA' fun x => G'.u₂ x b) hb')

/-- If the added strictly dominated action also creates no new surplus, then `maxSurplus`,
`iesdsFixSec₁`, `iesdsFixSec₂`, and `splitOutcomeF iesdsFixFloor` are all invariant. -/
theorem iesdsFixFloor_addAction₁_nonSurplus_invariant (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    (hdom : ∃ a₀ : A, ∀ b : B, p₁ b < G.u₁ a₀ b)
    (hsurp : ∀ b : B, p₁ b + p₂ b ≤ maxSurplus G) :
    maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G ∧
    (PreContact.trivial (addAction₁ G p₁ p₂)).splitOutcomeF iesdsFixFloor () () =
      (PreContact.trivial G).splitOutcomeF iesdsFixFloor () () := by
  have hM : maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨x, b⟩ => ?_
      cases x with
      | some a => exact le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)
      | none => exact hsurp b
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      exact le_finMax
        (fun p : Option A × B => (addAction₁ G p₁ p₂).u₁ p.1 p.2 + (addAction₁ G p₁ p₂).u₂ p.1 p.2)
        (some a, b)
  obtain ⟨h1, h2⟩ := iesdsFixFloor_addAction₁_strictDom G p₁ p₂ hdom
  refine ⟨hM, ?_⟩
  rw [splitOutcomeF_trivial, splitOutcomeF_trivial]
  change (iesdsFixSec₁ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2,
          iesdsFixSec₂ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2) =
         (iesdsFixSec₁ G + (maxSurplus G - iesdsFixSec₁ G - iesdsFixSec₂ G) / 2,
          iesdsFixSec₂ G + (maxSurplus G - iesdsFixSec₁ G - iesdsFixSec₂ G) / 2)
  rw [hM, h1, h2]

/-! #### 2.1 Sharp Separation: 1-Round `undomFloor` vs. Full `iesdsFixFloor` -/

/-- Base `Unit × Bool` game: `((), true) ↦ (v, v)`, `((), false) ↦ (0, 0)`. -/
def delayBaseGame (v : R) : TwoPlayerGame Unit Bool R where
  u₁ _ b := if b then v else 0
  u₂ _ b := if b then v else 0

/-- **Sharp 1-round vs. fixed-point separation**: adding a strictly dominated suicidal action
`(-ε, -d)` on `true` and `(-ε, 0)` on `false` to `delayBaseGame v` temporarily delays Player 2's
elimination, dropping Player 1's **1-round** `undomFloor` security from `v` to `0`, while
full **`iesdsFixFloor`** restores `(v, v)` identically! -/
theorem undomFloor_oneRound_drops_actor (v ε d : R) (hv : 0 < v) (hε : 0 < ε) (hd : 0 < d) :
    let G := delayBaseGame v
    let G' := addAction₁ G (fun _ => -ε) (fun b => if b then -d else 0)
    iesdsSec₁ G 1 = v ∧
    iesdsSec₁ G' 1 = 0 ∧
    iesdsFixSec₁ G' = v ∧
    iesdsFixSec₂ G' = v := by
  let G := delayBaseGame v
  let G' := addAction₁ G (fun _ => -ε) (fun b => if b then -d else 0)
  have hG1 : iesdsSec₁ G 1 = v := by
    have hB : ∀ b ∈ (iesdsSets G 1).2, b = true := by
      classical
      intro b hb
      simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb
      cases b with
      | true => rfl
      | false =>
        exfalso; apply hb; refine ⟨true, fun _ _ => ?_⟩; simp [G, delayBaseGame, hv]
    obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G 1).1
    obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty G 1).2
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ =>
        le_trans (Finset.inf'_le _ hb₀) (by rw [hB b₀ hb₀]; simp [G, delayBaseGame])
    · have hinf : v ≤ (iesdsSets G 1).2.inf' (iesdsSets_nonempty G 1).2 (fun b => G.u₁ a₀ b) :=
        Finset.le_inf' _ _ fun b hb => by rw [hB b hb]; simp [G, delayBaseGame]
      exact le_trans hinf (Finset.le_sup'
        (fun a => (iesdsSets G 1).2.inf' (iesdsSets_nonempty G 1).2 fun b => G.u₁ a b) ha₀)
  have hG2 : iesdsSec₂ G 1 = v := by
    have htrue : true ∈ (iesdsSets G 1).2 := by
      classical
      simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and]
      rintro ⟨b', hlt⟩
      have h := hlt () trivial
      cases b' with
      | true => simp [G, delayBaseGame] at h
      | false => simp [G, delayBaseGame] at h; linarith
    obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G 1).1
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b _ =>
        le_trans (Finset.inf'_le _ ha₀) (by cases b <;> simp [G, delayBaseGame, hv.le])
    · have hinf : v ≤ (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 (fun a => G.u₂ a true) :=
        Finset.le_inf' _ _ fun _ _ => by simp [G, delayBaseGame]
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsSets G 1).1.inf' (iesdsSets_nonempty G 1).1 fun a => G.u₂ a b) htrue)
  have hG'_false_surv : false ∈ (iesdsSets G' 1).2 := by
    classical
    simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro ⟨b', hlt⟩
    have h := hlt none trivial
    cases b' with
    | false => simp [G', addAction₁] at h
    | true => simp [G', addAction₁] at h; linarith
  have hG'_1 : iesdsSec₁ G' 1 = 0 := by
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ => ?_
      have hle := Finset.inf'_le (fun b => G'.u₁ x b) hG'_false_surv
      cases x with
      | some _ => simpa [G', addAction₁, G, delayBaseGame] using hle
      | none =>
        have h0 : G'.u₁ none false = -ε := rfl
        linarith
    · have hsec : (0 : R) ≤ G'.security₁ := by
        have hmin : (0 : R) ≤ finMin (fun b => G'.u₁ (some ()) b) :=
          le_finMin_iff.mpr fun b => by cases b <;> simp [G', addAction₁, G, delayBaseGame, hv.le]
        exact le_trans hmin (le_finMax (fun x => finMin fun b => G'.u₁ x b) (some ()))
      exact le_trans hsec (security₁_le_iesdsSec₁ G' 1)
  have hdom : ∃ a₀ : Unit, ∀ b : Bool, (-ε : R) < G.u₁ a₀ b :=
    ⟨(), fun b => by cases b <;> simp [G, delayBaseGame] <;> linarith⟩
  obtain ⟨hfix1, hfix2⟩ := iesdsFixFloor_addAction₁_strictDom G _ _ hdom
  have hGfix1 : iesdsFixSec₁ G = v := by
    apply le_antisymm
    · unfold iesdsFixSec₁ iesdsSec₁
      refine Finset.sup'_le _ _ fun _ _ => ?_
      obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty G (Fintype.card Unit + Fintype.card Bool)).2
      exact le_trans (Finset.inf'_le _ hb₀) (by cases b₀ <;> simp [G, delayBaseGame, hv.le])
    · rw [← hG1]; exact iesdsSec₁_le_iesdsFixSec₁ G 1
  have hGfix2 : iesdsFixSec₂ G = v := by
    apply le_antisymm
    · unfold iesdsFixSec₂ iesdsSec₂
      refine Finset.sup'_le _ _ fun b _ => ?_
      obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G (Fintype.card Unit + Fintype.card Bool)).1
      exact le_trans (Finset.inf'_le _ ha₀) (by cases b <;> simp [G, delayBaseGame, hv.le])
    · rw [← hG2]; exact iesdsSec₂_le_iesdsFixSec₂ G 1
  exact ⟨hG1, hG'_1, by rw [hfix1, hGfix1], by rw [hfix2, hGfix2]⟩

end LeafThreatInvariance

/-! ### §3 Exact Extensive-Form Stage-Branch Threat-Resistance Characterization (`↔`) -/

section BranchCharacterization

variable {R : Type u} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Add a new stage-0 option `none` (at cost `c_new`, entering subtree `H`) to a stage node
`(S₁, c₁, cont)` of a `OneSidedTree`. -/
def addStepBranch (S₁ : FinAct) (c₁ : S₁.α → R) (cont : S₁.α → OneSidedTree R)
    (c_new : R) (H : OneSidedTree R) : OneSidedTree R :=
  .step (finAct (Option S₁.α))
    (fun s => match s with | some a => c₁ a | none => c_new)
    (fun s => match s with | some a => cont a | none => H)

omit [Field R] [IsStrictOrderedRing R] in
private theorem finMax_option {α : Type*} [Fintype α] [Nonempty α] (f : Option α → R) :
    finMax f = max (f none) (finMax fun a => f (some a)) := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun x => ?_
    cases x with
    | none => exact le_max_left _ _
    | some a => exact le_max_of_le_right (le_finMax (fun a => f (some a)) a)
  · exact max_le (le_finMax f none) (finMax_le_iff.mpr fun a => le_finMax f (some a))

omit [IsStrictOrderedRing R] in
/-- **Exact non-productivity characterization (`↔`)**: adding stage branch `(c_new, H)` leaves
`maxSurplusRec` invariant iff `H.maxSurplusRec - c_new ≤ T.maxSurplusRec`. -/
theorem addStepBranch_maxSurplus_eq_iff (S₁ : FinAct) (c₁ : S₁.α → R)
    (cont : S₁.α → OneSidedTree R) (c_new : R) (H : OneSidedTree R) :
    (addStepBranch S₁ c₁ cont c_new H).maxSurplusRec =
        (OneSidedTree.step S₁ c₁ cont).maxSurplusRec ↔
      H.maxSurplusRec - c_new ≤ (OneSidedTree.step S₁ c₁ cont).maxSurplusRec := by
  have heq : (addStepBranch S₁ c₁ cont c_new H).maxSurplusRec =
      max (H.maxSurplusRec - c_new) (OneSidedTree.step S₁ c₁ cont).maxSurplusRec := by
    exact finMax_option (fun s : Option S₁.α =>
      (match s with | some a => cont a | none => H).maxSurplusRec -
        (match s with | some a => c₁ a | none => c_new))
  rw [heq]
  exact max_eq_right_iff

/-- **Exact non-predation characterization (`↔`)**: adding stage branch `(c_new, H)` leaves
`goAlone₁ Φ` invariant iff `H.goAlone₁ Φ - c_new ≤ T.goAlone₁ Φ`. -/
theorem addStepBranch_goAlone₁_eq_iff (Φ : FloorFamily R) (S₁ : FinAct) (c₁ : S₁.α → R)
    (cont : S₁.α → OneSidedTree R) (c_new : R) (H : OneSidedTree R) :
    (addStepBranch S₁ c₁ cont c_new H).goAlone₁ Φ =
        (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ ↔
      H.goAlone₁ Φ - c_new ≤ (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ := by
  have heq : (addStepBranch S₁ c₁ cont c_new H).goAlone₁ Φ =
      max (H.goAlone₁ Φ - c_new) ((OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ) := by
    exact finMax_option (fun s : Option S₁.α =>
      (match s with | some a => cont a | none => H).goAlone₁ Φ -
        (match s with | some a => c₁ a | none => c_new))
  rw [heq]
  exact max_eq_right_iff

/-- Lift a target plan `π` on `.step S₁ c₁ cont` to `addStepBranch S₁ c₁ cont c_new H` by
keeping the same efficient target `some t` and plugging in any plan `πH` for the off-path
branch `H`. -/
def liftTargetPlan {S₁ : FinAct} (c₁ : S₁.α → R) {cont : S₁.α → OneSidedTree R}
    (c_new : R) {H : OneSidedTree R}
    (t : S₁.α) (child : ∀ s₁ : S₁.α, TargetPlan (cont s₁)) (πH : TargetPlan H) :
    TargetPlan (addStepBranch S₁ c₁ cont c_new H) :=
  .step (some t) fun s => match s with
    | some a => child a
    | none => πH

/-- Player 2's on-path floor `floor₂` is **unconditionally invariant** under adding any
stage-0 threat branch `(c_new, H)` — no matter how destructive `H` is to Player 2! -/
theorem liftTargetPlan_floor₂ (Φ : FloorFamily R) {S₁ : FinAct} (c₁ : S₁.α → R)
    {cont : S₁.α → OneSidedTree R} (c_new : R) {H : OneSidedTree R}
    (t : S₁.α) (child : ∀ s₁ : S₁.α, TargetPlan (cont s₁)) (πH : TargetPlan H) :
    (liftTargetPlan c₁ c_new t child πH).floor₂ Φ =
      (TargetPlan.step (c₁ := c₁) t child).floor₂ Φ := rfl

/-- **Exact extensive-form branch-threat invariance theorem (`↔`)**:
Adding an acquired stage-0 subtree `(c_new, H)` to a `OneSidedTree` leaves the entire derived
bargaining triple `(maxSurplusRec, goAlone₁ Φ, floor₂ Φ)` invariant **if and only if**:
1. `H.maxSurplusRec - c_new ≤ T.maxSurplusRec` (**non-productive**: creates no new surplus), AND
2. `H.goAlone₁ Φ - c_new ≤ T.goAlone₁ Φ` (**non-predatory**: gives Player 1 no unilateral gain).

There is **zero** restriction on `H`'s harm to Player 2. This is the exact extensive-form
analogue of ROSE's normal-form `IsNonProductive` cone (`δ₁ + δ₂ ≤ 0 ∧ δ₁ ≤ 0`). -/
theorem addStepBranch_invariant_iff (Φ : FloorFamily R) (S₁ : FinAct) (c₁ : S₁.α → R)
    (cont : S₁.α → OneSidedTree R) (c_new : R) (H : OneSidedTree R)
    (t : S₁.α) (child : ∀ s₁ : S₁.α, TargetPlan (cont s₁)) (πH : TargetPlan H) :
    ((addStepBranch S₁ c₁ cont c_new H).maxSurplusRec =
        (OneSidedTree.step S₁ c₁ cont).maxSurplusRec ∧
      (addStepBranch S₁ c₁ cont c_new H).goAlone₁ Φ =
        (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ ∧
      (liftTargetPlan c₁ c_new t child πH).floor₂ Φ =
        (TargetPlan.step (c₁ := c₁) t child).floor₂ Φ) ↔
    (H.maxSurplusRec - c_new ≤ (OneSidedTree.step S₁ c₁ cont).maxSurplusRec ∧
      H.goAlone₁ Φ - c_new ≤ (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ) := by
  rw [addStepBranch_maxSurplus_eq_iff, addStepBranch_goAlone₁_eq_iff, liftTargetPlan_floor₂]
  simp

/-- **Corollary (Carried-target invariance)**: if `(c_new, H)` is non-productive and
non-predatory (and `πH` is efficient with strict slack inside `H`), then *every* valid root
outcome `w` supported by `carriedRule` on `T` remains supported with the **exact same**
root outcome `w` on `addStepBranch S₁ c₁ cont c_new H` — Pareto everywhere, leaf-secure
everywhere, and strictly subgame-perfect CTI everywhere! -/
theorem addStepBranch_carriedRule_invariant (Φ : FloorFamily R) (S₁ : FinAct) (c₁ : S₁.α → R)
    (cont : S₁.α → OneSidedTree R) (c_new : R) (H : OneSidedTree R)
    (t : S₁.α) (child : ∀ s₁ : S₁.α, TargetPlan (cont s₁)) (πH : TargetPlan H)
    (hnp : H.maxSurplusRec - c_new ≤ (OneSidedTree.step S₁ c₁ cont).maxSurplusRec)
    (hnpr : H.goAlone₁ Φ - c_new ≤ (OneSidedTree.step S₁ c₁ cont).goAlone₁ Φ)
    (hEff : (TargetPlan.step (c₁ := c₁) t child).IsEfficientEverywhere)
    (hSlack : (TargetPlan.step (c₁ := c₁) t child).HasStrictSlack Φ)
    (hEffH : πH.IsEfficientEverywhere) (hSlackH : πH.HasStrictSlack Φ)
    (w : R × R) (hsum : w.1 + w.2 = (OneSidedTree.step S₁ c₁ cont).maxSurplusRec)
    (hvalid : (TargetPlan.step (c₁ := c₁) t child).IsValidTarget Φ w) :
    let ρ' := carriedRule Φ (liftTargetPlan c₁ c_new t child πH) w
    ρ'.rootVal = w ∧ ρ'.IsParetoEverywhere ∧ ρ'.IsLeafSecure Φ ∧ ρ'.IsStrictSubgameCTI := by
  have hM := (addStepBranch_maxSurplus_eq_iff S₁ c₁ cont c_new H).mpr hnp
  have hG := (addStepBranch_goAlone₁_eq_iff Φ S₁ c₁ cont c_new H).mpr hnpr
  have hEff' : (liftTargetPlan c₁ c_new t child πH).IsEfficientEverywhere := by
    refine ⟨?_, fun s => ?_⟩
    · change (cont t).maxSurplusRec - c₁ t = (addStepBranch S₁ c₁ cont c_new H).maxSurplusRec
      rw [hM]; exact hEff.1
    · cases s with
      | some a => exact hEff.2 a
      | none => exact hEffH
  have hSlack' : (liftTargetPlan c₁ c_new t child πH).HasStrictSlack Φ := by
    refine ⟨?_, fun s => ?_⟩
    · change (addStepBranch S₁ c₁ cont c_new H).goAlone₁ Φ + (child t).floor₂ Φ <
        (addStepBranch S₁ c₁ cont c_new H).maxSurplusRec
      rw [hM, hG]; exact hSlack.1
    · cases s with
      | some a => exact hSlack.2 a
      | none => exact hSlackH
  have hvalid' : (liftTargetPlan c₁ c_new t child πH).IsValidTarget Φ w := by
    change (addStepBranch S₁ c₁ cont c_new H).goAlone₁ Φ < w.1 ∧ (child t).floor₂ Φ < w.2
    rw [hG]; exact hvalid
  have hspec := carriedRule_spec Φ (liftTargetPlan c₁ c_new t child πH) w
    hEff' hSlack' (by rw [hM]; exact hsum) hvalid'
  exact ⟨carriedRule_rootVal _ _ _, hspec.1, hspec.2.1, hspec.2.2⟩

end BranchCharacterization

/-! ### §4 Diffractor's Q2 / $G'_\varepsilon$ Conditional-Threat Taxonomy Under `iesdsFixFloor` -/

section ConditionalThreatQ2

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Base game $G$ of Diffractor's Q2 (`Unit × Bool`):
`((), true) ↦ (0, v)` (`b₁`), `((), false) ↦ (v, 0)` (`b₂`). -/
def q2Base (v : R) : TwoPlayerGame Unit Bool R where
  u₁ _ b := if b then 0 else v
  u₂ _ b := if b then v else 0

/-- Exact-tie conditional threat $G'$ (`Bool × Bool`):
* `true` (`a`): `(0, v)` on `b₁`, `(v, 0)` on `b₂`.
* `false` (`a'`): `(0, -d)` on `b₁`, `(v, 0)` on `b₂`. -/
def q2CondThreat (v d : R) : TwoPlayerGame Bool Bool R where
  u₁ _ b := if b then 0 else v
  u₂ a b := if b then (if a then v else -d) else 0

/-- Costly conditional threat $G'_{\text{threat},\varepsilon}$ (`Bool × Bool`):
* `true` (`a`): `(0, v)` on `b₁`, `(v, 0)` on `b₂`.
* `false` (`a'_ε`): `(-ε, -d)` on `b₁`, `(v - ε, 0)` on `b₂`. -/
def q2CostlyThreat (v ε d : R) : TwoPlayerGame Bool Bool R where
  u₁ a b := (if b then 0 else v) - (if a then 0 else ε)
  u₂ a b := if b then (if a then v else -d) else 0

/-- Charitable-option perturbation $G'_{\text{charity},\varepsilon}$ (`Bool × Bool`,
Diffractor's $G'_\varepsilon$):
* `true` (`a_ε`): `(-ε, v)` on `b₁`, `(v - ε, 0)` on `b₂`.
* `false` (`a'`): `(0, -d)` on `b₁`, `(v, 0)` on `b₂`. -/
def q2CharityPerturb (v ε d : R) : TwoPlayerGame Bool Bool R where
  u₁ a b := (if b then 0 else v) - (if a then ε else 0)
  u₂ a b := if b then (if a then v else -d) else 0

omit [IsStrictOrderedRing R] in
theorem q2Base_maxSurplus (v : R) : maxSurplus (q2Base v) = v := by
  unfold maxSurplus
  rw [finMax_curry (fun a b => (q2Base v).u₁ a b + (q2Base v).u₂ a b),
    finMax_of_subsingleton _ (), finMax_bool]
  simp [q2Base]

omit [IsStrictOrderedRing R] in
theorem q2Base_iesdsFix (v : R) (hv : 0 < v) :
    iesdsFixSec₁ (q2Base v) = 0 ∧ iesdsFixSec₂ (q2Base v) = v := by
  let G := q2Base v
  have hB1 : ∀ b ∈ (iesdsSets G 1).2, b = true := by
    classical
    intro b hb
    simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and] at hb
    cases b with
    | true => rfl
    | false =>
      exfalso; apply hb; refine ⟨true, fun _ _ => ?_⟩; simp [G, q2Base, hv]
  have hBfix : ∀ b ∈ (iesdsFix G).2, b = true := by
    intro b hb
    have hsub : (iesdsSets G 3).2 ⊆ (iesdsSets G 1).2 :=
      Finset.Subset.trans (iesdsSets_step_subset G 2).2 (iesdsSets_step_subset G 1).2
    have hcard : Fintype.card Unit + Fintype.card Bool = 3 := by decide
    have hb3 : b ∈ (iesdsSets G 3).2 := by simpa [iesdsFix, hcard] using hb
    exact hB1 b (hsub hb3)
  obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G (Fintype.card Unit + Fintype.card Bool)).1
  obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty G (Fintype.card Unit + Fintype.card Bool)).2
  constructor
  · unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun _ _ =>
        le_trans (Finset.inf'_le _ hb₀) (by rw [hBfix b₀ hb₀]; simp [q2Base])
    · have hinf : (0 : R) ≤ (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 (fun b => G.u₁ a₀ b) :=
        Finset.le_inf' _ _ fun b hb => by rw [hBfix b hb]; simp [G, q2Base]
      exact le_trans hinf (Finset.le_sup'
        (fun a => (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 fun b => G.u₁ a b) ha₀)
  · unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b _ =>
        le_trans (Finset.inf'_le _ ha₀) (by cases b <;> simp [q2Base, hv.le])
    · have hinf : v ≤ (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 (fun a => G.u₂ a b₀) :=
        Finset.le_inf' _ _ fun _ _ => by rw [hBfix b₀ hb₀]; simp [G, q2Base]
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 fun a => G.u₂ a b) hb₀)

/-- **(1) Base game $G$**: `iesdsFixFloor` split gives `(0, v)`. -/
theorem q2Base_iesdsFix_split (v : R) (hv : 0 < v) :
    (PreContact.trivial (q2Base v)).splitOutcomeF iesdsFixFloor () () = (0, v) := by
  obtain ⟨h1, h2⟩ := q2Base_iesdsFix v hv
  rw [splitOutcomeF_trivial]
  change (iesdsFixSec₁ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2,
          iesdsFixSec₂ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2) = _
  rw [h1, h2, q2Base_maxSurplus v]
  congr 1 <;> ring

/-- **(2) Endowed costly conditional threat $G'_{\text{threat},\varepsilon}$**: for *any*
`ε > 0` and *any* `d ≥ 0`, 2-round IESDS deletes the costly threat in round 1 and restores
Bob's dominance of `b₁` in round 2 — yielding `(0, v)` identically! -/
theorem q2CostlyThreat_iesdsFix_split (v ε d : R) (hv : 0 < v) (hε : 0 < ε) (hd : 0 ≤ d) :
    (PreContact.trivial (q2CostlyThreat v ε d)).splitOutcomeF iesdsFixFloor () () = (0, v) := by
  let G := q2CostlyThreat v ε d
  have hM : maxSurplus G = v := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      cases a <;> cases b <;> simp [G, q2CostlyThreat] <;> linarith
    · exact le_trans (by simp [G, q2CostlyThreat])
        (le_finMax (fun p : Bool × Bool => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (true, true))
  have hA1 : ∀ a ∈ (iesdsSets G 1).1, a = true := by
    intro a ha
    rw [iesdsSets, mem_undomStep₁_iff] at ha
    cases a with
    | true => rfl
    | false =>
      exfalso; apply ha.2; refine ⟨true, Finset.mem_univ _, fun b _ => ?_⟩
      cases b <;> simp [G, q2CostlyThreat] <;> linarith
  have hB2 : ∀ b ∈ (iesdsSets G 2).2, b = true := by
    intro b hb
    rw [iesdsSets, mem_undomStep₂_iff] at hb
    cases b with
    | true => rfl
    | false =>
      exfalso; apply hb.2
      have htrueB1 : true ∈ (iesdsSets G 1).2 := by
        rw [iesdsSets, mem_undomStep₂_iff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨b', _, hlt⟩
        have h := hlt true (Finset.mem_univ _)
        cases b' with
        | true => simp [G, q2CostlyThreat] at h
        | false => simp [G, q2CostlyThreat] at h; linarith
      refine ⟨true, htrueB1, fun a ha => ?_⟩
      rw [hA1 a ha]; simp [G, q2CostlyThreat, hv]
  have hcard : Fintype.card Bool + Fintype.card Bool = 4 := by decide
  have hAfix : ∀ a ∈ (iesdsFix G).1, a = true := by
    intro a ha
    have h4 : a ∈ (iesdsSets G 4).1 := by simpa [iesdsFix, hcard] using ha
    exact hA1 a ((iesdsSets_step_subset G 1).1 ((iesdsSets_step_subset G 2).1
      ((iesdsSets_step_subset G 3).1 h4)))
  have hBfix : ∀ b ∈ (iesdsFix G).2, b = true := by
    intro b hb
    have h4 : b ∈ (iesdsSets G 4).2 := by simpa [iesdsFix, hcard] using hb
    exact hB2 b ((iesdsSets_step_subset G 2).2 ((iesdsSets_step_subset G 3).2 h4))
  obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G (Fintype.card Bool + Fintype.card Bool)).1
  obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty G (Fintype.card Bool + Fintype.card Bool)).2
  have h1 : iesdsFixSec₁ G = 0 := by
    unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a ha =>
        le_trans (Finset.inf'_le _ hb₀) (by rw [hAfix a ha, hBfix b₀ hb₀]; simp [G, q2CostlyThreat])
    · have hinf : (0 : R) ≤ (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 (fun b => G.u₁ a₀ b) :=
        Finset.le_inf' _ _ fun b hb => by rw [hAfix a₀ ha₀, hBfix b hb]; simp [G, q2CostlyThreat]
      exact le_trans hinf (Finset.le_sup'
        (fun a => (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 fun b => G.u₁ a b) ha₀)
  have h2 : iesdsFixSec₂ G = v := by
    unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b hb =>
        le_trans (Finset.inf'_le _ ha₀) (by rw [hAfix a₀ ha₀, hBfix b hb]; simp [G, q2CostlyThreat])
    · have hinf : v ≤ (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 (fun a => G.u₂ a b₀) :=
        Finset.le_inf' _ _ fun a ha => by rw [hAfix a ha, hBfix b₀ hb₀]; simp [G, q2CostlyThreat]
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 fun a => G.u₂ a b) hb₀)
  rw [splitOutcomeF_trivial]
  change (iesdsFixSec₁ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2,
          iesdsFixSec₂ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2) = _
  rw [hM, h1, h2]
  congr 1 <;> ring

/-- **(3) Charitable-option perturbation $G'_{\text{charity},\varepsilon}$**: for *any*
`ε > 0` and *any* `d > 0`, 2-round IESDS deletes `a_ε` in round 1 and `b₁` in round 2,
yielding `(v, 0)` — completely immune to PDAI + Continuity's reverse hostage-taking! -/
theorem q2CharityPerturb_iesdsFix_split (v ε d : R) (hv : 0 < v) (hε : 0 < ε) (hd : 0 < d) :
    (PreContact.trivial (q2CharityPerturb v ε d)).splitOutcomeF iesdsFixFloor () () = (v, 0) := by
  let G := q2CharityPerturb v ε d
  have hM : maxSurplus G = v := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      cases a <;> cases b <;> simp [G, q2CharityPerturb] <;> linarith
    · exact le_trans (by simp [G, q2CharityPerturb])
        (le_finMax (fun p : Bool × Bool => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (false, false))
  have hA1 : ∀ a ∈ (iesdsSets G 1).1, a = false := by
    intro a ha
    rw [iesdsSets, mem_undomStep₁_iff] at ha
    cases a with
    | false => rfl
    | true =>
      exfalso; apply ha.2; refine ⟨false, Finset.mem_univ _, fun b _ => ?_⟩
      cases b <;> simp [G, q2CharityPerturb] <;> linarith
  have hB2 : ∀ b ∈ (iesdsSets G 2).2, b = false := by
    intro b hb
    rw [iesdsSets, mem_undomStep₂_iff] at hb
    cases b with
    | false => rfl
    | true =>
      exfalso; apply hb.2
      have hfalseB1 : false ∈ (iesdsSets G 1).2 := by
        rw [iesdsSets, mem_undomStep₂_iff]
        refine ⟨Finset.mem_univ _, ?_⟩
        rintro ⟨b', _, hlt⟩
        have h := hlt false (Finset.mem_univ _)
        cases b' with
        | false => simp [G, q2CharityPerturb] at h
        | true => simp [G, q2CharityPerturb] at h; linarith
      refine ⟨false, hfalseB1, fun a ha => ?_⟩
      rw [hA1 a ha]; simp [G, q2CharityPerturb, hd]
  have hcard : Fintype.card Bool + Fintype.card Bool = 4 := by decide
  have hAfix : ∀ a ∈ (iesdsFix G).1, a = false := by
    intro a ha
    have h4 : a ∈ (iesdsSets G 4).1 := by simpa [iesdsFix, hcard] using ha
    exact hA1 a ((iesdsSets_step_subset G 1).1 ((iesdsSets_step_subset G 2).1
      ((iesdsSets_step_subset G 3).1 h4)))
  have hBfix : ∀ b ∈ (iesdsFix G).2, b = false := by
    intro b hb
    have h4 : b ∈ (iesdsSets G 4).2 := by simpa [iesdsFix, hcard] using hb
    exact hB2 b ((iesdsSets_step_subset G 2).2 ((iesdsSets_step_subset G 3).2 h4))
  obtain ⟨a₀, ha₀⟩ := (iesdsSets_nonempty G (Fintype.card Bool + Fintype.card Bool)).1
  obtain ⟨b₀, hb₀⟩ := (iesdsSets_nonempty G (Fintype.card Bool + Fintype.card Bool)).2
  have h1 : iesdsFixSec₁ G = v := by
    unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun a ha =>
        le_trans (Finset.inf'_le _ hb₀)
          (by rw [hAfix a ha, hBfix b₀ hb₀]; simp [G, q2CharityPerturb])
    · have hinf : v ≤ (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 (fun b => G.u₁ a₀ b) :=
        Finset.le_inf' _ _ fun b hb => by rw [hAfix a₀ ha₀, hBfix b hb]; simp [G, q2CharityPerturb]
      exact le_trans hinf (Finset.le_sup'
        (fun a => (iesdsFix G).2.inf' (iesdsSets_nonempty G _).2 fun b => G.u₁ a b) ha₀)
  have h2 : iesdsFixSec₂ G = 0 := by
    unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · exact Finset.sup'_le _ _ fun b hb =>
        le_trans (Finset.inf'_le _ ha₀)
          (by rw [hAfix a₀ ha₀, hBfix b hb]; simp [G, q2CharityPerturb])
    · have hinf : (0 : R) ≤ (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 (fun a => G.u₂ a b₀) :=
        Finset.le_inf' _ _ fun a ha => by rw [hAfix a ha, hBfix b₀ hb₀]; simp [G, q2CharityPerturb]
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsFix G).1.inf' (iesdsSets_nonempty G _).1 fun a => G.u₂ a b) hb₀)
  rw [splitOutcomeF_trivial]
  change (iesdsFixSec₁ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2,
          iesdsFixSec₂ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2) = _
  rw [hM, h1, h2]
  congr 1 <;> ring

theorem q2CondThreat_maxSurplus (v d : R) (hv : 0 ≤ v) (hd : 0 ≤ d) :
    maxSurplus (q2CondThreat v d) = v := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
    cases a with
    | true => cases b <;> simp [q2CondThreat]
    | false =>
      cases b with
      | true => simp [q2CondThreat]; linarith
      | false => simp [q2CondThreat]
  · exact le_trans (by simp [q2CondThreat])
      (le_finMax (fun p : Bool × Bool =>
        (q2CondThreat v d).u₁ p.1 p.2 + (q2CondThreat v d).u₂ p.1 p.2) (true, true))

theorem q2CondThreat_iesdsFix (v d : R) (hv : 0 < v) (hd : 0 < d) :
    iesdsFixSec₁ (q2CondThreat v d) = 0 ∧ iesdsFixSec₂ (q2CondThreat v d) = 0 := by
  let G := q2CondThreat v d
  have hstay : iesdsSets G 1 = (Finset.univ, Finset.univ) := by
    classical
    refine Prod.ext ?_ ?_
    · ext a
      simp only [iesdsSets, undomStep₁, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rintro ⟨a', hlt⟩
      have h := hlt true trivial
      simp [G, q2CondThreat] at h
    · ext b
      simp only [iesdsSets, undomStep₂, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      rintro ⟨b', hlt⟩
      cases b with
      | true =>
        have h := hlt true trivial
        cases b' with
        | true => simp [G, q2CondThreat] at h
        | false => simp [G, q2CondThreat] at h; linarith
      | false =>
        have h := hlt false trivial
        cases b' with
        | false => simp [G, q2CondThreat] at h
        | true => simp [G, q2CondThreat] at h; linarith
  have hfix : iesdsFix G = iesdsSets G 0 :=
    iesdsSets_eq_of_eq_succ G hstay _ (Nat.zero_le _)
  have h1 : iesdsFixSec₁ G = G.security₁ := iesdsSec₁_eq_of_sets_eq G hfix
  have h2 : iesdsFixSec₂ G = G.security₂ := iesdsSec₂_eq_of_sets_eq G hfix
  rw [h1, h2]
  constructor
  · unfold TwoPlayerGame.security₁
    rw [finMax_bool, finMin_bool, finMin_bool]
    simp [G, q2CondThreat, min_eq_left hv.le]
  · unfold TwoPlayerGame.security₂
    rw [finMax_bool, finMin_bool, finMin_bool]
    simp [G, q2CondThreat, min_eq_right (by linarith : -d ≤ v), max_eq_right (by linarith : -d ≤ 0)]

/-- **(4a) Endowed exact-tie conditional threat $G'$ (`ε = 0`)**: neither action is strictly
dominated, so `iesdsFixFloor` splits the History-1 / History-2 ambiguity at `(v / 2, v / 2)`
(matching ROSE). -/
theorem q2CondThreat_endowed_split (v d : R) (hv : 0 < v) (hd : 0 < d) :
    (PreContact.trivial (q2CondThreat v d)).splitOutcomeF iesdsFixFloor () () = (v / 2, v / 2) := by
  obtain ⟨h1, h2⟩ := q2CondThreat_iesdsFix v d hv hd
  rw [splitOutcomeF_trivial]
  change (iesdsFixSec₁ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2,
          iesdsFixSec₂ _ + (maxSurplus _ - iesdsFixSec₁ _ - iesdsFixSec₂ _) / 2) = _
  rw [h1, h2, q2CondThreat_maxSurplus v d hv.le hd.le]
  congr 1 <;> ring

/-- Stage-0 choice to acquire the zero-execution-cost conditional threat $G'$ at cost `c`,
or stay in the clean base game $G$. -/
def q2AcquiredThreatTree (v d c : R) : StageGame R :=
  .step (finAct Bool) (finAct Unit) (fun b => if b then c else 0) (fun _ => 0)
    (fun b _ => if b then .leaf (finAct Bool) (finAct Bool) (q2CondThreat v d)
      else .leaf (finAct Unit) (finAct Bool) (q2Base v))

/-- **(4b) Acquired zero-execution-cost conditional threat earns NOTHING**:
Even when the conditional threat $G'$ has literally *zero* execution cost (`ε = 0`), if
acquiring the conditional threat costs *any* `c > 0`, then *every* feasible,
`iesdsFixFamily`-secure, subgame-CTI `TreeRule` with Pareto root MUST yield `(0, v)`! -/
theorem q2CondThreat_acquired_earns_nothing (v d c : R) (hv : 0 < v) (hd : 0 < d) (hc : 0 < c)
    (ρ : TreeRule (q2AcquiredThreatTree v d c))
    (hF : ρ.IsFeasibleEverywhere) (hS : ρ.IsLeafSecure iesdsFixFamily)
    (hC : ρ.IsWeakSubgameCTI)
    (hroot : ρ.rootVal.1 + ρ.rootVal.2 = (q2AcquiredThreatTree v d c).maxSurplusRec) :
    ρ.rootVal = (0, v) := by
  have hM : (q2AcquiredThreatTree v d c).maxSurplusRec = v := by
    unfold q2AcquiredThreatTree StageGame.maxSurplusRec
    rw [finMax_curry (fun (b : Bool) (_ : Unit) =>
      (if b then StageGame.leaf (finAct Bool) (finAct Bool) (q2CondThreat v d)
        else StageGame.leaf (finAct Unit) (finAct Bool) (q2Base v)).maxSurplusRec -
        (if b then c else 0) - 0),
      finMax_bool, finMax_of_subsingleton _ (), finMax_of_subsingleton _ ()]
    simp only [↓reduceIte, Bool.false_eq_true, sub_zero, StageGame.maxSurplusRec,
      q2CondThreat_maxSurplus v d hv.le hd.le, q2Base_maxSurplus v]
    exact max_eq_right (by linarith)
  rw [hM] at hroot
  unfold q2AcquiredThreatTree at ρ hF hS hC hroot
  cases ρ with
  | step val child =>
    rcases hC with ⟨⟨t₁, u, -, -, heq⟩, hch⟩
    have hv1 : (child t₁ u).rootVal.1 - (if t₁ then c else 0) = val.1 := congrArg Prod.fst heq
    have hv2 : (child t₁ u).rootVal.2 - 0 = val.2 := congrArg Prod.snd heq
    change val.1 + val.2 = v at hroot
    cases t₁ with
    | true =>
      have hf : (child true u).rootVal.1 + (child true u).rootVal.2 ≤ v := by
        have h := hF.2 true u
        cases hc' : child true u with
        | leaf w =>
          rw [hc'] at h
          change w.1 + w.2 ≤ maxSurplus (q2CondThreat v d) at h
          rw [q2CondThreat_maxSurplus v d hv.le hd.le] at h
          exact h
      simp only [↓reduceIte, sub_zero] at hv1 hv2
      linarith
    | false =>
      have hsecF := TreeRule.subgameCTI_ge_floorRec iesdsFixFamily (child false u)
        (hS false u) (hch false u)
      obtain ⟨hb1, hb2⟩ := q2Base_iesdsFix v hv
      simp only [Bool.false_eq_true, ↓reduceIte, sub_zero] at hv1 hv2
      have h1 : 0 ≤ val.1 := by
        have : iesdsFixSec₁ (q2Base v) ≤ (child false u).rootVal.1 := hsecF.1
        rw [hb1] at this; linarith
      have h2 : v ≤ val.2 := by
        have : iesdsFixSec₂ (q2Base v) ≤ (child false u).rootVal.2 := hsecF.2
        rw [hb2] at this; linarith
      exact Prod.ext (by change val.1 = 0; linarith) (by change val.2 = v; linarith)

end ConditionalThreatQ2

end Rati.Bargaining
