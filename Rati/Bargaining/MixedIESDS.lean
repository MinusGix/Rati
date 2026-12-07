/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.ThreatCharacterization

/-!
# Mixed-Strategy Strict Dominance, Mixed IESDS Fixed Points, & Hedged-Threat Separation

Building on `ThreatCharacterization.lean`, this module extends leaf-level threat elimination from
pure-strategy IESDS (`iesdsFixFloor`) to **finite mixed-strategy strict dominance**
(`mixedIesdsFix`) — completely `ℝ`-free over any ordered field `R`
(`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`) and without LP or Farkas' lemma.

## Main Results

1. **§1 Finite Distributions (`FinDist α R S`) & Mixed Strict Dominance**:
   * `FinDist α R S`: finitely supported probability distributions on `S : Finset α` with weights
     in `R`, together with `dirac`, `mono`, `convexComb`, `mapSome`, `unmapSome`, and expected
     payoffs `eu₁`, `eu₂`.
   * `IsMixedDom₁` / `IsMixedDom₂` and `mixedUndomStep₁` / `mixedUndomStep₂`: simultaneous
     mixed-strategy elimination steps, proved nonempty (`mixedUndomStep₁_nonempty`) and strictly
     refining pure `undomStep₁/₂` (`mixedUndomStep₁_subset_undomStep₁`).
2. **§2 Mixed Maximal-Dominator Lemma & Fixed Point (`mixedIesdsFix`)**:
   * `eliminate_self_mixedDom₁/₂`: if `σ` on `S` strictly dominates `d ∈ S` on `S₂`, then
     `σ.w d < 1` and rescaling by `(1 - σ.w d)⁻¹` yields a dominating mixture on `S.erase d`.
   * `substitute_mixedDom₁/₂` and `eliminate_set_mixedDom₁/₂`: eliminating any finite set `D ⊆ S`
     of mixed-dominated actions simultaneously via inductive weight substitution.
   * `exists_mixedUndom_dominating₁/₂`: every eliminated action is strictly dominated by a mixture
     supported entirely on *surviving* actions.
   * `mixedIesdsSets`, `mixedIesdsSets_stabilize`, `mixedIesdsFix`, `mixedIesdsFixFloor`,
     `mixedIesdsFixFamily`: stabilizes within `card A + card B` rounds, refines pure `iesdsSets`
     at every round (`mixedIesdsSets_subset_iesdsSets`), is universally feasible
     (`add_le_maxSurplus`), and evaluates `null` to `(0, 0)`.
3. **§3 Exact Mixed-Dominance Leaf Invariance**:
   * `mixedIesdsSets_addAction₁_sandwich` (and symmetric Player-2 version): exact inductive
     sandwich for adding *any* action strictly dominated by a finite mixture `σ : FinDist A R univ`,
     even with arbitrary opponent-dependent collateral harm `p₂ b`.
   * **`mixedIesdsFixFloor_addAction₁_mixedDom`** &
     **`mixedIesdsFixFloor_addAction₁_nonSurplus_invariant`**: adding any mixture-dominated action
     leaves `(mixedIesdsFixSec₁, mixedIesdsFixSec₂)` identically unchanged (and leaves the
     derived split invariant whenever it creates no new surplus).
4. **§4 Sharp 3×2 Hedged-Threat Separation & Pure-vs-Mixed Security Nuance**:
   * `matchingBase v` and `hedgedThreatGame v h d` (adding `(h, -d)` via `addAction₁`)
     with `0 < h`, `2 * h < v`, `0 < d`:
     - Pure `iesdsFixFloor` fails to delete `none`: `iesdsFixSec₁ = h`, `iesdsFixSec₂ = -d`
       (Player 1 extorts `d / 2` from a mixture-dominated threat!).
     - **`mixedIesdsFixFloor` deletes `none` in round 1** via the 50/50 mixture, restoring
       `mixedIesdsFixSec₂ = 0` and the threat-free `(v / 2, v / 2)` split!
     - **Pure-vs-mixed security nuance (`hedgedThreat_pure_vs_mixed_security`)**: pure maximin
       over surviving mixed-IESDS actions is *not* monotone with respect to raw pure `security₁`
       (`mixedIesdsFixSec₁ = 0 < h = security₁`), because the eliminated action `none` was beaten
       only by the 50/50 *mixture* (which guarantees expected payoff `v / 2 > h` against every
       opponent action).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Finite Distributions (`FinDist`) & Mixed Strict Dominance -/

section FinDistDefs

variable {α R : Type*} [Field R] [LinearOrder R]

/-- A finite probability distribution over `α` taking values in `R`, supported in `S : Finset α`. -/
structure FinDist (α R : Type*) [Field R] [LinearOrder R] (S : Finset α) where
  w : α → R
  nonneg : ∀ a, 0 ≤ w a
  support_subset : ∀ a, a ∉ S → w a = 0
  sum_eq_one : ∑ a ∈ S, w a = 1

namespace FinDist

/-- Point-mass (pure) distribution at `a ∈ S`. -/
def dirac [DecidableEq α] [IsStrictOrderedRing R] {S : Finset α} (a : α) (ha : a ∈ S) :
    FinDist α R S where
  w x := if x = a then 1 else 0
  nonneg x := by
    split_ifs
    · exact zero_le_one
    · exact le_rfl
  support_subset x hx := by
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (h ▸ ha) hx
  sum_eq_one := by
    simp [ha]

/-- Widen the ambient support finset of a `FinDist` along `S ⊆ T`. -/
def mono {S T : Finset α} (hST : S ⊆ T) (σ : FinDist α R S) : FinDist α R T where
  w := σ.w
  nonneg := σ.nonneg
  support_subset a ha := σ.support_subset a (fun h => ha (hST h))
  sum_eq_one := by
    rw [← Finset.sum_subset hST (fun a _ ha => σ.support_subset a ha)]
    exact σ.sum_eq_one

/-- Convex combination `(1 - t) • σ + t • τ` for `0 ≤ t ≤ 1`. -/
def convexComb [IsStrictOrderedRing R] {S : Finset α} (σ τ : FinDist α R S)
    (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : FinDist α R S where
  w a := (1 - t) * σ.w a + t * τ.w a
  nonneg a := add_nonneg (mul_nonneg (sub_nonneg.mpr ht1) (σ.nonneg a))
    (mul_nonneg ht0 (τ.nonneg a))
  support_subset a ha := by
    rw [σ.support_subset a ha, τ.support_subset a ha]
    ring
  sum_eq_one := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      σ.sum_eq_one, τ.sum_eq_one]
    ring

/-- Push a distribution on `S : Finset α` forward to `S.image some : Finset (Option α)`. -/
def mapSome [DecidableEq α] {S : Finset α} (σ : FinDist α R S) :
    FinDist (Option α) R (S.image some) where
  w
    | some a => σ.w a
    | none => 0
  nonneg x := by
    cases x with
    | some a => exact σ.nonneg a
    | none => exact le_rfl
  support_subset x hx := by
    cases x with
    | none => rfl
    | some a => exact σ.support_subset a (fun ha => hx (Finset.mem_image_of_mem some ha))
  sum_eq_one := by
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    exact σ.sum_eq_one

/-- Pull back a distribution supported inside `T ⊆ S.image some` to `S : Finset α`. -/
def unmapSome [DecidableEq α] {S : Finset α} {T : Finset (Option α)}
    (hT : T ⊆ S.image some) (σ : FinDist (Option α) R T) : FinDist α R S where
  w a := σ.w (some a)
  nonneg a := σ.nonneg (some a)
  support_subset a ha := σ.support_subset (some a) fun h => by
    rcases Finset.mem_image.mp (hT h) with ⟨a', ha', heq⟩
    cases heq
    exact ha ha'
  sum_eq_one := by
    have h1 := (σ.mono hT).sum_eq_one
    rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)] at h1
    exact h1

end FinDist

end FinDistDefs

section MixedDominance

variable {A B R : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Expected payoff to Player 1 under mixed strategy `σ` against pure action `b`. -/
def eu₁ (G : TwoPlayerGame A B R) {S₁ : Finset A} (σ : FinDist A R S₁) (b : B) : R :=
  ∑ a ∈ S₁, σ.w a * G.u₁ a b

/-- Expected payoff to Player 2 under mixed strategy `τ` against pure action `a`. -/
def eu₂ (G : TwoPlayerGame A B R) {S₂ : Finset B} (a : A) (τ : FinDist B R S₂) : R :=
  ∑ b ∈ S₂, τ.w b * G.u₂ a b

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₁_dirac [DecidableEq A] (G : TwoPlayerGame A B R) {S₁ : Finset A}
    (a : A) (ha : a ∈ S₁) (b : B) :
    eu₁ G (FinDist.dirac a ha) b = G.u₁ a b := by
  unfold eu₁ FinDist.dirac
  simp [ha]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₂_dirac [DecidableEq B] (G : TwoPlayerGame A B R) {S₂ : Finset B}
    (a : A) (b : B) (hb : b ∈ S₂) :
    eu₂ G a (FinDist.dirac b hb) = G.u₂ a b := by
  unfold eu₂ FinDist.dirac
  simp [hb]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₁_mono (G : TwoPlayerGame A B R) {S T : Finset A} (hST : S ⊆ T)
    (σ : FinDist A R S) (b : B) :
    eu₁ G (σ.mono hST) b = eu₁ G σ b := by
  unfold eu₁ FinDist.mono
  symm
  exact Finset.sum_subset hST fun a _ ha => by rw [σ.support_subset a ha, zero_mul]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₂_mono (G : TwoPlayerGame A B R) {S T : Finset B} (hST : S ⊆ T)
    (a : A) (τ : FinDist B R S) :
    eu₂ G a (τ.mono hST) = eu₂ G a τ := by
  unfold eu₂ FinDist.mono
  symm
  exact Finset.sum_subset hST fun b _ hb => by rw [τ.support_subset b hb, zero_mul]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₁_convexComb (G : TwoPlayerGame A B R) {S₁ : Finset A}
    (σ τ : FinDist A R S₁) (t : R) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (b : B) :
    eu₁ G (σ.convexComb τ t ht0 ht1) b = (1 - t) * eu₁ G σ b + t * eu₁ G τ b := by
  unfold eu₁ FinDist.convexComb
  simp_rw [add_mul, mul_assoc]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₁_mapSome [DecidableEq A] (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    {S₁ : Finset A} (σ : FinDist A R S₁) (b : B) :
    eu₁ (addAction₁ G p₁ p₂) σ.mapSome b = eu₁ G σ b := by
  unfold eu₁ FinDist.mapSome
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rfl

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₁_unmapSome [DecidableEq A] (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    {S₁ : Finset A} {T : Finset (Option A)} (hT : T ⊆ S₁.image some)
    (σ : FinDist (Option A) R T) (b : B) :
    eu₁ G (σ.unmapSome hT) b = eu₁ (addAction₁ G p₁ p₂) σ b := by
  rw [← eu₁_mono (addAction₁ G p₁ p₂) hT σ b]
  unfold eu₁ FinDist.unmapSome FinDist.mono
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rfl

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₂_mapSome [DecidableEq B] (G : TwoPlayerGame A B R) (p₁ p₂ : A → R)
    {S₂ : Finset B} (a : A) (τ : FinDist B R S₂) :
    eu₂ (addAction₂ G p₁ p₂) a τ.mapSome = eu₂ G a τ := by
  unfold eu₂ FinDist.mapSome
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rfl

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem eu₂_unmapSome [DecidableEq B] (G : TwoPlayerGame A B R) (p₁ p₂ : A → R)
    {S₂ : Finset B} {T : Finset (Option B)} (hT : T ⊆ S₂.image some)
    (a : A) (τ : FinDist (Option B) R T) :
    eu₂ G a (τ.unmapSome hT) = eu₂ (addAction₂ G p₁ p₂) a τ := by
  rw [← eu₂_mono (addAction₂ G p₁ p₂) hT a τ]
  unfold eu₂ FinDist.unmapSome FinDist.mono
  rw [Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
  rfl

/-- Pure action `a` of Player 1 is strictly dominated on `S₂` by some mixed strategy supported on
`S₁`. -/
def IsMixedDom₁ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (a : A) : Prop :=
  ∃ σ : FinDist A R S₁, ∀ b ∈ S₂, G.u₁ a b < eu₁ G σ b

/-- Pure action `b` of Player 2 is strictly dominated on `S₁` by some mixed strategy supported on
`S₂`. -/
def IsMixedDom₂ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (b : B) : Prop :=
  ∃ τ : FinDist B R S₂, ∀ a ∈ S₁, G.u₂ a b < eu₂ G a τ

/-- One round of mixed-strategy strict-dominance elimination for Player 1. -/
noncomputable def mixedUndomStep₁ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    Finset A := by
  classical
  exact S₁.filter fun a => ¬ IsMixedDom₁ G S₁ S₂ a

/-- One round of mixed-strategy strict-dominance elimination for Player 2. -/
noncomputable def mixedUndomStep₂ (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    Finset B := by
  classical
  exact S₂.filter fun b => ¬ IsMixedDom₂ G S₁ S₂ b

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem mem_mixedUndomStep₁_iff (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (a : A) :
    a ∈ mixedUndomStep₁ G S₁ S₂ ↔ a ∈ S₁ ∧ ¬ IsMixedDom₁ G S₁ S₂ a := by
  classical
  simp [mixedUndomStep₁]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem mem_mixedUndomStep₂_iff (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) (b : B) :
    b ∈ mixedUndomStep₂ G S₁ S₂ ↔ b ∈ S₂ ∧ ¬ IsMixedDom₂ G S₁ S₂ b := by
  classical
  simp [mixedUndomStep₂]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem mixedUndomStep₁_subset (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    mixedUndomStep₁ G S₁ S₂ ⊆ S₁ := by
  intro a ha
  exact (mem_mixedUndomStep₁_iff G S₁ S₂ a).mp ha |>.1

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] [IsStrictOrderedRing R] in
theorem mixedUndomStep₂_subset (G : TwoPlayerGame A B R) (S₁ : Finset A) (S₂ : Finset B) :
    mixedUndomStep₂ G S₁ S₂ ⊆ S₂ := by
  intro b hb
  exact (mem_mixedUndomStep₂_iff G S₁ S₂ b).mp hb |>.1

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₁_le_of_le (G : TwoPlayerGame A B R) {S₁ : Finset A} (σ : FinDist A R S₁)
    (b : B) (M : R) (hM : ∀ a ∈ S₁, G.u₁ a b ≤ M) :
    eu₁ G σ b ≤ M := by
  calc
    eu₁ G σ b = ∑ a ∈ S₁, σ.w a * G.u₁ a b := rfl
    _ ≤ ∑ a ∈ S₁, σ.w a * M :=
      Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hM a ha) (σ.nonneg a)
    _ = (∑ a ∈ S₁, σ.w a) * M := (Finset.sum_mul S₁ σ.w M).symm
    _ = M := by rw [σ.sum_eq_one, one_mul]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₂_le_of_le (G : TwoPlayerGame A B R) {S₂ : Finset B} (a : A) (τ : FinDist B R S₂)
    (M : R) (hM : ∀ b ∈ S₂, G.u₂ a b ≤ M) :
    eu₂ G a τ ≤ M := by
  calc
    eu₂ G a τ = ∑ b ∈ S₂, τ.w b * G.u₂ a b := rfl
    _ ≤ ∑ b ∈ S₂, τ.w b * M :=
      Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hM b hb) (τ.nonneg b)
    _ = (∑ b ∈ S₂, τ.w b) * M := (Finset.sum_mul S₂ τ.w M).symm
    _ = M := by rw [τ.sum_eq_one, one_mul]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Any action maximizing `G.u₁ · b₀` for a fixed `b₀ ∈ S₂` survives `mixedUndomStep₁`. -/
theorem mixedUndomStep₁_nonempty (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : (mixedUndomStep₁ G S₁ S₂).Nonempty := by
  obtain ⟨b₀, hb₀⟩ := h₂
  obtain ⟨aStar, haStar, hmax⟩ := Finset.exists_mem_eq_sup' h₁ (fun a => G.u₁ a b₀)
  refine ⟨aStar, (mem_mixedUndomStep₁_iff G S₁ S₂ aStar).mpr ⟨haStar, ?_⟩⟩
  rintro ⟨σ, hlt⟩
  have hle : eu₁ G σ b₀ ≤ G.u₁ aStar b₀ :=
    eu₁_le_of_le G σ b₀ (G.u₁ aStar b₀) fun a ha => by
      rw [← hmax]
      exact Finset.le_sup' (fun a => G.u₁ a b₀) ha
  exact not_lt.mpr hle (hlt b₀ hb₀)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Any action maximizing `G.u₂ a₀ ·` for a fixed `a₀ ∈ S₁` survives `mixedUndomStep₂`. -/
theorem mixedUndomStep₂_nonempty (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) (h₂ : S₂.Nonempty) : (mixedUndomStep₂ G S₁ S₂).Nonempty := by
  obtain ⟨a₀, ha₀⟩ := h₁
  obtain ⟨bStar, hbStar, hmax⟩ := Finset.exists_mem_eq_sup' h₂ (fun b => G.u₂ a₀ b)
  refine ⟨bStar, (mem_mixedUndomStep₂_iff G S₁ S₂ bStar).mpr ⟨hbStar, ?_⟩⟩
  rintro ⟨τ, hlt⟩
  have hle : eu₂ G a₀ τ ≤ G.u₂ a₀ bStar :=
    eu₂_le_of_le G a₀ τ (G.u₂ a₀ bStar) fun b hb => by
      rw [← hmax]
      exact Finset.le_sup' (fun b => G.u₂ a₀ b) hb
  exact not_lt.mpr hle (hlt a₀ ha₀)

omit [Fintype A] [Nonempty A] [Nonempty B] in
/-- Mixed-strategy elimination refines pure-strategy elimination at every step (Player 1). -/
theorem mixedUndomStep₁_subset_undomStep₁ (G : TwoPlayerGame A B R) (S₁ : Finset A)
    (S₂ : Finset B) : mixedUndomStep₁ G S₁ S₂ ⊆ undomStep₁ G S₁ S₂ := by
  classical
  intro a ha
  rw [mem_mixedUndomStep₁_iff] at ha
  rw [mem_undomStep₁_iff]
  refine ⟨ha.1, ?_⟩
  rintro ⟨a', ha', hlt⟩
  exact ha.2 ⟨FinDist.dirac a' ha', fun b hb => by simpa [eu₁_dirac] using hlt b hb⟩

omit [Nonempty A] [Fintype B] [Nonempty B] in
/-- Mixed-strategy elimination refines pure-strategy elimination at every step (Player 2). -/
theorem mixedUndomStep₂_subset_undomStep₂ (G : TwoPlayerGame A B R) (S₁ : Finset A)
    (S₂ : Finset B) : mixedUndomStep₂ G S₁ S₂ ⊆ undomStep₂ G S₁ S₂ := by
  classical
  intro b hb
  rw [mem_mixedUndomStep₂_iff] at hb
  rw [mem_undomStep₂_iff]
  refine ⟨hb.1, ?_⟩
  rintro ⟨b', hb', hlt⟩
  exact hb.2 ⟨FinDist.dirac b' hb', fun a ha => by simpa [eu₂_dirac] using hlt a ha⟩

/-! ### §2 Mixed Maximal-Dominator Lemma & Fixed Point (`mixedIesdsFix`) -/

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Self-weight elimination (Player 1)**: if a mixture `σ` on `S` strictly dominates `d ∈ S`
on nonempty `S₂`, then `σ.w d < 1` and rescaling the remaining weights produces a dominating
mixture supported on `S.erase d`. -/
theorem eliminate_self_mixedDom₁ [DecidableEq A] (G : TwoPlayerGame A B R)
    {S : Finset A} {S₂ : Finset B} (h₂ : S₂.Nonempty) {d : A} (hd : d ∈ S)
    (hdom : IsMixedDom₁ G S S₂ d) :
    IsMixedDom₁ G (S.erase d) S₂ d := by
  obtain ⟨σ, hlt⟩ := hdom
  have hsum_erase : ∑ a ∈ S.erase d, σ.w a = 1 - σ.w d := by
    have h := Finset.add_sum_erase S σ.w hd
    linarith [σ.sum_eq_one]
  have hwd_lt : σ.w d < 1 := by
    by_contra hge
    push Not at hge
    have hzero : ∀ a ∈ S.erase d, σ.w a = 0 := by
      have hsum0 : ∑ a ∈ S.erase d, σ.w a = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun a _ => σ.nonneg a)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => σ.nonneg a).mp hsum0
    have hwd1 : σ.w d = 1 := by
      have hsum0 : ∑ a ∈ S.erase d, σ.w a = 0 := Finset.sum_eq_zero hzero
      linarith
    obtain ⟨b₀, hb₀⟩ := h₂
    have heu : eu₁ G σ b₀ = G.u₁ d b₀ := by
      unfold eu₁
      rw [← Finset.add_sum_erase S (fun a => σ.w a * G.u₁ a b₀) hd]
      have hrem : ∑ a ∈ S.erase d, σ.w a * G.u₁ a b₀ = 0 :=
        Finset.sum_eq_zero fun a ha => by rw [hzero a ha, zero_mul]
      rw [hrem, hwd1, one_mul, add_zero]
    exact lt_irrefl _ (heu ▸ hlt b₀ hb₀)
  have hpos : 0 < 1 - σ.w d := sub_pos.mpr hwd_lt
  let τ : FinDist A R (S.erase d) :=
    { w := fun a => if a = d then 0 else σ.w a / (1 - σ.w d)
      nonneg := fun a => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (σ.nonneg a) hpos.le
      support_subset := fun a ha => by
        by_cases h : a = d
        · simp [h]
        · have haS : a ∉ S := fun hS => ha (Finset.mem_erase.mpr ⟨h, hS⟩)
          simp [h, σ.support_subset a haS]
      sum_eq_one := by
        have hcongr : ∑ a ∈ S.erase d, (if a = d then (0 : R) else σ.w a / (1 - σ.w d)) =
            ∑ a ∈ S.erase d, σ.w a / (1 - σ.w d) :=
          Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
        rw [hcongr, ← Finset.sum_div, hsum_erase, div_self hpos.ne'] }
  refine ⟨τ, fun b hb => ?_⟩
  have hmul : (1 - σ.w d) * eu₁ G τ b = eu₁ G σ b - σ.w d * G.u₁ d b := by
    have hsplit := Finset.add_sum_erase S (fun a => σ.w a * G.u₁ a b) hd
    have heu_τ : eu₁ G τ b = (∑ a ∈ S.erase d, σ.w a * G.u₁ a b) / (1 - σ.w d) := by
      unfold eu₁
      have hcongr : ∑ a ∈ S.erase d, τ.w a * G.u₁ a b =
          ∑ a ∈ S.erase d, (σ.w a * G.u₁ a b) / (1 - σ.w d) :=
        Finset.sum_congr rfl fun a ha => by
          simp [τ, (Finset.mem_erase.mp ha).1, div_mul_eq_mul_div]
      rw [hcongr, ← Finset.sum_div]
    rw [heu_τ, mul_div_cancel₀ _ hpos.ne']
    unfold eu₁
    linarith
  have hltb : (1 - σ.w d) * G.u₁ d b < (1 - σ.w d) * eu₁ G τ b := by
    rw [hmul]
    have h := hlt b hb
    linarith
  exact lt_of_mul_lt_mul_left hltb hpos.le

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Self-weight elimination (Player 2)**: symmetric mirror of `eliminate_self_mixedDom₁`. -/
theorem eliminate_self_mixedDom₂ [DecidableEq B] (G : TwoPlayerGame A B R)
    {S₁ : Finset A} {S : Finset B} (h₁ : S₁.Nonempty) {d : B} (hd : d ∈ S)
    (hdom : IsMixedDom₂ G S₁ S d) :
    IsMixedDom₂ G S₁ (S.erase d) d := by
  obtain ⟨τ, hlt⟩ := hdom
  have hsum_erase : ∑ b ∈ S.erase d, τ.w b = 1 - τ.w d := by
    have h := Finset.add_sum_erase S τ.w hd
    linarith [τ.sum_eq_one]
  have hwd_lt : τ.w d < 1 := by
    by_contra hge
    push Not at hge
    have hzero : ∀ b ∈ S.erase d, τ.w b = 0 := by
      have hsum0 : ∑ b ∈ S.erase d, τ.w b = 0 :=
        le_antisymm (by linarith) (Finset.sum_nonneg fun b _ => τ.nonneg b)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ => τ.nonneg b).mp hsum0
    have hwd1 : τ.w d = 1 := by
      have hsum0 : ∑ b ∈ S.erase d, τ.w b = 0 := Finset.sum_eq_zero hzero
      linarith
    obtain ⟨a₀, ha₀⟩ := h₁
    have heu : eu₂ G a₀ τ = G.u₂ a₀ d := by
      unfold eu₂
      rw [← Finset.add_sum_erase S (fun b => τ.w b * G.u₂ a₀ b) hd]
      have hrem : ∑ b ∈ S.erase d, τ.w b * G.u₂ a₀ b = 0 :=
        Finset.sum_eq_zero fun b hb => by rw [hzero b hb, zero_mul]
      rw [hrem, hwd1, one_mul, add_zero]
    exact lt_irrefl _ (heu ▸ hlt a₀ ha₀)
  have hpos : 0 < 1 - τ.w d := sub_pos.mpr hwd_lt
  let τ' : FinDist B R (S.erase d) :=
    { w := fun b => if b = d then 0 else τ.w b / (1 - τ.w d)
      nonneg := fun b => by
        split_ifs
        · exact le_rfl
        · exact div_nonneg (τ.nonneg b) hpos.le
      support_subset := fun b hb => by
        by_cases h : b = d
        · simp [h]
        · have hbS : b ∉ S := fun hS => hb (Finset.mem_erase.mpr ⟨h, hS⟩)
          simp [h, τ.support_subset b hbS]
      sum_eq_one := by
        have hcongr : ∑ b ∈ S.erase d, (if b = d then (0 : R) else τ.w b / (1 - τ.w d)) =
            ∑ b ∈ S.erase d, τ.w b / (1 - τ.w d) :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hcongr, ← Finset.sum_div, hsum_erase, div_self hpos.ne'] }
  refine ⟨τ', fun a ha => ?_⟩
  have hmul : (1 - τ.w d) * eu₂ G a τ' = eu₂ G a τ - τ.w d * G.u₂ a d := by
    have hsplit := Finset.add_sum_erase S (fun b => τ.w b * G.u₂ a b) hd
    have heu_τ' : eu₂ G a τ' = (∑ b ∈ S.erase d, τ.w b * G.u₂ a b) / (1 - τ.w d) := by
      unfold eu₂
      have hcongr : ∑ b ∈ S.erase d, τ'.w b * G.u₂ a b =
          ∑ b ∈ S.erase d, (τ.w b * G.u₂ a b) / (1 - τ.w d) :=
        Finset.sum_congr rfl fun b hb => by
          simp [τ', (Finset.mem_erase.mp hb).1, div_mul_eq_mul_div]
      rw [hcongr, ← Finset.sum_div]
    rw [heu_τ', mul_div_cancel₀ _ hpos.ne']
    unfold eu₂
    linarith
  have hlta : (1 - τ.w d) * G.u₂ a d < (1 - τ.w d) * eu₂ G a τ' := by
    rw [hmul]
    have h := hlt a ha
    linarith
  exact lt_of_mul_lt_mul_left hlta hpos.le

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Weight substitution (Player 1)**: given a mixture `τ` on `S.erase d` weakly beating `d` on
`S₂`, replacing `σ`'s weight on `d` with `σ.w d • τ` yields a mixture on `S.erase d` weakly
improving `σ` against every `b ∈ S₂`. -/
theorem substitute_mixedDom₁ [DecidableEq A] (G : TwoPlayerGame A B R)
    {S : Finset A} {S₂ : Finset B} {d : A} (hd : d ∈ S)
    (τ : FinDist A R (S.erase d)) (hτ : ∀ b ∈ S₂, G.u₁ d b ≤ eu₁ G τ b)
    (σ : FinDist A R S) :
    ∃ σ' : FinDist A R (S.erase d), ∀ b ∈ S₂, eu₁ G σ b ≤ eu₁ G σ' b := by
  have hsum_erase : ∑ a ∈ S.erase d, σ.w a = 1 - σ.w d := by
    have h := Finset.add_sum_erase S σ.w hd
    linarith [σ.sum_eq_one]
  let σ' : FinDist A R (S.erase d) :=
    { w := fun a => if a = d then 0 else σ.w a + σ.w d * τ.w a
      nonneg := fun a => by
        split_ifs
        · exact le_rfl
        · exact add_nonneg (σ.nonneg a) (mul_nonneg (σ.nonneg d) (τ.nonneg a))
      support_subset := fun a ha => by
        by_cases h : a = d
        · simp [h]
        · have haS : a ∉ S := fun hS => ha (Finset.mem_erase.mpr ⟨h, hS⟩)
          simp [h, σ.support_subset a haS, τ.support_subset a ha]
      sum_eq_one := by
        have hcongr : ∑ a ∈ S.erase d, (if a = d then (0 : R) else σ.w a + σ.w d * τ.w a) =
            ∑ a ∈ S.erase d, (σ.w a + σ.w d * τ.w a) :=
          Finset.sum_congr rfl fun a ha => by simp [(Finset.mem_erase.mp ha).1]
        rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_erase, τ.sum_eq_one]
        ring }
  refine ⟨σ', fun b hb => ?_⟩
  have hsplit := Finset.add_sum_erase S (fun a => σ.w a * G.u₁ a b) hd
  have heu' : eu₁ G σ' b =
      (∑ a ∈ S.erase d, σ.w a * G.u₁ a b) + σ.w d * eu₁ G τ b := by
    unfold eu₁
    have hcongr : ∑ a ∈ S.erase d, σ'.w a * G.u₁ a b =
        ∑ a ∈ S.erase d, (σ.w a * G.u₁ a b + σ.w d * (τ.w a * G.u₁ a b)) :=
      Finset.sum_congr rfl fun a ha => by
        simp [σ', (Finset.mem_erase.mp ha).1, add_mul, mul_assoc]
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hge := mul_le_mul_of_nonneg_left (hτ b hb) (σ.nonneg d)
  rw [heu']
  change ∑ a ∈ S, σ.w a * G.u₁ a b ≤ _
  linarith

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Weight substitution (Player 2)**: symmetric mirror of `substitute_mixedDom₁`. -/
theorem substitute_mixedDom₂ [DecidableEq B] (G : TwoPlayerGame A B R)
    {S₁ : Finset A} {S : Finset B} {d : B} (hd : d ∈ S)
    (τ' : FinDist B R (S.erase d)) (hτ' : ∀ a ∈ S₁, G.u₂ a d ≤ eu₂ G a τ')
    (τ : FinDist B R S) :
    ∃ τ'' : FinDist B R (S.erase d), ∀ a ∈ S₁, eu₂ G a τ ≤ eu₂ G a τ'' := by
  have hsum_erase : ∑ b ∈ S.erase d, τ.w b = 1 - τ.w d := by
    have h := Finset.add_sum_erase S τ.w hd
    linarith [τ.sum_eq_one]
  let τ'' : FinDist B R (S.erase d) :=
    { w := fun b => if b = d then 0 else τ.w b + τ.w d * τ'.w b
      nonneg := fun b => by
        split_ifs
        · exact le_rfl
        · exact add_nonneg (τ.nonneg b) (mul_nonneg (τ.nonneg d) (τ'.nonneg b))
      support_subset := fun b hb => by
        by_cases h : b = d
        · simp [h]
        · have hbS : b ∉ S := fun hS => hb (Finset.mem_erase.mpr ⟨h, hS⟩)
          simp [h, τ.support_subset b hbS, τ'.support_subset b hb]
      sum_eq_one := by
        have hcongr : ∑ b ∈ S.erase d, (if b = d then (0 : R) else τ.w b + τ.w d * τ'.w b) =
            ∑ b ∈ S.erase d, (τ.w b + τ.w d * τ'.w b) :=
          Finset.sum_congr rfl fun b hb => by simp [(Finset.mem_erase.mp hb).1]
        rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_erase, τ'.sum_eq_one]
        ring }
  refine ⟨τ'', fun a ha => ?_⟩
  have hsplit := Finset.add_sum_erase S (fun b => τ.w b * G.u₂ a b) hd
  have heu'' : eu₂ G a τ'' =
      (∑ b ∈ S.erase d, τ.w b * G.u₂ a b) + τ.w d * eu₂ G a τ' := by
    unfold eu₂
    have hcongr : ∑ b ∈ S.erase d, τ''.w b * G.u₂ a b =
        ∑ b ∈ S.erase d, (τ.w b * G.u₂ a b + τ.w d * (τ'.w b * G.u₂ a b)) :=
      Finset.sum_congr rfl fun b hb => by
        simp [τ'', (Finset.mem_erase.mp hb).1, add_mul, mul_assoc]
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hge := mul_le_mul_of_nonneg_left (hτ' a ha) (τ.nonneg d)
  rw [heu'']
  change ∑ b ∈ S, τ.w b * G.u₂ a b ≤ _
  linarith

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Batch elimination of mixed-dominated actions (Player 1)**:
If every `d ∈ D ⊆ S` is mixed-dominated on `(S, S₂)` (with `S₂.Nonempty`), then *every* action
mixed-dominated on `(S, S₂)` is mixed-dominated by a distribution supported entirely on `S \ D`. -/
theorem eliminate_set_mixedDom₁ [DecidableEq A] (G : TwoPlayerGame A B R) {S₂ : Finset B}
    (h₂ : S₂.Nonempty) :
    ∀ n : ℕ, ∀ (S D : Finset A), D.card = n → D ⊆ S →
      (∀ d ∈ D, IsMixedDom₁ G S S₂ d) →
      ∀ x : A, IsMixedDom₁ G S S₂ x → IsMixedDom₁ G (S \ D) S₂ x := by
  intro n
  induction n with
  | zero =>
    intro S D hcard _ _ x hx
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    simpa [hD] using hx
  | succ m ih =>
    intro S D hcard hDS hdomD x hx
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨d, hdD⟩ := hDne
    have hdS : d ∈ S := hDS hdD
    obtain ⟨τ, hτ⟩ := eliminate_self_mixedDom₁ G h₂ hdS (hdomD d hdD)
    have hstep : ∀ y : A, IsMixedDom₁ G S S₂ y → IsMixedDom₁ G (S.erase d) S₂ y := by
      intro y ⟨σ, hσ⟩
      obtain ⟨σ', hσ'⟩ := substitute_mixedDom₁ G hdS τ (fun b hb => (hτ b hb).le) σ
      exact ⟨σ', fun b hb => lt_of_lt_of_le (hσ b hb) (hσ' b hb)⟩
    have hcard' : (D.erase d).card = m := by
      rw [Finset.card_erase_of_mem hdD, hcard]; omega
    have hsub' : D.erase d ⊆ S.erase d := Finset.erase_subset_erase d hDS
    have hdom' : ∀ d' ∈ D.erase d, IsMixedDom₁ G (S.erase d) S₂ d' :=
      fun d' hd' => hstep d' (hdomD d' (Finset.mem_of_mem_erase hd'))
    have hres := ih (S.erase d) (D.erase d) hcard' hsub' hdom' x (hstep x hx)
    have heq : (S.erase d) \ (D.erase d) = S \ D := by
      ext a
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, haS⟩, hnot⟩
        exact ⟨haS, fun haD => hnot ⟨hne, haD⟩⟩
      · rintro ⟨haS, haD⟩
        exact ⟨⟨fun h => haD (h ▸ hdD), haS⟩, fun h => haD h.2⟩
    rwa [heq] at hres

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Batch elimination of mixed-dominated actions (Player 2)**: symmetric mirror. -/
theorem eliminate_set_mixedDom₂ [DecidableEq B] (G : TwoPlayerGame A B R) {S₁ : Finset A}
    (h₁ : S₁.Nonempty) :
    ∀ n : ℕ, ∀ (S D : Finset B), D.card = n → D ⊆ S →
      (∀ d ∈ D, IsMixedDom₂ G S₁ S d) →
      ∀ y : B, IsMixedDom₂ G S₁ S y → IsMixedDom₂ G S₁ (S \ D) y := by
  intro n
  induction n with
  | zero =>
    intro S D hcard _ _ y hy
    have hD : D = ∅ := Finset.card_eq_zero.mp hcard
    simpa [hD] using hy
  | succ m ih =>
    intro S D hcard hDS hdomD y hy
    have hDne : D.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨d, hdD⟩ := hDne
    have hdS : d ∈ S := hDS hdD
    obtain ⟨τ', hτ'⟩ := eliminate_self_mixedDom₂ G h₁ hdS (hdomD d hdD)
    have hstep : ∀ z : B, IsMixedDom₂ G S₁ S z → IsMixedDom₂ G S₁ (S.erase d) z := by
      intro z ⟨τ, hτ⟩
      obtain ⟨τ'', hτ''⟩ := substitute_mixedDom₂ G hdS τ' (fun a ha => (hτ' a ha).le) τ
      exact ⟨τ'', fun a ha => lt_of_lt_of_le (hτ a ha) (hτ'' a ha)⟩
    have hcard' : (D.erase d).card = m := by
      rw [Finset.card_erase_of_mem hdD, hcard]; omega
    have hsub' : D.erase d ⊆ S.erase d := Finset.erase_subset_erase d hDS
    have hdom' : ∀ d' ∈ D.erase d, IsMixedDom₂ G S₁ (S.erase d) d' :=
      fun d' hd' => hstep d' (hdomD d' (Finset.mem_of_mem_erase hd'))
    have hres := ih (S.erase d) (D.erase d) hcard' hsub' hdom' y (hstep y hy)
    have heq : (S.erase d) \ (D.erase d) = S \ D := by
      ext b
      simp only [Finset.mem_sdiff, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hne, hbS⟩, hnot⟩
        exact ⟨hbS, fun hbD => hnot ⟨hne, hbD⟩⟩
      · rintro ⟨hbS, hbD⟩
        exact ⟨⟨fun h => hbD (h ▸ hdD), hbS⟩, fun h => hbD h.2⟩
    rwa [heq] at hres

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Mixed maximal-dominator lemma (Player 1)**: every action eliminated by `mixedUndomStep₁` is
strictly dominated by a mixture supported entirely on *surviving* actions. -/
theorem exists_mixedUndom_dominating₁ (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₂ : S₂.Nonempty) {a : A} (ha : a ∈ S₁) (hnot : a ∉ mixedUndomStep₁ G S₁ S₂) :
    IsMixedDom₁ G (mixedUndomStep₁ G S₁ S₂) S₂ a := by
  classical
  have hdom : IsMixedDom₁ G S₁ S₂ a := by
    by_contra h
    exact hnot ((mem_mixedUndomStep₁_iff G S₁ S₂ a).mpr ⟨ha, h⟩)
  let D := S₁ \ mixedUndomStep₁ G S₁ S₂
  have hdomD : ∀ d ∈ D, IsMixedDom₁ G S₁ S₂ d := by
    intro d hd
    rcases Finset.mem_sdiff.mp hd with ⟨hd1, hdnot⟩
    by_contra h
    exact hdnot ((mem_mixedUndomStep₁_iff G S₁ S₂ d).mpr ⟨hd1, h⟩)
  have hres := eliminate_set_mixedDom₁ G h₂ D.card S₁ D rfl Finset.sdiff_subset hdomD a hdom
  have heq : S₁ \ D = mixedUndomStep₁ G S₁ S₂ :=
    Finset.sdiff_sdiff_eq_self (mixedUndomStep₁_subset G S₁ S₂)
  rwa [heq] at hres

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Mixed maximal-dominator lemma (Player 2)**: symmetric mirror. -/
theorem exists_mixedUndom_dominating₂ (G : TwoPlayerGame A B R) {S₁ : Finset A} {S₂ : Finset B}
    (h₁ : S₁.Nonempty) {b : B} (hb : b ∈ S₂) (hnot : b ∉ mixedUndomStep₂ G S₁ S₂) :
    IsMixedDom₂ G S₁ (mixedUndomStep₂ G S₁ S₂) b := by
  classical
  have hdom : IsMixedDom₂ G S₁ S₂ b := by
    by_contra h
    exact hnot ((mem_mixedUndomStep₂_iff G S₁ S₂ b).mpr ⟨hb, h⟩)
  let D := S₂ \ mixedUndomStep₂ G S₁ S₂
  have hdomD : ∀ d ∈ D, IsMixedDom₂ G S₁ S₂ d := by
    intro d hd
    rcases Finset.mem_sdiff.mp hd with ⟨hd2, hdnot⟩
    by_contra h
    exact hdnot ((mem_mixedUndomStep₂_iff G S₁ S₂ d).mpr ⟨hd2, h⟩)
  have hres := eliminate_set_mixedDom₂ G h₁ D.card S₂ D rfl Finset.sdiff_subset hdomD b hdom
  have heq : S₂ \ D = mixedUndomStep₂ G S₁ S₂ :=
    Finset.sdiff_sdiff_eq_self (mixedUndomStep₂_subset G S₁ S₂)
  rwa [heq] at hres

/-- Simultaneous `k`-round iterated elimination of strictly mixed-dominated strategies. -/
noncomputable def mixedIesdsSets (G : TwoPlayerGame A B R) : ℕ → Finset A × Finset B
  | 0 => (Finset.univ, Finset.univ)
  | k + 1 =>
    let p := mixedIesdsSets G k
    (mixedUndomStep₁ G p.1 p.2, mixedUndomStep₂ G p.1 p.2)

theorem mixedIesdsSets_nonempty (G : TwoPlayerGame A B R) (k : ℕ) :
    (mixedIesdsSets G k).1.Nonempty ∧ (mixedIesdsSets G k).2.Nonempty := by
  induction k with
  | zero => exact ⟨Finset.univ_nonempty, Finset.univ_nonempty⟩
  | succ k ih =>
    exact ⟨mixedUndomStep₁_nonempty G ih.1 ih.2, mixedUndomStep₂_nonempty G ih.1 ih.2⟩

omit [Nonempty A] [Nonempty B] [IsStrictOrderedRing R] in
theorem mixedIesdsSets_step_subset (G : TwoPlayerGame A B R) (k : ℕ) :
    (mixedIesdsSets G (k + 1)).1 ⊆ (mixedIesdsSets G k).1 ∧
    (mixedIesdsSets G (k + 1)).2 ⊆ (mixedIesdsSets G k).2 :=
  ⟨mixedUndomStep₁_subset G _ _, mixedUndomStep₂_subset G _ _⟩

/-- Every action eliminated by round `k` of mixed IESDS is strictly dominated against round-`k`
opponent survivors by a mixture supported entirely on round-`k` own survivors (Player 1). -/
theorem mixedIesdsSets_dominates_all₁ (G : TwoPlayerGame A B R) (k : ℕ) :
    ∀ a : A, a ∉ (mixedIesdsSets G k).1 →
      IsMixedDom₁ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2 a := by
  classical
  induction k with
  | zero =>
    intro a ha
    exact absurd (Finset.mem_univ a) ha
  | succ m ih =>
    set M₁ := (mixedIesdsSets G m).1
    set M₂ := (mixedIesdsSets G m).2
    set M₁' := mixedUndomStep₁ G M₁ M₂
    set M₂' := mixedUndomStep₂ G M₁ M₂
    have hneM₂ : M₂.Nonempty := (mixedIesdsSets_nonempty G m).2
    have hneM₂' : M₂'.Nonempty := (mixedIesdsSets_nonempty G (m + 1)).2
    have hsubM₂ : M₂' ⊆ M₂ := mixedUndomStep₂_subset G M₁ M₂
    intro a ha_not
    by_cases haM₁ : a ∈ M₁
    · obtain ⟨σ, hσ⟩ := exists_mixedUndom_dominating₁ G hneM₂ haM₁ ha_not
      exact ⟨σ, fun b hb => hσ b (hsubM₂ hb)⟩
    · obtain ⟨σ, hσ⟩ := ih a haM₁
      have hdom_a : IsMixedDom₁ G M₁ M₂' a := ⟨σ, fun b hb => hσ b (hsubM₂ hb)⟩
      let D := M₁ \ M₁'
      have hdomD : ∀ d ∈ D, IsMixedDom₁ G M₁ M₂' d := by
        intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨hdM₁, hdnot⟩
        have hdom_d : IsMixedDom₁ G M₁ M₂ d := by
          by_contra h
          exact hdnot ((mem_mixedUndomStep₁_iff G M₁ M₂ d).mpr ⟨hdM₁, h⟩)
        obtain ⟨τ, hτ⟩ := hdom_d
        exact ⟨τ, fun b hb => hτ b (hsubM₂ hb)⟩
      have hres := eliminate_set_mixedDom₁ G hneM₂' D.card M₁ D rfl Finset.sdiff_subset
        hdomD a hdom_a
      have heq : M₁ \ D = M₁' := Finset.sdiff_sdiff_eq_self (mixedUndomStep₁_subset G M₁ M₂)
      rwa [heq] at hres

/-- Symmetric Player-2 version of `mixedIesdsSets_dominates_all₁`. -/
theorem mixedIesdsSets_dominates_all₂ (G : TwoPlayerGame A B R) (k : ℕ) :
    ∀ b : B, b ∉ (mixedIesdsSets G k).2 →
      IsMixedDom₂ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2 b := by
  classical
  induction k with
  | zero =>
    intro b hb
    exact absurd (Finset.mem_univ b) hb
  | succ m ih =>
    set M₁ := (mixedIesdsSets G m).1
    set M₂ := (mixedIesdsSets G m).2
    set M₁' := mixedUndomStep₁ G M₁ M₂
    set M₂' := mixedUndomStep₂ G M₁ M₂
    have hneM₁ : M₁.Nonempty := (mixedIesdsSets_nonempty G m).1
    have hneM₁' : M₁'.Nonempty := (mixedIesdsSets_nonempty G (m + 1)).1
    have hsubM₁ : M₁' ⊆ M₁ := mixedUndomStep₁_subset G M₁ M₂
    intro b hb_not
    by_cases hbM₂ : b ∈ M₂
    · obtain ⟨τ, hτ⟩ := exists_mixedUndom_dominating₂ G hneM₁ hbM₂ hb_not
      exact ⟨τ, fun a ha => hτ a (hsubM₁ ha)⟩
    · obtain ⟨τ, hτ⟩ := ih b hbM₂
      have hdom_b : IsMixedDom₂ G M₁' M₂ b := ⟨τ, fun a ha => hτ a (hsubM₁ ha)⟩
      let D := M₂ \ M₂'
      have hdomD : ∀ d ∈ D, IsMixedDom₂ G M₁' M₂ d := by
        intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨hdM₂, hdnot⟩
        have hdom_d : IsMixedDom₂ G M₁ M₂ d := by
          by_contra h
          exact hdnot ((mem_mixedUndomStep₂_iff G M₁ M₂ d).mpr ⟨hdM₂, h⟩)
        obtain ⟨τ', hτ'⟩ := hdom_d
        exact ⟨τ', fun a ha => hτ' a (hsubM₁ ha)⟩
      have hres := eliminate_set_mixedDom₂ G hneM₁' D.card M₂ D rfl Finset.sdiff_subset
        hdomD b hdom_b
      have heq : M₂ \ D = M₂' := Finset.sdiff_sdiff_eq_self (mixedUndomStep₂_subset G M₁ M₂)
      rwa [heq] at hres

/-- Mixed IESDS refines pure IESDS at every round `k`. -/
theorem mixedIesdsSets_subset_iesdsSets (G : TwoPlayerGame A B R) (k : ℕ) :
    (mixedIesdsSets G k).1 ⊆ (iesdsSets G k).1 ∧
    (mixedIesdsSets G k).2 ⊆ (iesdsSets G k).2 := by
  classical
  induction k with
  | zero => exact ⟨Finset.Subset.refl _, Finset.Subset.refl _⟩
  | succ m ih =>
    rcases ih with ⟨hA, hB⟩
    constructor
    · intro a ha
      rw [mixedIesdsSets, mem_mixedUndomStep₁_iff] at ha
      rw [iesdsSets, mem_undomStep₁_iff]
      refine ⟨hA ha.1, ?_⟩
      rintro ⟨a', _, hlt⟩
      by_cases ha'm : a' ∈ (mixedIesdsSets G m).1
      · exact ha.2 ⟨FinDist.dirac a' ha'm, fun b hb => by
          simpa [eu₁_dirac] using hlt b (hB hb)⟩
      · obtain ⟨σ, hσ⟩ := mixedIesdsSets_dominates_all₁ G m a' ha'm
        exact ha.2 ⟨σ, fun b hb => lt_trans (hlt b (hB hb)) (hσ b hb)⟩
    · intro b hb
      rw [mixedIesdsSets, mem_mixedUndomStep₂_iff] at hb
      rw [iesdsSets, mem_undomStep₂_iff]
      refine ⟨hB hb.1, ?_⟩
      rintro ⟨b', _, hlt⟩
      by_cases hb'm : b' ∈ (mixedIesdsSets G m).2
      · exact hb.2 ⟨FinDist.dirac b' hb'm, fun a ha => by
          simpa [eu₂_dirac] using hlt a (hA ha)⟩
      · obtain ⟨τ, hτ⟩ := mixedIesdsSets_dominates_all₂ G m b' hb'm
        exact hb.2 ⟨τ, fun a ha => lt_trans (hlt a (hA ha)) (hτ a ha)⟩

omit [Nonempty A] [Nonempty B] [IsStrictOrderedRing R] in
theorem mixedIesdsSets_eq_of_eq_succ (G : TwoPlayerGame A B R) {k : ℕ}
    (h : mixedIesdsSets G (k + 1) = mixedIesdsSets G k) :
    ∀ m, k ≤ m → mixedIesdsSets G m = mixedIesdsSets G k := by
  intro m hm
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero hm
    subst hk; rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · have hn := ih hkn
      change (mixedUndomStep₁ G (mixedIesdsSets G n).1 (mixedIesdsSets G n).2,
              mixedUndomStep₂ G (mixedIesdsSets G n).1 (mixedIesdsSets G n).2) =
        mixedIesdsSets G k
      rw [hn]
      exact h
    · have hkeq : k = n + 1 := by omega
      rw [hkeq]

omit [Nonempty A] [Nonempty B] [IsStrictOrderedRing R] in
private theorem mixedIesdsSets_card_lt_of_ne (G : TwoPlayerGame A B R) {k : ℕ}
    (hne : mixedIesdsSets G (k + 1) ≠ mixedIesdsSets G k) :
    (mixedIesdsSets G (k + 1)).1.card + (mixedIesdsSets G (k + 1)).2.card <
      (mixedIesdsSets G k).1.card + (mixedIesdsSets G k).2.card := by
  have ⟨hsub₁, hsub₂⟩ := mixedIesdsSets_step_subset G k
  have hle₁ := Finset.card_le_card hsub₁
  have hle₂ := Finset.card_le_card hsub₂
  by_contra hnot
  have hs₁ : (mixedIesdsSets G (k + 1)).1 = (mixedIesdsSets G k).1 :=
    Finset.eq_of_subset_of_card_le hsub₁ (by omega)
  have hs₂ : (mixedIesdsSets G (k + 1)).2 = (mixedIesdsSets G k).2 :=
    Finset.eq_of_subset_of_card_le hsub₂ (by omega)
  exact hne (Prod.ext hs₁ hs₂)

omit [Nonempty A] [Nonempty B] [IsStrictOrderedRing R] in
/-- Simultaneous mixed IESDS stabilizes within `Fintype.card A + Fintype.card B` rounds. -/
theorem mixedIesdsSets_stabilize (G : TwoPlayerGame A B R) :
    mixedIesdsSets G (Fintype.card A + Fintype.card B + 1) =
      mixedIesdsSets G (Fintype.card A + Fintype.card B) := by
  by_contra hne
  have hstrict : ∀ j ≤ Fintype.card A + Fintype.card B,
      mixedIesdsSets G (j + 1) ≠ mixedIesdsSets G j := by
    intro j hj heq
    have h1 := mixedIesdsSets_eq_of_eq_succ G heq (Fintype.card A + Fintype.card B + 1) (by omega)
    have h2 := mixedIesdsSets_eq_of_eq_succ G heq (Fintype.card A + Fintype.card B) hj
    exact hne (by rw [h1, h2])
  have hdrop : ∀ n ≤ Fintype.card A + Fintype.card B + 1,
      (mixedIesdsSets G n).1.card + (mixedIesdsSets G n).2.card + n ≤
        Fintype.card A + Fintype.card B := by
    intro n hn
    induction n with
    | zero => simp [mixedIesdsSets]
    | succ m ih =>
      have hm := ih (by omega)
      have hlt := mixedIesdsSets_card_lt_of_ne G (hstrict m (by omega))
      omega
  have hbad := hdrop (Fintype.card A + Fintype.card B + 1) le_rfl
  omega

/-- The **mixed IESDS fixed point** of `G`. -/
noncomputable def mixedIesdsFix (G : TwoPlayerGame A B R) : Finset A × Finset B :=
  mixedIesdsSets G (Fintype.card A + Fintype.card B)

omit [Nonempty A] [Nonempty B] [IsStrictOrderedRing R] in
theorem mixedIesdsSets_eq_mixedIesdsFix_of_ge (G : TwoPlayerGame A B R) {m : ℕ}
    (hm : Fintype.card A + Fintype.card B ≤ m) :
    mixedIesdsSets G m = mixedIesdsFix G :=
  mixedIesdsSets_eq_of_eq_succ G (mixedIesdsSets_stabilize G) m hm

/-- Player 1's pure maximin over round-`k` mixed-IESDS surviving actions. -/
noncomputable def mixedIesdsSec₁ (G : TwoPlayerGame A B R) (k : ℕ) : R :=
  let s := mixedIesdsSets G k
  have h := mixedIesdsSets_nonempty G k
  s.1.sup' h.1 fun a => s.2.inf' h.2 fun b => G.u₁ a b

/-- Player 2's pure maximin over round-`k` mixed-IESDS surviving actions. -/
noncomputable def mixedIesdsSec₂ (G : TwoPlayerGame A B R) (k : ℕ) : R :=
  let s := mixedIesdsSets G k
  have h := mixedIesdsSets_nonempty G k
  s.2.sup' h.2 fun b => s.1.inf' h.1 fun a => G.u₂ a b

/-- Universal feasibility of mixed-IESDS floors (`mixedIesdsSec₁ + mixedIesdsSec₂ ≤ maxSurplus`). -/
theorem mixedIesdsSec_add_le_maxSurplus (G : TwoPlayerGame A B R) (k : ℕ) :
    mixedIesdsSec₁ G k + mixedIesdsSec₂ G k ≤ maxSurplus G := by
  have h := mixedIesdsSets_nonempty G k
  set S₁ := (mixedIesdsSets G k).1
  set S₂ := (mixedIesdsSets G k).2
  obtain ⟨aStar, haStar, h1⟩ :=
    Finset.exists_mem_eq_sup' h.1 (fun a => S₂.inf' h.2 fun b => G.u₁ a b)
  obtain ⟨bStar, hbStar, h2⟩ :=
    Finset.exists_mem_eq_sup' h.2 (fun b => S₁.inf' h.1 fun a => G.u₂ a b)
  have hle1 : mixedIesdsSec₁ G k ≤ G.u₁ aStar bStar := by
    change S₁.sup' h.1 (fun a => S₂.inf' h.2 fun b => G.u₁ a b) ≤ G.u₁ aStar bStar
    rw [h1]
    exact Finset.inf'_le (fun b => G.u₁ aStar b) hbStar
  have hle2 : mixedIesdsSec₂ G k ≤ G.u₂ aStar bStar := by
    change S₂.sup' h.2 (fun b => S₁.inf' h.1 fun a => G.u₂ a b) ≤ G.u₂ aStar bStar
    rw [h2]
    exact Finset.inf'_le (fun a => G.u₂ a bStar) haStar
  have hleM : G.u₁ aStar bStar + G.u₂ aStar bStar ≤ maxSurplus G :=
    le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (aStar, bStar)
  linarith

/-- Player 1's mixed-IESDS fixed-point security floor. -/
noncomputable def mixedIesdsFixSec₁ (G : TwoPlayerGame A B R) : R :=
  mixedIesdsSec₁ G (Fintype.card A + Fintype.card B)

/-- Player 2's mixed-IESDS fixed-point security floor. -/
noncomputable def mixedIesdsFixSec₂ (G : TwoPlayerGame A B R) : R :=
  mixedIesdsSec₂ G (Fintype.card A + Fintype.card B)

/-- Mixed-IESDS fixed-point security as a `ContinuationFloor`. -/
noncomputable def mixedIesdsFixFloor : ContinuationFloor A B R where
  val₁ := mixedIesdsFixSec₁
  val₂ := mixedIesdsFixSec₂
  add_le_maxSurplus G := mixedIesdsSec_add_le_maxSurplus G (Fintype.card A + Fintype.card B)

/-- Mixed-IESDS fixed-point security as a `FloorFamily`. -/
noncomputable def mixedIesdsFixFamily : FloorFamily R where
  floor _ _ := mixedIesdsFixFloor

theorem mixedIesdsFixSec₁_null :
    mixedIesdsFixSec₁ (TwoPlayerGame.null : TwoPlayerGame A B R) = 0 := by
  unfold mixedIesdsFixSec₁ mixedIesdsSec₁
  simp [TwoPlayerGame.null]

theorem mixedIesdsFixSec₂_null :
    mixedIesdsFixSec₂ (TwoPlayerGame.null : TwoPlayerGame A B R) = 0 := by
  unfold mixedIesdsFixSec₂ mixedIesdsSec₂
  simp [TwoPlayerGame.null]

/-! ### §3 Exact Mixed-Dominance Leaf Invariance -/

/-- **Inductive sandwich for adding a mixture-dominated action (Player 1)**:
When `none` is strictly dominated across all `b : B` by *any* finite mixed strategy `σ₀` on `G`,
for every round `k ≥ 1` the surviving sets of `addAction₁ G p₁ p₂` are sandwiched between rounds
`k` and `k - 1` of `G` — regardless of `p₂ b`. -/
theorem mixedIesdsSets_addAction₁_sandwich [DecidableEq A] (G : TwoPlayerGame A B R)
    (p₁ p₂ : B → R) (hdom : ∃ σ₀ : FinDist A R Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b) :
    ∀ k : ℕ,
      (mixedIesdsSets G (k + 1)).1.image some ⊆
        (mixedIesdsSets (addAction₁ G p₁ p₂) (k + 1)).1 ∧
      (mixedIesdsSets (addAction₁ G p₁ p₂) (k + 1)).1 ⊆
        (mixedIesdsSets G k).1.image some ∧
      (mixedIesdsSets G (k + 1)).2 ⊆
        (mixedIesdsSets (addAction₁ G p₁ p₂) (k + 1)).2 ∧
      (mixedIesdsSets (addAction₁ G p₁ p₂) (k + 1)).2 ⊆
        (mixedIesdsSets G k).2 := by
  let G' := addAction₁ G p₁ p₂
  intro k
  induction k with
  | zero =>
    obtain ⟨σ₀, hσ₀⟩ := hdom
    have hsub_erase : (Finset.univ : Finset A).image some ⊆
        (Finset.univ : Finset (Option A)).erase none := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, _, rfl⟩
      exact Finset.mem_erase.mpr ⟨Option.some_ne_none a, Finset.mem_univ _⟩
    have herase_sub : (Finset.univ : Finset (Option A)).erase none ⊆
        (Finset.univ : Finset A).image some := by
      intro x hx
      cases x with
      | none => exact absurd rfl (Finset.mem_erase.mp hx).1
      | some a => exact Finset.mem_image_of_mem some (Finset.mem_univ a)
    let τ₀ : FinDist (Option A) R ((Finset.univ : Finset (Option A)).erase none) :=
      σ₀.mapSome.mono hsub_erase
    have hτ₀ : ∀ b ∈ (Finset.univ : Finset B), G'.u₁ none b < eu₁ G' τ₀ b := by
      intro b _
      change p₁ b < eu₁ G' (σ₀.mapSome.mono hsub_erase) b
      rw [eu₁_mono, eu₁_mapSome]
      exact hσ₀ b
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [mixedIesdsSets, mem_mixedUndomStep₁_iff] at ha ⊢
      dsimp only [mixedIesdsSets] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨σ', hlt⟩
      obtain ⟨σ'', hσ''⟩ := substitute_mixedDom₁ G' (Finset.mem_univ (none : Option A)) τ₀
        (fun b hb => (hτ₀ b hb).le) σ'
      refine ha.2 ⟨σ''.unmapSome herase_sub, fun b hb => ?_⟩
      rw [eu₁_unmapSome G p₁ p₂ herase_sub σ'' b]
      exact lt_of_lt_of_le (hlt b hb) (hσ'' b hb)
    · intro x hx
      rw [mixedIesdsSets, mem_mixedUndomStep₁_iff] at hx
      dsimp only [mixedIesdsSets] at hx
      cases x with
      | some a => exact Finset.mem_image_of_mem some (Finset.mem_univ a)
      | none =>
        exact absurd ⟨σ₀.mapSome.mono (Finset.subset_univ _), fun b _ => by
          rw [eu₁_mono, eu₁_mapSome]; exact hσ₀ b⟩ hx.2
    · intro b hb
      rw [mixedIesdsSets, mem_mixedUndomStep₂_iff] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨τ, hlt⟩
      exact hb.2 ⟨τ, fun a _ => hlt (some a) (Finset.mem_univ _)⟩
    · intro b _
      exact Finset.mem_univ b
  | succ k ih =>
    rcases ih with ⟨hA_lo, hA_hi, hB_lo, hB_hi⟩
    set A_prev := (mixedIesdsSets G k).1
    set B_prev := (mixedIesdsSets G k).2
    set A_cur := (mixedIesdsSets G (k + 1)).1
    set B_cur := (mixedIesdsSets G (k + 1)).2
    set A'_cur := (mixedIesdsSets G' (k + 1)).1
    set B'_cur := (mixedIesdsSets G' (k + 1)).2
    have hneA_prev : A_prev.Nonempty := (mixedIesdsSets_nonempty G k).1
    have hneB_prev : B_prev.Nonempty := (mixedIesdsSets_nonempty G k).2
    have hneA_cur : A_cur.Nonempty := (mixedIesdsSets_nonempty G (k + 1)).1
    have hneB_cur : B_cur.Nonempty := (mixedIesdsSets_nonempty G (k + 1)).2
    have hsubB_step : B_cur ⊆ B_prev := (mixedIesdsSets_step_subset G k).2
    have hsubA_step : A_cur ⊆ A_prev := (mixedIesdsSets_step_subset G k).1
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `A_{k+2}.image some ⊆ A'_{k+2}`
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rw [mixedIesdsSets, mem_mixedUndomStep₁_iff] at ha ⊢
      refine ⟨hA_lo (Finset.mem_image_of_mem some ha.1), ?_⟩
      rintro ⟨σ', hlt⟩
      have hdom_a : IsMixedDom₁ G A_prev B_cur a := by
        refine ⟨σ'.unmapSome hA_hi, fun b hb => ?_⟩
        rw [eu₁_unmapSome G p₁ p₂ hA_hi σ' b]
        exact hlt b (hB_lo hb)
      let D := A_prev \ A_cur
      have hdomD : ∀ d ∈ D, IsMixedDom₁ G A_prev B_cur d := by
        intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨hdP, hdnot⟩
        have hdom_d : IsMixedDom₁ G A_prev B_prev d := by
          by_contra h
          exact hdnot ((mem_mixedUndomStep₁_iff G A_prev B_prev d).mpr ⟨hdP, h⟩)
        obtain ⟨τ, hτ⟩ := hdom_d
        exact ⟨τ, fun b hb => hτ b (hsubB_step hb)⟩
      have hres := eliminate_set_mixedDom₁ G hneB_cur D.card A_prev D rfl Finset.sdiff_subset
        hdomD a hdom_a
      have heq : A_prev \ D = A_cur := Finset.sdiff_sdiff_eq_self hsubA_step
      rw [heq] at hres
      exact ha.2 hres
    · -- `A'_{k+2} ⊆ A_{k+1}.image some`
      intro x hx
      rw [mixedIesdsSets, mem_mixedUndomStep₁_iff] at hx
      rcases Finset.mem_image.mp (hA_hi hx.1) with ⟨a, ha_prev, rfl⟩
      by_contra hnot
      have ha_not : a ∉ A_cur := fun ha => hnot (Finset.mem_image_of_mem some ha)
      have hdom_a : IsMixedDom₁ G A_cur B_prev a :=
        exists_mixedUndom_dominating₁ G hneB_prev ha_prev ha_not
      obtain ⟨σStar, hσStar⟩ := hdom_a
      refine hx.2 ⟨σStar.mapSome.mono hA_lo, fun b hb => ?_⟩
      rw [eu₁_mono, eu₁_mapSome]
      exact hσStar b (hB_hi hb)
    · -- `B_{k+2} ⊆ B'_{k+2}`
      classical
      intro b hb
      rw [mixedIesdsSets, mem_mixedUndomStep₂_iff] at hb ⊢
      refine ⟨hB_lo hb.1, ?_⟩
      rintro ⟨τ', hlt⟩
      have hdom_b : IsMixedDom₂ G A_cur B_prev b :=
        ⟨τ'.mono hB_hi, fun a ha => by
          rw [eu₂_mono]
          exact hlt (some a) (hA_lo (Finset.mem_image_of_mem some ha))⟩
      let D := B_prev \ B_cur
      have hdomD : ∀ d ∈ D, IsMixedDom₂ G A_cur B_prev d := by
        intro d hd
        rcases Finset.mem_sdiff.mp hd with ⟨hdP, hdnot⟩
        have hdom_d : IsMixedDom₂ G A_prev B_prev d := by
          by_contra h
          exact hdnot ((mem_mixedUndomStep₂_iff G A_prev B_prev d).mpr ⟨hdP, h⟩)
        obtain ⟨τ, hτ⟩ := hdom_d
        exact ⟨τ, fun a ha => hτ a (hsubA_step ha)⟩
      have hres := eliminate_set_mixedDom₂ G hneA_cur D.card B_prev D rfl Finset.sdiff_subset
        hdomD b hdom_b
      have heq : B_prev \ D = B_cur := Finset.sdiff_sdiff_eq_self hsubB_step
      rw [heq] at hres
      exact hb.2 hres
    · -- `B'_{k+2} ⊆ B_{k+1}`
      intro b hb
      rw [mixedIesdsSets, mem_mixedUndomStep₂_iff] at hb
      by_contra hb_not
      have hdom_b : IsMixedDom₂ G A_prev B_cur b :=
        exists_mixedUndom_dominating₂ G hneA_prev (hB_hi hb.1) hb_not
      obtain ⟨τStar, hτStar⟩ := hdom_b
      refine hb.2 ⟨τStar.mono hB_lo, fun x hx => ?_⟩
      rcases Finset.mem_image.mp (hA_hi hx) with ⟨a, ha_prev, rfl⟩
      rw [eu₂_mono]
      exact hτStar a ha_prev

/-- **Exact mixed-IESDS fixed-point set invariance under adding a mixture-dominated action**. -/
theorem mixedIesdsFix_addAction₁_mixedDom [DecidableEq A] (G : TwoPlayerGame A B R)
    (p₁ p₂ : B → R) (hdom : ∃ σ₀ : FinDist A R Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b) :
    (mixedIesdsFix (addAction₁ G p₁ p₂)).1 = (mixedIesdsFix G).1.image some ∧
    (mixedIesdsFix (addAction₁ G p₁ p₂)).2 = (mixedIesdsFix G).2 := by
  let k := Fintype.card A + Fintype.card B
  have hsand := mixedIesdsSets_addAction₁_sandwich G p₁ p₂ hdom k
  have hcard : Fintype.card (Option A) + Fintype.card B = k + 1 := by
    simp [k]; omega
  have hG_eq : mixedIesdsSets G (k + 1) = mixedIesdsFix G :=
    mixedIesdsSets_eq_mixedIesdsFix_of_ge G (by omega)
  have hG'_eq : mixedIesdsSets (addAction₁ G p₁ p₂) (k + 1) =
      mixedIesdsFix (addAction₁ G p₁ p₂) := by
    unfold mixedIesdsFix
    rw [hcard]
  rcases hsand with ⟨hA_lo, hA_hi, hB_lo, hB_hi⟩
  rw [hG_eq, hG'_eq] at hA_lo hB_lo
  rw [hG'_eq] at hA_hi hB_hi
  exact ⟨Finset.Subset.antisymm hA_hi hA_lo, Finset.Subset.antisymm hB_hi hB_lo⟩

/-- **Exact leaf-level mixed-dominance invariance (`mixedIesdsFixFloor`, Player 1)**:
Adding *any* action strictly dominated by a finite mixed strategy — even a conditional hedged
threat with arbitrary collateral harm `p₂ b` — leaves **both** `mixedIesdsFixSec₁` and
`mixedIesdsFixSec₂` identically unchanged! -/
theorem mixedIesdsFixFloor_addAction₁_mixedDom (G : TwoPlayerGame A B R) (p₁ p₂ : B → R)
    (hdom : ∃ σ₀ : FinDist A R Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b) :
    mixedIesdsFixSec₁ (addAction₁ G p₁ p₂) = mixedIesdsFixSec₁ G ∧
    mixedIesdsFixSec₂ (addAction₁ G p₁ p₂) = mixedIesdsFixSec₂ G := by
  classical
  obtain ⟨hA, hB⟩ := mixedIesdsFix_addAction₁_mixedDom G p₁ p₂ hdom
  let G' := addAction₁ G p₁ p₂
  have hneA : (mixedIesdsFix G).1.Nonempty := (mixedIesdsSets_nonempty G _).1
  have hneB : (mixedIesdsFix G).2.Nonempty := (mixedIesdsSets_nonempty G _).2
  have hneA' : (mixedIesdsFix G').1.Nonempty := (mixedIesdsSets_nonempty G' _).1
  have hneB' : (mixedIesdsFix G').2.Nonempty := (mixedIesdsSets_nonempty G' _).2
  constructor
  · unfold mixedIesdsFixSec₁ mixedIesdsSec₁
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x hx => ?_
      rcases Finset.mem_image.mp (hA ▸ hx) with ⟨a, ha, rfl⟩
      have hinf : (mixedIesdsFix G').2.inf' hneB' (fun b => G'.u₁ (some a) b) ≤
          (mixedIesdsFix G).2.inf' hneB (fun b => G.u₁ a b) :=
        Finset.le_inf' hneB _ fun b hb =>
          Finset.inf'_le (fun b => G'.u₁ (some a) b) (hB.symm ▸ hb)
      exact le_trans hinf (Finset.le_sup'
        (fun a => (mixedIesdsFix G).2.inf' hneB fun b => G.u₁ a b) ha)
    · refine Finset.sup'_le _ _ fun a ha => ?_
      have ha' : some a ∈ (mixedIesdsFix G').1 := hA.symm ▸ Finset.mem_image_of_mem some ha
      have hinf : (mixedIesdsFix G).2.inf' hneB (fun b => G.u₁ a b) ≤
          (mixedIesdsFix G').2.inf' hneB' (fun b => G'.u₁ (some a) b) :=
        Finset.le_inf' hneB' _ fun b hb => Finset.inf'_le (fun b => G.u₁ a b) (hB ▸ hb)
      exact le_trans hinf (Finset.le_sup'
        (fun x => (mixedIesdsFix G').2.inf' hneB' fun b => G'.u₁ x b) ha')
  · unfold mixedIesdsFixSec₂ mixedIesdsSec₂
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b hb => ?_
      have hbG : b ∈ (mixedIesdsFix G).2 := hB ▸ hb
      have hinf : (mixedIesdsFix G').1.inf' hneA' (fun x => G'.u₂ x b) ≤
          (mixedIesdsFix G).1.inf' hneA (fun a => G.u₂ a b) :=
        Finset.le_inf' hneA _ fun a ha =>
          Finset.inf'_le (fun x => G'.u₂ x b) (hA.symm ▸ Finset.mem_image_of_mem some ha)
      exact le_trans hinf (Finset.le_sup'
        (fun b => (mixedIesdsFix G).1.inf' hneA fun a => G.u₂ a b) hbG)
    · refine Finset.sup'_le _ _ fun b hb => ?_
      have hb' : b ∈ (mixedIesdsFix G').2 := hB.symm ▸ hb
      have hinf : (mixedIesdsFix G).1.inf' hneA (fun a => G.u₂ a b) ≤
          (mixedIesdsFix G').1.inf' hneA' (fun x => G'.u₂ x b) :=
        Finset.le_inf' hneA' _ fun x hx => by
          rcases Finset.mem_image.mp (hA ▸ hx) with ⟨a, ha, rfl⟩
          exact Finset.inf'_le (fun a => G.u₂ a b) ha
      exact le_trans hinf (Finset.le_sup'
        (fun b => (mixedIesdsFix G').1.inf' hneA' fun x => G'.u₂ x b) hb')

/-- If the added mixture-dominated action also creates no new surplus, then `maxSurplus` and the
entire `mixedIesdsFixFloor` split outcome are invariant. -/
theorem mixedIesdsFixFloor_addAction₁_nonSurplus_invariant (G : TwoPlayerGame A B R)
    (p₁ p₂ : B → R)
    (hdom : ∃ σ₀ : FinDist A R Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b)
    (hsurp : ∀ b : B, p₁ b + p₂ b ≤ maxSurplus G) :
    maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G ∧
    (PreContact.trivial (addAction₁ G p₁ p₂)).splitOutcomeF mixedIesdsFixFloor () () =
      (PreContact.trivial G).splitOutcomeF mixedIesdsFixFloor () () := by
  have hM : maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨x, b⟩ => ?_
      cases x with
      | some a => exact le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)
      | none => exact hsurp b
    · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
      exact le_finMax
        (fun p : Option A × B =>
          (addAction₁ G p₁ p₂).u₁ p.1 p.2 + (addAction₁ G p₁ p₂).u₂ p.1 p.2) (some a, b)
  obtain ⟨h1, h2⟩ := mixedIesdsFixFloor_addAction₁_mixedDom G p₁ p₂ hdom
  refine ⟨hM, ?_⟩
  rw [splitOutcomeF_trivial, splitOutcomeF_trivial]
  change (mixedIesdsFixSec₁ _ + (maxSurplus _ - mixedIesdsFixSec₁ _ - mixedIesdsFixSec₂ _) / 2,
          mixedIesdsFixSec₂ _ + (maxSurplus _ - mixedIesdsFixSec₁ _ - mixedIesdsFixSec₂ _) / 2) =
         (mixedIesdsFixSec₁ G + (maxSurplus G - mixedIesdsFixSec₁ G - mixedIesdsFixSec₂ G) / 2,
          mixedIesdsFixSec₂ G + (maxSurplus G - mixedIesdsFixSec₁ G - mixedIesdsFixSec₂ G) / 2)
  rw [hM, h1, h2]

/-! ### §4 Sharp 3×2 Hedged-Threat Separation & Pure-vs-Mixed Security Nuance -/

/-- Constant-sum 2×2 matching-pennies base game (`v` to P1 on match, `v` to P2 on mismatch). -/
def matchingBase (v : R) : TwoPlayerGame Bool Bool R where
  u₁ a b := if a = b then v else 0
  u₂ a b := if a = b then 0 else v

/-- **3×2 Hedged-Threat Game**: adds a third action `none` for Player 1 paying `(h, -d)` on both
columns (`0 < h < v / 2`, `0 < d`). Purely undominated, yet strictly dominated by the 50/50
mixture of `some true` and `some false`! -/
def hedgedThreatGame (v h d : R) : TwoPlayerGame (Option Bool) Bool R :=
  addAction₁ (matchingBase v) (fun _ => h) (fun _ => -d)

/-- Uniform 50/50 mixed strategy over `Bool`. -/
def halfBoolDist : FinDist Bool R Finset.univ where
  w _ := (1 : R) / 2
  nonneg _ := by norm_num
  support_subset _ h := absurd (Finset.mem_univ _) h
  sum_eq_one := by
    rw [Fintype.sum_bool]
    ring

theorem eu₁_matchingBase_half (v : R) (b : Bool) :
    eu₁ (matchingBase v) (halfBoolDist : FinDist Bool R Finset.univ) b = v / 2 := by
  unfold eu₁ halfBoolDist matchingBase
  rw [Fintype.sum_bool]
  cases b <;> simp <;> ring

omit [IsStrictOrderedRing R] in
theorem matchingBase_maxSurplus (v : R) :
    maxSurplus (matchingBase v) = v := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun ⟨a, b⟩ => ?_
    cases a <;> cases b <;> simp [matchingBase]
  · exact le_trans (by simp [matchingBase])
      (le_finMax (fun p : Bool × Bool =>
        (matchingBase v).u₁ p.1 p.2 + (matchingBase v).u₂ p.1 p.2) (true, true))

theorem matchingBase_mixedIesdsSets_eq_univ (v : R) (hv : 0 < v) (k : ℕ) :
    mixedIesdsSets (matchingBase v) k = (Finset.univ, Finset.univ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (mixedUndomStep₁ (matchingBase v) (mixedIesdsSets (matchingBase v) m).1
              (mixedIesdsSets (matchingBase v) m).2,
            mixedUndomStep₂ (matchingBase v) (mixedIesdsSets (matchingBase v) m).1
              (mixedIesdsSets (matchingBase v) m).2) = (Finset.univ, Finset.univ)
    rw [ih]
    refine Prod.ext ?_ ?_
    · ext a
      rw [mem_mixedUndomStep₁_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨σ, hlt⟩
      have hle : eu₁ (matchingBase v) σ a ≤ v :=
        eu₁_le_of_le (matchingBase v) σ a v fun a' _ => by
          cases a <;> cases a' <;> simp [matchingBase] <;> linarith
      have h := hlt a (Finset.mem_univ a)
      have hv_eq : (matchingBase v).u₁ a a = v := by simp [matchingBase]
      rw [hv_eq] at h
      linarith
    · ext b
      rw [mem_mixedUndomStep₂_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨τ, hlt⟩
      have hle : eu₂ (matchingBase v) (!b) τ ≤ v :=
        eu₂_le_of_le (matchingBase v) (!b) τ v fun b' _ => by
          cases b <;> cases b' <;> simp [matchingBase] <;> linarith
      have h := hlt (!b) (Finset.mem_univ (!b))
      have hv_eq : (matchingBase v).u₂ (!b) b = v := by cases b <;> simp [matchingBase]
      rw [hv_eq] at h
      linarith

theorem matchingBase_mixedIesdsFix (v : R) (hv : 0 < v) :
    mixedIesdsFixSec₁ (matchingBase v) = 0 ∧
    mixedIesdsFixSec₂ (matchingBase v) = 0 ∧
    (PreContact.trivial (matchingBase v)).splitOutcomeF mixedIesdsFixFloor () () =
      (v / 2, v / 2) := by
  let N := Fintype.card Bool + Fintype.card Bool
  have hfix : mixedIesdsSets (matchingBase v) N = (Finset.univ, Finset.univ) :=
    matchingBase_mixedIesdsSets_eq_univ v hv N
  have h1 : mixedIesdsFixSec₁ (matchingBase v) = 0 := by
    unfold mixedIesdsFixSec₁ mixedIesdsSec₁
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun a _ => ?_
      have hmem : (!a) ∈ (mixedIesdsSets (matchingBase v) N).2 := by
        rw [hfix]; exact Finset.mem_univ _
      have hle : (mixedIesdsSets (matchingBase v) N).2.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).2 (fun b => (matchingBase v).u₁ a b) ≤
          (matchingBase v).u₁ a (!a) :=
        Finset.inf'_le (fun b => (matchingBase v).u₁ a b) hmem
      refine le_trans hle ?_
      cases a <;> simp [matchingBase]
    · have hmem : true ∈ (mixedIesdsSets (matchingBase v) N).1 := by
        rw [hfix]; exact Finset.mem_univ _
      have hinf : (0 : R) ≤ (mixedIesdsSets (matchingBase v) N).2.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).2 (fun b => (matchingBase v).u₁ true b) := by
        refine Finset.le_inf' _ _ fun b _ => ?_
        cases b <;> simp [matchingBase]; linarith
      exact le_trans hinf (Finset.le_sup'
        (fun a => (mixedIesdsSets (matchingBase v) N).2.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).2 fun b => (matchingBase v).u₁ a b) hmem)
  have h2 : mixedIesdsFixSec₂ (matchingBase v) = 0 := by
    unfold mixedIesdsFixSec₂ mixedIesdsSec₂
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ => ?_
      have hmem : b ∈ (mixedIesdsSets (matchingBase v) N).1 := by
        rw [hfix]; exact Finset.mem_univ _
      have hle : (mixedIesdsSets (matchingBase v) N).1.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).1 (fun a => (matchingBase v).u₂ a b) ≤
          (matchingBase v).u₂ b b :=
        Finset.inf'_le (fun a => (matchingBase v).u₂ a b) hmem
      refine le_trans hle ?_
      cases b <;> simp [matchingBase]
    · have hmem : true ∈ (mixedIesdsSets (matchingBase v) N).2 := by
        rw [hfix]; exact Finset.mem_univ _
      have hinf : (0 : R) ≤ (mixedIesdsSets (matchingBase v) N).1.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).1 (fun a => (matchingBase v).u₂ a true) := by
        refine Finset.le_inf' _ _ fun a _ => ?_
        cases a <;> simp [matchingBase]; linarith
      exact le_trans hinf (Finset.le_sup'
        (fun b => (mixedIesdsSets (matchingBase v) N).1.inf'
          (mixedIesdsSets_nonempty (matchingBase v) N).1 fun a => (matchingBase v).u₂ a b) hmem)
  refine ⟨h1, h2, ?_⟩
  rw [splitOutcomeF_trivial]
  dsimp only [mixedIesdsFixFloor]
  rw [matchingBase_maxSurplus, h1, h2]
  ext <;> ring

/-- Pure IESDS deletes no actions in `hedgedThreatGame v h d` at any round `k`. -/
theorem hedgedThreatGame_pure_iesdsSets (v h d : R) (hh : 0 < h) (hhv : 2 * h < v) (k : ℕ) :
    iesdsSets (hedgedThreatGame v h d) k = (Finset.univ, Finset.univ) := by
  let G := hedgedThreatGame v h d
  induction k with
  | zero => rfl
  | succ m ih =>
    change (undomStep₁ G (iesdsSets G m).1 (iesdsSets G m).2,
            undomStep₂ G (iesdsSets G m).1 (iesdsSets G m).2) = (Finset.univ, Finset.univ)
    rw [ih]
    refine Prod.ext ?_ ?_
    · ext x
      rw [mem_undomStep₁_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨x', hlt⟩
      cases x with
      | some a =>
        have hlt' := hlt a
        cases a <;> cases x' with
        | none => simp [G, hedgedThreatGame, addAction₁, matchingBase] at hlt'; linarith
        | some a' =>
          cases a' <;> simp [G, hedgedThreatGame, addAction₁, matchingBase] at hlt'; linarith
      | none =>
        cases x' with
        | none => exact lt_irrefl _ (hlt true trivial)
        | some a' =>
          have hlt' := hlt (!a') trivial
          cases a' <;> simp [G, hedgedThreatGame, addAction₁, matchingBase] at hlt' <;> linarith
    · ext b
      rw [mem_undomStep₂_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨b', hlt⟩
      have hlt' := hlt (some (!b))
      cases b <;> cases b' <;>
        simp [G, hedgedThreatGame, addAction₁, matchingBase] at hlt' <;> linarith

/-- **Pure IESDS fails on the 3×2 hedged threat**: no pure action strictly dominates `none`
(`h > 0`), so pure `iesdsFix` deletes nothing, yielding `iesdsFixSec₁ = h`, `iesdsFixSec₂ = -d`,
and allowing Player 1 to extort `d / 2`! -/
theorem hedgedThreatGame_pure_iesdsFix (v h d : R)
    (hh : 0 < h) (hhv : 2 * h < v) (hd : 0 < d) :
    iesdsFixSec₁ (hedgedThreatGame v h d) = h ∧
    iesdsFixSec₂ (hedgedThreatGame v h d) = -d ∧
    (PreContact.trivial (hedgedThreatGame v h d)).splitOutcomeF iesdsFixFloor () () =
      ((v + h + d) / 2, (v - h - d) / 2) := by
  let G := hedgedThreatGame v h d
  let N := Fintype.card (Option Bool) + Fintype.card Bool
  have hfix : iesdsSets G N = (Finset.univ, Finset.univ) :=
    hedgedThreatGame_pure_iesdsSets v h d hh hhv N
  have h1 : iesdsFixSec₁ G = h := by
    unfold iesdsFixSec₁ iesdsSec₁
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun x _ => ?_
      cases x with
      | none =>
        have hmem : true ∈ (iesdsSets G N).2 := by rw [hfix]; exact Finset.mem_univ _
        have hle : (iesdsSets G N).2.inf' (iesdsSets_nonempty G N).2 (fun b => G.u₁ none b) ≤
            G.u₁ none true := Finset.inf'_le (fun b => G.u₁ none b) hmem
        exact le_trans hle (by simp [G, hedgedThreatGame, addAction₁])
      | some a =>
        have hmem : (!a) ∈ (iesdsSets G N).2 := by rw [hfix]; exact Finset.mem_univ _
        have hle : (iesdsSets G N).2.inf' (iesdsSets_nonempty G N).2 (fun b => G.u₁ (some a) b) ≤
            G.u₁ (some a) (!a) := Finset.inf'_le (fun b => G.u₁ (some a) b) hmem
        refine le_trans hle ?_
        cases a <;> simp [G, hedgedThreatGame, addAction₁, matchingBase] <;> linarith
    · have hmem : (none : Option Bool) ∈ (iesdsSets G N).1 := by
        rw [hfix]; exact Finset.mem_univ _
      have hinf : h ≤ (iesdsSets G N).2.inf' (iesdsSets_nonempty G N).2 (fun b => G.u₁ none b) := by
        refine Finset.le_inf' _ _ fun b _ => ?_
        simp [G, hedgedThreatGame, addAction₁]
      exact le_trans hinf (Finset.le_sup'
        (fun x => (iesdsSets G N).2.inf' (iesdsSets_nonempty G N).2 fun b => G.u₁ x b) hmem)
  have h2 : iesdsFixSec₂ G = -d := by
    unfold iesdsFixSec₂ iesdsSec₂
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun b _ => ?_
      have hmem : (none : Option Bool) ∈ (iesdsSets G N).1 := by
        rw [hfix]; exact Finset.mem_univ _
      have hle : (iesdsSets G N).1.inf' (iesdsSets_nonempty G N).1 (fun x => G.u₂ x b) ≤
          G.u₂ none b := Finset.inf'_le (fun x => G.u₂ x b) hmem
      exact le_trans hle (by simp [G, hedgedThreatGame, addAction₁])
    · have hmem : true ∈ (iesdsSets G N).2 := by rw [hfix]; exact Finset.mem_univ _
      have hinf : -d ≤
          (iesdsSets G N).1.inf' (iesdsSets_nonempty G N).1 (fun x => G.u₂ x true) := by
        refine Finset.le_inf' _ _ fun x _ => ?_
        cases x with
        | none => simp [G, hedgedThreatGame, addAction₁]
        | some a =>
          cases a <;> simp [G, hedgedThreatGame, addAction₁, matchingBase] <;> linarith
      exact le_trans hinf (Finset.le_sup'
        (fun b => (iesdsSets G N).1.inf' (iesdsSets_nonempty G N).1 fun x => G.u₂ x b) hmem)
  have hM : maxSurplus G = v := by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun ⟨x, b⟩ => ?_
      cases x with
      | none => simp [G, hedgedThreatGame, addAction₁]; linarith
      | some a => cases a <;> cases b <;> simp [G, hedgedThreatGame, addAction₁, matchingBase]
    · exact le_trans (by simp [G, hedgedThreatGame, addAction₁, matchingBase])
        (le_finMax (fun p : Option Bool × Bool => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (some true, true))
  refine ⟨h1, h2, ?_⟩
  rw [splitOutcomeF_trivial]
  dsimp only [iesdsFixFloor]
  rw [hM, h1, h2]
  ext <;> ring

/-- **Mixed IESDS eliminates the 3×2 hedged threat completely**: applying our general invariance
theorems directly via `halfBoolDist` (`eu₁ = v / 2 > h`), `mixedIesdsFixFloor` restores
`(0, 0)` and the threat-free `(v / 2, v / 2)` split for *every* `d > 0`! -/
theorem hedgedThreatGame_mixedIesdsFix (v h d : R)
    (hh : 0 < h) (hhv : 2 * h < v) (hd : 0 < d) :
    mixedIesdsFixSec₁ (hedgedThreatGame v h d) = 0 ∧
    mixedIesdsFixSec₂ (hedgedThreatGame v h d) = 0 ∧
    (PreContact.trivial (hedgedThreatGame v h d)).splitOutcomeF mixedIesdsFixFloor () () =
      (v / 2, v / 2) := by
  have hv : 0 < v := by linarith
  have hdom : ∃ σ₀ : FinDist Bool R Finset.univ, ∀ b : Bool,
      h < eu₁ (matchingBase v) σ₀ b :=
    ⟨halfBoolDist, fun b => by rw [eu₁_matchingBase_half]; linarith⟩
  have hsurp : ∀ b : Bool, h + -d ≤ maxSurplus (matchingBase v) := fun _ => by
    rw [matchingBase_maxSurplus]; linarith
  obtain ⟨h1, h2⟩ := mixedIesdsFixFloor_addAction₁_mixedDom (matchingBase v)
    (fun _ => h) (fun _ => -d) hdom
  obtain ⟨_, hsplit⟩ := mixedIesdsFixFloor_addAction₁_nonSurplus_invariant (matchingBase v)
    (fun _ => h) (fun _ => -d) hdom hsurp
  obtain ⟨hb1, hb2, hbsplit⟩ := matchingBase_mixedIesdsFix v hv
  exact ⟨h1.trans hb1, h2.trans hb2, hsplit.trans hbsplit⟩

/-- **Pure-vs-mixed security nuance**: on `hedgedThreatGame v h d`, pure maximin over surviving
mixed-IESDS actions is *strictly smaller* than raw pure `security₁` (`0 < h`), showing that
evaluating mixed-IESDS survivors with a *pure* maximin is not monotone wrt raw `security₁`.
However, the 50/50 *mixed* strategy supported on the mixed-IESDS survivors strictly beats raw
`security₁` against every opponent action (`v / 2 > h`). -/
theorem hedgedThreat_pure_vs_mixed_security (v h d : R)
    (hh : 0 < h) (hhv : 2 * h < v) (hd : 0 < d) :
    let G := hedgedThreatGame v h d
    mixedIesdsFixSec₁ G < G.security₁ ∧
    ∃ σ : FinDist (Option Bool) R (mixedIesdsFix G).1,
      ∀ b : Bool, G.security₁ < eu₁ G σ b := by
  intro G
  have hv : 0 < v := by linarith
  have hsec1 : G.security₁ = h := by
    have hpure := (hedgedThreatGame_pure_iesdsFix v h d hh hhv hd).1
    have hsets0 : iesdsSets G 0 = iesdsFix G := by
      have h0 : iesdsSets G 0 = (Finset.univ, Finset.univ) := rfl
      rw [h0, iesdsFix, hedgedThreatGame_pure_iesdsSets v h d hh hhv]
    rw [← iesdsSec₁_zero, iesdsSec₁_eq_of_sets_eq G hsets0]
    exact hpure
  have hmix1 : mixedIesdsFixSec₁ G = 0 :=
    (hedgedThreatGame_mixedIesdsFix v h d hh hhv hd).1
  have hdom : ∃ σ₀ : FinDist Bool R Finset.univ, ∀ b : Bool,
      h < eu₁ (matchingBase v) σ₀ b :=
    ⟨halfBoolDist, fun b => by rw [eu₁_matchingBase_half]; linarith⟩
  have hfixA : (mixedIesdsFix G).1 = (Finset.univ : Finset Bool).image some := by
    have h1 := (mixedIesdsFix_addAction₁_mixedDom (matchingBase v)
      (fun _ => h) (fun _ => -d) hdom).1
    have h2 : (mixedIesdsFix (matchingBase v)).1 = Finset.univ :=
      congrArg Prod.fst (matchingBase_mixedIesdsSets_eq_univ v hv _)
    change (mixedIesdsFix (addAction₁ (matchingBase v) (fun _ => h) (fun _ => -d))).1 = _
    rw [h1, h2]
  refine ⟨by rw [hmix1, hsec1]; exact hh, ?_⟩
  refine ⟨halfBoolDist.mapSome.mono (le_of_eq hfixA.symm), fun b => ?_⟩
  rw [hsec1, eu₁_mono]
  dsimp only [G, hedgedThreatGame]
  rw [eu₁_mapSome, eu₁_matchingBase_half]
  linarith

end MixedDominance

end Rati.Bargaining
