/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.MixedIESDS
import Rati.Math.CompactExtrema

/-!
# Mixed-Strategy Maximin Security Floors, Monotonicity Under Mixed IESDS, & Benchmarks

Closing the mixed-ontology seam exposed by `hedgedThreat_pure_vs_mixed_security` in
`Rati.Bargaining.MixedIESDS`: evaluating surviving mixed-IESDS action sets with a *pure* maximin
violates monotonicity (`0 < h = security₁` on `hedgedThreatGame`), because an action eliminated by
a mixed strategy need not be dominated by any single surviving pure action. Evaluating surviving
mixed-IESDS action sets with **mixed maximin** (`mixedSec₁`, `mixedSec₂`) completely restores
round-monotonicity (`securityᵢ ≤ mixedMaximinᵢ ≤ mixedIesdsFixMixedSecᵢ`), preserves exact
mixed-dominance leaf invariance, and unlocks mixed-strategy-essential benchmarks.

## Main Results

1. **§1 Mixed Maximin on Restricted Action Sets (`mixedSec₁`, `mixedSec₂`)**:
   * `FinDist.toSimplex` / `FinDist.ofSimplex`: payoff-preserving bridge between `FinDist α ℝ S`
     and `Simplex {a // a ∈ S}`.
   * `mixedSec₁` / `mixedSec₂`: mixed maximin on restricted action sets `(S₁, S₂)` defined via
     `cMax` over `Simplex {a // a ∈ S₁}` and `finMin` over `{b // b ∈ S₂}` (and symmetrically).
   * `subSec₁_le_mixedSec₁` / `subSec₂_le_mixedSec₂` and
     `security₁_le_mixedMaximin₁` / `security₂_le_mixedMaximin₂`: pure maximin ≤ mixed maximin.
   * **Universal feasibility (`mixedSec_add_le_maxSurplus`)**:
     `mixedSec₁ G S₁ S₂ + mixedSec₂ G S₁ S₂ ≤ maxSurplus G`, proved elementarily via product
     distributions (no Minimax Theorem needed).
2. **§2 Monotonicity Under `mixedIesdsSets` & `mixedIesdsFixMixedFloor` / `Family`**:
   * **Dominance-preservation lemmas (`mixedSec₁_le_of_dom`, `mixedSec₂_le_of_dom`)**: if every
     eliminated action `a ∈ S₁ \ S₁'` is weakly mixed-dominated on `S₂` by some mixture on `S₁'`,
     then `mixedSec₁ G S₁ S₂ ≤ mixedSec₁ G S₁' S₂`.
   * **Round-monotonicity (`mixedIesdsMixedSec₁_mono`, `mixedIesdsMixedSec₂_mono`)**:
     `mixedIesdsMixedSecᵢ G k` is monotone non-decreasing in `k`, yielding
     `G.securityᵢ ≤ mixedMaximinᵢ G ≤ mixedIesdsFixMixedSecᵢ G`.
   * `mixedMaximinFloor`, `mixedMaximinFamily`, `mixedIesdsFixMixedFloor`,
     `mixedIesdsFixMixedFamily` (with `add_le_maxSurplus` and `null` evaluation to `0`).
   * **Exact mixed-dominance leaf invariance (`mixedIesdsFixMixedFloor_addAction₁_mixedDom`,
     `mixedIesdsFixMixedFloor_addAction₁_nonSurplus_invariant`)**.
3. **§3 Mixed-Essential Benchmarks & Separations**:
   * **`hedgedThreatGame v h d`** (`0 < h`, `2 * h < v`, `0 < d`):
     `mixedIesdsFixMixedSec₁ = v / 2`, `mixedIesdsFixMixedSec₂ = v / 2`,
     `G.security₁ = h < v / 2 = mixedIesdsFixMixedSec₁ G`,
     `G.security₂ = -d = mixedMaximin₂ G < v / 2 = mixedIesdsFixMixedSec₂ G`,
     and `splitOutcomeF mixedIesdsFixMixedFloor = (v / 2, v / 2)` — threat `d` earns `0` while
     both players retain their genuine `v / 2` mixed guarantee and monotonicity is fully restored.
   * **Matching Pennies (`mpGame`)**: `security₁ = -1 < 0 = mixedMaximin₁ = mixedIesdsFixMixedSec₁`
     and `security₂ = -1 < 0 = mixedMaximin₂ = mixedIesdsFixMixedSec₂`.
   * **Inspector / Auditing Deterrence Game (`inspectorGame v c p`, `0 < c < v < p`)**:
     pure maximin gives `(0, -c)`, whereas mixed auditing with probability `v / (v + p)` raises
     Player 2's security strictly to `-c * v / (v + p) > -c` (with `mixedIesdsFix = (univ, univ)`).
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 Mixed Maximin on Restricted Action Sets (`mixedSec₁`, `mixedSec₂`) -/

section ContinuityHelper

/-- Finite minimum of a finite family of continuous real-valued functions is continuous. -/
theorem continuous_finMin {X ι : Type*} [TopologicalSpace X] [Fintype ι] [Nonempty ι]
    {f : ι → X → ℝ} (hf : ∀ i, Continuous (fun x => f i x)) :
    Continuous (fun x => finMin (fun i => f i x)) := by
  classical
  have hS : ∀ (S : Finset ι) (hS : S.Nonempty),
      Continuous (fun x => S.inf' hS (fun i => f i x)) := by
    intro S hS
    induction hS using Finset.Nonempty.cons_induction with
    | singleton i =>
      simpa using hf i
    | cons i s hi hs ih =>
      have heq : (fun x => (Finset.cons i s hi).inf' (Finset.cons_nonempty hi)
          (fun j => f j x)) = fun x => min (f i x) (s.inf' hs (fun j => f j x)) := by
        funext x
        exact Finset.inf'_cons (f := fun j => f j x) hs
      rw [heq]
      exact (hf i).min ih
  exact hS Finset.univ Finset.univ_nonempty

end ContinuityHelper

section SimplexBridge

variable {α : Type*}

/-- Convert a `FinDist α ℝ S` into a `Simplex {a // a ∈ S}`. -/
def FinDist.toSimplex {S : Finset α} (σ : FinDist α ℝ S) : Simplex {a // a ∈ S} :=
  ⟨fun a => σ.w a.1,
    ⟨fun a => σ.nonneg a.1, by
      rw [Finset.sum_coe_sort S σ.w]
      exact σ.sum_eq_one⟩⟩

/-- Convert a `Simplex {a // a ∈ S}` into a `FinDist α ℝ S`. -/
noncomputable def FinDist.ofSimplex {S : Finset α} (p : Simplex {a // a ∈ S}) :
    FinDist α ℝ S := by
  classical
  exact
    { w := fun a => if h : a ∈ S then p.1 ⟨a, h⟩ else 0
      nonneg := fun a => by
        split_ifs with h
        · exact p.2.1 ⟨a, h⟩
        · exact le_rfl
      support_subset := fun a ha => by simp [ha]
      sum_eq_one := by
        have hcongr : ∑ a ∈ S, (if h : a ∈ S then p.1 ⟨a, h⟩ else 0) =
            ∑ a : {a // a ∈ S}, p.1 a := by
          rw [← Finset.sum_coe_sort S (fun a => if h : a ∈ S then p.1 ⟨a, h⟩ else 0)]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp [a.2]
        rw [hcongr]
        exact p.2.2 }

theorem FinDist.toSimplex_ofSimplex {S : Finset α} (p : Simplex {a // a ∈ S}) :
    (FinDist.ofSimplex p).toSimplex = p := by
  classical
  refine Subtype.ext (funext fun a => ?_)
  change (if h : a.1 ∈ S then p.1 ⟨a.1, h⟩ else 0) = p.1 a
  simp [a.2]

end SimplexBridge

section MixedSecDefs

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Expected payoff to Player 1 from a simplex strategy `p : Simplex {a // a ∈ S₁}` against `b`. -/
def simplexEU₁ (G : TwoPlayerGame A B ℝ) {S₁ : Finset A}
    (p : Simplex {a // a ∈ S₁}) (b : B) : ℝ :=
  ∑ a : {a // a ∈ S₁}, p.1 a * G.u₁ a.1 b

/-- Expected payoff to Player 2 from a simplex strategy `q : Simplex {b // b ∈ S₂}` against `a`. -/
def simplexEU₂ (G : TwoPlayerGame A B ℝ) {S₂ : Finset B}
    (a : A) (q : Simplex {b // b ∈ S₂}) : ℝ :=
  ∑ b : {b // b ∈ S₂}, q.1 b * G.u₂ a b.1

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem simplexEU₁_toSimplex (G : TwoPlayerGame A B ℝ) {S₁ : Finset A}
    (σ : FinDist A ℝ S₁) (b : B) :
    simplexEU₁ G σ.toSimplex b = eu₁ G σ b := by
  unfold simplexEU₁ eu₁ FinDist.toSimplex
  exact Finset.sum_coe_sort S₁ (fun a => σ.w a * G.u₁ a b)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem simplexEU₂_toSimplex (G : TwoPlayerGame A B ℝ) {S₂ : Finset B}
    (a : A) (τ : FinDist B ℝ S₂) :
    simplexEU₂ G a τ.toSimplex = eu₂ G a τ := by
  unfold simplexEU₂ eu₂ FinDist.toSimplex
  exact Finset.sum_coe_sort S₂ (fun b => τ.w b * G.u₂ a b)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₁_ofSimplex (G : TwoPlayerGame A B ℝ) {S₁ : Finset A}
    (p : Simplex {a // a ∈ S₁}) (b : B) :
    eu₁ G (FinDist.ofSimplex p) b = simplexEU₁ G p b := by
  rw [← simplexEU₁_toSimplex, FinDist.toSimplex_ofSimplex]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem eu₂_ofSimplex (G : TwoPlayerGame A B ℝ) {S₂ : Finset B}
    (a : A) (q : Simplex {b // b ∈ S₂}) :
    eu₂ G a (FinDist.ofSimplex q) = simplexEU₂ G a q := by
  rw [← simplexEU₂_toSimplex, FinDist.toSimplex_ofSimplex]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem continuous_simplexEU₁ (G : TwoPlayerGame A B ℝ) {S₁ : Finset A} (b : B) :
    Continuous (fun p : Simplex {a // a ∈ S₁} => simplexEU₁ G p b) :=
  continuous_finsetSum Finset.univ fun a _ =>
    (continuous_simplex_apply a).mul continuous_const

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem continuous_simplexEU₂ (G : TwoPlayerGame A B ℝ) {S₂ : Finset B} (a : A) :
    Continuous (fun q : Simplex {b // b ∈ S₂} => simplexEU₂ G a q) :=
  continuous_finsetSum Finset.univ fun b _ =>
    (continuous_simplex_apply b).mul continuous_const

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem continuous_min_simplexEU₁ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {b // b ∈ S₂}] :
    Continuous (fun p : Simplex {a // a ∈ S₁} =>
      finMin (fun b : {b // b ∈ S₂} => simplexEU₁ G p b.1)) :=
  continuous_finMin fun b => continuous_simplexEU₁ G b.1

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem continuous_min_simplexEU₂ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] :
    Continuous (fun q : Simplex {b // b ∈ S₂} =>
      finMin (fun a : {a // a ∈ S₁} => simplexEU₂ G a.1 q)) :=
  continuous_finMin fun a => continuous_simplexEU₂ G a.1

/-- Pure maximin for Player 1 on restricted action sets `(S₁, S₂)`. -/
noncomputable def subSec₁ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] : ℝ :=
  finMax (fun a : {a // a ∈ S₁} => finMin (fun b : {b // b ∈ S₂} => G.u₁ a.1 b.1))

/-- Pure maximin for Player 2 on restricted action sets `(S₁, S₂)`. -/
noncomputable def subSec₂ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] : ℝ :=
  finMax (fun b : {b // b ∈ S₂} => finMin (fun a : {a // a ∈ S₁} => G.u₂ a.1 b.1))

/-- Mixed maximin for Player 1 on restricted action sets `(S₁, S₂)`. -/
noncomputable def mixedSec₁ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] : ℝ :=
  cMax (fun p : Simplex {a // a ∈ S₁} =>
    finMin (fun b : {b // b ∈ S₂} => simplexEU₁ G p b.1))

/-- Mixed maximin for Player 2 on restricted action sets `(S₁, S₂)`. -/
noncomputable def mixedSec₂ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] : ℝ :=
  cMax (fun q : Simplex {b // b ∈ S₂} =>
    finMin (fun a : {a // a ∈ S₁} => simplexEU₂ G a.1 q))

/-- Unconstrained mixed maximin for Player 1 on `(Finset.univ, Finset.univ)`. -/
noncomputable def mixedMaximin₁ (G : TwoPlayerGame A B ℝ) : ℝ :=
  haveI : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  haveI : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  mixedSec₁ G Finset.univ Finset.univ

/-- Unconstrained mixed maximin for Player 2 on `(Finset.univ, Finset.univ)`. -/
noncomputable def mixedMaximin₂ (G : TwoPlayerGame A B ℝ) : ℝ :=
  haveI : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  haveI : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  mixedSec₂ G Finset.univ Finset.univ

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem le_mixedSec₁_of_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}]
    (σ : FinDist A ℝ S₁) {c : ℝ} (hc : ∀ b ∈ S₂, c ≤ eu₁ G σ b) :
    c ≤ mixedSec₁ G S₁ S₂ := by
  have hmin : c ≤ finMin (fun b : {b // b ∈ S₂} => simplexEU₁ G σ.toSimplex b.1) :=
    le_finMin_iff.mpr fun b => by rw [simplexEU₁_toSimplex]; exact hc b.1 b.2
  exact le_trans hmin (le_cMax (continuous_min_simplexEU₁ G S₁ S₂) σ.toSimplex)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem le_mixedSec₂_of_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}]
    (τ : FinDist B ℝ S₂) {c : ℝ} (hc : ∀ a ∈ S₁, c ≤ eu₂ G a τ) :
    c ≤ mixedSec₂ G S₁ S₂ := by
  have hmin : c ≤ finMin (fun a : {a // a ∈ S₁} => simplexEU₂ G a.1 τ.toSimplex) :=
    le_finMin_iff.mpr fun a => by rw [simplexEU₂_toSimplex]; exact hc a.1 a.2
  exact le_trans hmin (le_cMax (continuous_min_simplexEU₂ G S₁ S₂) τ.toSimplex)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₁_le_of_forall_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] {c : ℝ}
    (hc : ∀ σ : FinDist A ℝ S₁, ∃ b ∈ S₂, eu₁ G σ b ≤ c) :
    mixedSec₁ G S₁ S₂ ≤ c := by
  refine (cMax_le_iff (continuous_min_simplexEU₁ G S₁ S₂)).mpr fun p => ?_
  obtain ⟨b, hb, hle⟩ := hc (FinDist.ofSimplex p)
  rw [eu₁_ofSimplex] at hle
  exact le_trans (finMin_le (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p b'.1) ⟨b, hb⟩) hle

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₂_le_of_forall_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] {c : ℝ}
    (hc : ∀ τ : FinDist B ℝ S₂, ∃ a ∈ S₁, eu₂ G a τ ≤ c) :
    mixedSec₂ G S₁ S₂ ≤ c := by
  refine (cMax_le_iff (continuous_min_simplexEU₂ G S₁ S₂)).mpr fun q => ?_
  obtain ⟨a, ha, hle⟩ := hc (FinDist.ofSimplex q)
  rw [eu₂_ofSimplex] at hle
  exact le_trans (finMin_le (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q) ⟨a, ha⟩) hle

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₁_exists_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    ∃ σ : FinDist A ℝ S₁, ∀ b ∈ S₂, mixedSec₁ G S₁ S₂ ≤ eu₁ G σ b := by
  obtain ⟨p, hp⟩ := cMax_exists (continuous_min_simplexEU₁ G S₁ S₂)
  refine ⟨FinDist.ofSimplex p, fun b hb => ?_⟩
  rw [eu₁_ofSimplex]
  change cMax (fun p' : Simplex {a // a ∈ S₁} =>
    finMin (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p' b'.1)) ≤ simplexEU₁ G p b
  rw [hp]
  exact finMin_le (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p b'.1) ⟨b, hb⟩

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₂_exists_finDist (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    ∃ τ : FinDist B ℝ S₂, ∀ a ∈ S₁, mixedSec₂ G S₁ S₂ ≤ eu₂ G a τ := by
  obtain ⟨q, hq⟩ := cMax_exists (continuous_min_simplexEU₂ G S₁ S₂)
  refine ⟨FinDist.ofSimplex q, fun a ha => ?_⟩
  rw [eu₂_ofSimplex]
  change cMax (fun q' : Simplex {b // b ∈ S₂} =>
    finMin (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q')) ≤ simplexEU₂ G a q
  rw [hq]
  exact finMin_le (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q) ⟨a, ha⟩

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Pure maximin ≤ mixed maximin on the same restricted action sets (Player 1). -/
theorem subSec₁_le_mixedSec₁ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    subSec₁ G S₁ S₂ ≤ mixedSec₁ G S₁ S₂ := by
  classical
  refine finMax_le_iff.mpr fun a => ?_
  refine le_mixedSec₁_of_finDist G S₁ S₂ (FinDist.dirac a.1 a.2) fun b hb => ?_
  rw [eu₁_dirac]
  exact finMin_le (fun b' : {b' // b' ∈ S₂} => G.u₁ a.1 b'.1) ⟨b, hb⟩

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Pure maximin ≤ mixed maximin on the same restricted action sets (Player 2). -/
theorem subSec₂_le_mixedSec₂ (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    subSec₂ G S₁ S₂ ≤ mixedSec₂ G S₁ S₂ := by
  classical
  refine finMax_le_iff.mpr fun b => ?_
  refine le_mixedSec₂_of_finDist G S₁ S₂ (FinDist.dirac b.1 b.2) fun a ha => ?_
  rw [eu₂_dirac]
  exact finMin_le (fun a' : {a' // a' ∈ S₁} => G.u₂ a'.1 b.1) ⟨a, ha⟩

/-- Unconstrained pure `security₁` ≤ `mixedMaximin₁`. -/
theorem security₁_le_mixedMaximin₁ (G : TwoPlayerGame A B ℝ) :
    G.security₁ ≤ mixedMaximin₁ G := by
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  have hsub : G.security₁ = subSec₁ G Finset.univ Finset.univ := by
    unfold TwoPlayerGame.security₁ subSec₁
    have hsurjA : Function.Surjective (Subtype.val : {a : A // a ∈ (Finset.univ : Finset A)} → A) :=
      fun a => ⟨⟨a, Finset.mem_univ a⟩, rfl⟩
    have hsurjB : Function.Surjective (Subtype.val : {b : B // b ∈ (Finset.univ : Finset B)} → B) :=
      fun b => ⟨⟨b, Finset.mem_univ b⟩, rfl⟩
    rw [← finMax_comp_surj _ hsurjA]
    congr 1
    funext a
    exact (finMin_comp_surj (fun b => G.u₁ a.1 b) hsurjB).symm
  rw [hsub]
  exact subSec₁_le_mixedSec₁ G Finset.univ Finset.univ

/-- Unconstrained pure `security₂` ≤ `mixedMaximin₂`. -/
theorem security₂_le_mixedMaximin₂ (G : TwoPlayerGame A B ℝ) :
    G.security₂ ≤ mixedMaximin₂ G := by
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  have hsub : G.security₂ = subSec₂ G Finset.univ Finset.univ := by
    unfold TwoPlayerGame.security₂ subSec₂
    have hsurjA : Function.Surjective (Subtype.val : {a : A // a ∈ (Finset.univ : Finset A)} → A) :=
      fun a => ⟨⟨a, Finset.mem_univ a⟩, rfl⟩
    have hsurjB : Function.Surjective (Subtype.val : {b : B // b ∈ (Finset.univ : Finset B)} → B) :=
      fun b => ⟨⟨b, Finset.mem_univ b⟩, rfl⟩
    rw [← finMax_comp_surj _ hsurjB]
    congr 1
    funext b
    exact (finMin_comp_surj (fun a => G.u₂ a b.1) hsurjA).symm
  rw [hsub]
  exact subSec₂_le_mixedSec₂ G Finset.univ Finset.univ

/-- **Universal feasibility of mixed maximin on any restricted action sets**:
`mixedSec₁ G S₁ S₂ + mixedSec₂ G S₁ S₂ ≤ maxSurplus G`, proved elementarily via product
distributions (no Minimax Theorem needed). -/
theorem mixedSec_add_le_maxSurplus (G : TwoPlayerGame A B ℝ) (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    mixedSec₁ G S₁ S₂ + mixedSec₂ G S₁ S₂ ≤ maxSurplus G := by
  obtain ⟨σ, hσ⟩ := mixedSec₁_exists_finDist G S₁ S₂
  obtain ⟨τ, hτ⟩ := mixedSec₂_exists_finDist G S₁ S₂
  have h1 : mixedSec₁ G S₁ S₂ ≤ ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₁ a b := by
    calc
      mixedSec₁ G S₁ S₂ = (∑ b ∈ S₂, τ.w b) * mixedSec₁ G S₁ S₂ := by
        rw [τ.sum_eq_one, one_mul]
      _ = ∑ b ∈ S₂, τ.w b * mixedSec₁ G S₁ S₂ := Finset.sum_mul S₂ τ.w _
      _ ≤ ∑ b ∈ S₂, τ.w b * eu₁ G σ b :=
        Finset.sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (hσ b hb) (τ.nonneg b)
      _ = ∑ b ∈ S₂, ∑ a ∈ S₁, τ.w b * (σ.w a * G.u₁ a b) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        unfold eu₁
        rw [Finset.mul_sum]
      _ = ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₁ a b := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have h2 : mixedSec₂ G S₁ S₂ ≤ ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₂ a b := by
    calc
      mixedSec₂ G S₁ S₂ = (∑ a ∈ S₁, σ.w a) * mixedSec₂ G S₁ S₂ := by
        rw [σ.sum_eq_one, one_mul]
      _ = ∑ a ∈ S₁, σ.w a * mixedSec₂ G S₁ S₂ := Finset.sum_mul S₁ σ.w _
      _ ≤ ∑ a ∈ S₁, σ.w a * eu₂ G a τ :=
        Finset.sum_le_sum fun a ha => mul_le_mul_of_nonneg_left (hτ a ha) (σ.nonneg a)
      _ = ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * (τ.w b * G.u₂ a b) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        unfold eu₂
        rw [Finset.mul_sum]
      _ = ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₂ a b := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hsum : ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * (G.u₁ a b + G.u₂ a b) ≤ maxSurplus G := by
    calc
      ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * (G.u₁ a b + G.u₂ a b)
          ≤ ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * maxSurplus G := by
            refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => ?_
            refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (σ.nonneg a) (τ.nonneg b))
            exact le_finMax (fun p : A × B => G.u₁ p.1 p.2 + G.u₂ p.1 p.2) (a, b)
      _ = (∑ a ∈ S₁, σ.w a * (∑ b ∈ S₂, τ.w b)) * maxSurplus G := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = maxSurplus G := by
            simp_rw [τ.sum_eq_one, mul_one]
            rw [σ.sum_eq_one, one_mul]
  have hadd : (∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₁ a b) +
      (∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * G.u₂ a b) =
      ∑ a ∈ S₁, ∑ b ∈ S₂, σ.w a * τ.w b * (G.u₁ a b + G.u₂ a b) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => by ring
  linarith

end MixedSecDefs

/-! ### §2 Monotonicity Under `mixedIesdsSets` & `mixedIesdsFixMixedFloor` -/

section MixedMonotonicity

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Shrinking Player 2's action set weakly increases Player 1's mixed maximin. -/
theorem mixedSec₁_antitone_right (G : TwoPlayerGame A B ℝ)
    (S₁ : Finset A) {S₂ S₂' : Finset B} (hsub : S₂' ⊆ S₂)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] [Nonempty {b // b ∈ S₂'}] :
    mixedSec₁ G S₁ S₂ ≤ mixedSec₁ G S₁ S₂' := by
  refine cMax_mono (continuous_min_simplexEU₁ G S₁ S₂) (continuous_min_simplexEU₁ G S₁ S₂')
    fun p => le_finMin_iff.mpr fun b => ?_
  exact finMin_le (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p b'.1) ⟨b.1, hsub b.2⟩

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- Shrinking Player 1's action set weakly increases Player 2's mixed maximin. -/
theorem mixedSec₂_antitone_left (G : TwoPlayerGame A B ℝ)
    {S₁ S₁' : Finset A} (hsub : S₁' ⊆ S₁) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {a // a ∈ S₁'}] [Nonempty {b // b ∈ S₂}] :
    mixedSec₂ G S₁ S₂ ≤ mixedSec₂ G S₁' S₂ := by
  refine cMax_mono (continuous_min_simplexEU₂ G S₁ S₂) (continuous_min_simplexEU₂ G S₁' S₂)
    fun q => le_finMin_iff.mpr fun a => ?_
  exact finMin_le (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q) ⟨a.1, hsub a.2⟩

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Dominance-preservation lemma (Player 1)**: if every eliminated action `a ∈ S₁ \ S₁'`
is weakly mixed-dominated on `S₂` by some mixture supported on `S₁' ⊆ S₁`, then restricting
Player 1 to `S₁'` weakly increases `mixedSec₁` (by substituting the dominating mixtures for
eliminated actions). -/
theorem mixedSec₁_le_of_dom (G : TwoPlayerGame A B ℝ)
    {S₁ S₁' : Finset A} (S₂ : Finset B) (hsub : S₁' ⊆ S₁)
    [Nonempty {a // a ∈ S₁}] [Nonempty {a // a ∈ S₁'}] [Nonempty {b // b ∈ S₂}]
    (hdom : ∀ a ∈ S₁, a ∉ S₁' → ∃ τ : FinDist A ℝ S₁', ∀ b ∈ S₂, G.u₁ a b ≤ eu₁ G τ b) :
    mixedSec₁ G S₁ S₂ ≤ mixedSec₁ G S₁' S₂ := by
  classical
  have hpick : ∃ f : A → FinDist A ℝ S₁',
      ∀ a ∈ S₁ \ S₁', ∀ b ∈ S₂, G.u₁ a b ≤ eu₁ G (f a) b := by
    have hdefault : FinDist A ℝ S₁' :=
      FinDist.dirac (Classical.arbitrary {a // a ∈ S₁'}).1 (Classical.arbitrary {a // a ∈ S₁'}).2
    refine ⟨fun a => if h : a ∈ S₁ ∧ a ∉ S₁' then (hdom a h.1 h.2).choose else hdefault,
      fun a ha b hb => ?_⟩
    have ha' : a ∈ S₁ ∧ a ∉ S₁' := Finset.mem_sdiff.mp ha
    simp only [ha']
    exact (hdom a ha'.1 ha'.2).choose_spec b hb
  obtain ⟨f, hf⟩ := hpick
  refine (cMax_le_iff (continuous_min_simplexEU₁ G S₁ S₂)).mpr fun p => ?_
  let σ : FinDist A ℝ S₁ := FinDist.ofSimplex p
  let σ' : FinDist A ℝ S₁' :=
    { w := fun x => if x ∈ S₁' then σ.w x + ∑ a ∈ S₁ \ S₁', σ.w a * (f a).w x else 0
      nonneg := fun x => by
        split_ifs
        · exact add_nonneg (σ.nonneg x)
            (Finset.sum_nonneg fun a _ => mul_nonneg (σ.nonneg a) ((f a).nonneg x))
        · exact le_rfl
      support_subset := fun x hx => by simp [hx]
      sum_eq_one := by
        have hcongr : ∑ x ∈ S₁',
            (if x ∈ S₁' then σ.w x + ∑ a ∈ S₁ \ S₁', σ.w a * (f a).w x else 0) =
            ∑ x ∈ S₁', (σ.w x + ∑ a ∈ S₁ \ S₁', σ.w a * (f a).w x) :=
          Finset.sum_congr rfl fun x hx => by simp [hx]
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm]
        have hinner : ∑ a ∈ S₁ \ S₁', ∑ x ∈ S₁', σ.w a * (f a).w x = ∑ a ∈ S₁ \ S₁', σ.w a := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.mul_sum, (f a).sum_eq_one, mul_one]
        rw [hinner, add_comm, Finset.sum_sdiff hsub, σ.sum_eq_one] }
  have heu : ∀ b ∈ S₂, eu₁ G σ b ≤ eu₁ G σ' b := by
    intro b hb
    have hσ' : eu₁ G σ' b =
        (∑ x ∈ S₁', σ.w x * G.u₁ x b) + ∑ a ∈ S₁ \ S₁', σ.w a * eu₁ G (f a) b := by
      unfold eu₁
      have hcongr : ∑ x ∈ S₁', σ'.w x * G.u₁ x b =
          ∑ x ∈ S₁', (σ.w x * G.u₁ x b + ∑ a ∈ S₁ \ S₁', σ.w a * ((f a).w x * G.u₁ x b)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [σ', hx, ↓reduceIte, add_mul, Finset.sum_mul, mul_assoc]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]
    have hσ_split : eu₁ G σ b =
        (∑ x ∈ S₁', σ.w x * G.u₁ x b) + ∑ a ∈ S₁ \ S₁', σ.w a * G.u₁ a b := by
      unfold eu₁
      rw [add_comm, Finset.sum_sdiff hsub]
    rw [hσ_split, hσ']
    refine add_le_add le_rfl (Finset.sum_le_sum fun a ha => ?_)
    exact mul_le_mul_of_nonneg_left (hf a ha b hb) (σ.nonneg a)
  refine le_mixedSec₁_of_finDist G S₁' S₂ σ' fun b hb => ?_
  have h1 : finMin (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p b'.1) ≤ simplexEU₁ G p b :=
    finMin_le (fun b' : {b' // b' ∈ S₂} => simplexEU₁ G p b'.1) ⟨b, hb⟩
  rw [← eu₁_ofSimplex G p b] at h1
  exact le_trans h1 (heu b hb)

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
/-- **Dominance-preservation lemma (Player 2)**: symmetric mirror of `mixedSec₁_le_of_dom`. -/
theorem mixedSec₂_le_of_dom (G : TwoPlayerGame A B ℝ)
    (S₁ : Finset A) {S₂ S₂' : Finset B} (hsub : S₂' ⊆ S₂)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] [Nonempty {b // b ∈ S₂'}]
    (hdom : ∀ b ∈ S₂, b ∉ S₂' → ∃ τ : FinDist B ℝ S₂', ∀ a ∈ S₁, G.u₂ a b ≤ eu₂ G a τ) :
    mixedSec₂ G S₁ S₂ ≤ mixedSec₂ G S₁ S₂' := by
  classical
  have hpick : ∃ f : B → FinDist B ℝ S₂',
      ∀ b ∈ S₂ \ S₂', ∀ a ∈ S₁, G.u₂ a b ≤ eu₂ G a (f b) := by
    have hdefault : FinDist B ℝ S₂' :=
      FinDist.dirac (Classical.arbitrary {b // b ∈ S₂'}).1 (Classical.arbitrary {b // b ∈ S₂'}).2
    refine ⟨fun b => if h : b ∈ S₂ ∧ b ∉ S₂' then (hdom b h.1 h.2).choose else hdefault,
      fun b hb a ha => ?_⟩
    have hb' : b ∈ S₂ ∧ b ∉ S₂' := Finset.mem_sdiff.mp hb
    simp only [hb']
    exact (hdom b hb'.1 hb'.2).choose_spec a ha
  obtain ⟨f, hf⟩ := hpick
  refine (cMax_le_iff (continuous_min_simplexEU₂ G S₁ S₂)).mpr fun q => ?_
  let τ : FinDist B ℝ S₂ := FinDist.ofSimplex q
  let τ' : FinDist B ℝ S₂' :=
    { w := fun y => if y ∈ S₂' then τ.w y + ∑ b ∈ S₂ \ S₂', τ.w b * (f b).w y else 0
      nonneg := fun y => by
        split_ifs
        · exact add_nonneg (τ.nonneg y)
            (Finset.sum_nonneg fun b _ => mul_nonneg (τ.nonneg b) ((f b).nonneg y))
        · exact le_rfl
      support_subset := fun y hy => by simp [hy]
      sum_eq_one := by
        have hcongr : ∑ y ∈ S₂',
            (if y ∈ S₂' then τ.w y + ∑ b ∈ S₂ \ S₂', τ.w b * (f b).w y else 0) =
            ∑ y ∈ S₂', (τ.w y + ∑ b ∈ S₂ \ S₂', τ.w b * (f b).w y) :=
          Finset.sum_congr rfl fun y hy => by simp [hy]
        rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm]
        have hinner : ∑ b ∈ S₂ \ S₂', ∑ y ∈ S₂', τ.w b * (f b).w y = ∑ b ∈ S₂ \ S₂', τ.w b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [← Finset.mul_sum, (f b).sum_eq_one, mul_one]
        rw [hinner, add_comm, Finset.sum_sdiff hsub, τ.sum_eq_one] }
  have heu : ∀ a ∈ S₁, eu₂ G a τ ≤ eu₂ G a τ' := by
    intro a ha
    have hτ' : eu₂ G a τ' =
        (∑ y ∈ S₂', τ.w y * G.u₂ a y) + ∑ b ∈ S₂ \ S₂', τ.w b * eu₂ G a (f b) := by
      unfold eu₂
      have hcongr : ∑ y ∈ S₂', τ'.w y * G.u₂ a y =
          ∑ y ∈ S₂', (τ.w y * G.u₂ a y + ∑ b ∈ S₂ \ S₂', τ.w b * ((f b).w y * G.u₂ a y)) := by
        refine Finset.sum_congr rfl fun y hy => ?_
        simp only [τ', hy, ↓reduceIte, add_mul, Finset.sum_mul, mul_assoc]
      rw [hcongr, Finset.sum_add_distrib, Finset.sum_comm]
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [← Finset.mul_sum]
    have hτ_split : eu₂ G a τ =
        (∑ y ∈ S₂', τ.w y * G.u₂ a y) + ∑ b ∈ S₂ \ S₂', τ.w b * G.u₂ a b := by
      unfold eu₂
      rw [add_comm, Finset.sum_sdiff hsub]
    rw [hτ_split, hτ']
    refine add_le_add le_rfl (Finset.sum_le_sum fun b hb => ?_)
    exact mul_le_mul_of_nonneg_left (hf b hb a ha) (τ.nonneg b)
  refine le_mixedSec₂_of_finDist G S₁ S₂' τ' fun a ha => ?_
  have h1 : finMin (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q) ≤ simplexEU₂ G a q :=
    finMin_le (fun a' : {a' // a' ∈ S₁} => simplexEU₂ G a'.1 q) ⟨a, ha⟩
  rw [← eu₂_ofSimplex G a q] at h1
  exact le_trans h1 (heu a ha)

/-- Player 1's mixed maximin over round-`k` mixed-IESDS surviving action sets. -/
noncomputable def mixedIesdsMixedSec₁ (G : TwoPlayerGame A B ℝ) (k : ℕ) : ℝ :=
  haveI : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  haveI : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  mixedSec₁ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2

/-- Player 2's mixed maximin over round-`k` mixed-IESDS surviving action sets. -/
noncomputable def mixedIesdsMixedSec₂ (G : TwoPlayerGame A B ℝ) (k : ℕ) : ℝ :=
  haveI : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  haveI : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  mixedSec₂ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2

theorem mixedIesdsMixedSec₁_zero (G : TwoPlayerGame A B ℝ) :
    mixedIesdsMixedSec₁ G 0 = mixedMaximin₁ G := rfl

theorem mixedIesdsMixedSec₂_zero (G : TwoPlayerGame A B ℝ) :
    mixedIesdsMixedSec₂ G 0 = mixedMaximin₂ G := rfl

/-- One-step monotonicity of `mixedIesdsMixedSec₁` under mixed IESDS. -/
theorem mixedIesdsMixedSec₁_step_le (G : TwoPlayerGame A B ℝ) (k : ℕ) :
    mixedIesdsMixedSec₁ G k ≤ mixedIesdsMixedSec₁ G (k + 1) := by
  let : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  let : Nonempty {a // a ∈ (mixedIesdsSets G (k + 1)).1} :=
    (mixedIesdsSets_nonempty G (k + 1)).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G (k + 1)).2} :=
    (mixedIesdsSets_nonempty G (k + 1)).2.to_subtype
  have hstep := mixedIesdsSets_step_subset G k
  have h1 : mixedSec₁ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2 ≤
      mixedSec₁ G (mixedIesdsSets G (k + 1)).1 (mixedIesdsSets G k).2 := by
    refine mixedSec₁_le_of_dom G (mixedIesdsSets G k).2 hstep.1 fun a ha1 hanot => ?_
    obtain ⟨τ, hτ⟩ := exists_mixedUndom_dominating₁ G (mixedIesdsSets_nonempty G k).2 ha1 hanot
    exact ⟨τ, fun b hb => (hτ b hb).le⟩
  have h2 : mixedSec₁ G (mixedIesdsSets G (k + 1)).1 (mixedIesdsSets G k).2 ≤
      mixedSec₁ G (mixedIesdsSets G (k + 1)).1 (mixedIesdsSets G (k + 1)).2 :=
    mixedSec₁_antitone_right G (mixedIesdsSets G (k + 1)).1 hstep.2
  exact le_trans h1 h2

/-- One-step monotonicity of `mixedIesdsMixedSec₂` under mixed IESDS. -/
theorem mixedIesdsMixedSec₂_step_le (G : TwoPlayerGame A B ℝ) (k : ℕ) :
    mixedIesdsMixedSec₂ G k ≤ mixedIesdsMixedSec₂ G (k + 1) := by
  let : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  let : Nonempty {a // a ∈ (mixedIesdsSets G (k + 1)).1} :=
    (mixedIesdsSets_nonempty G (k + 1)).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G (k + 1)).2} :=
    (mixedIesdsSets_nonempty G (k + 1)).2.to_subtype
  have hstep := mixedIesdsSets_step_subset G k
  have h1 : mixedSec₂ G (mixedIesdsSets G k).1 (mixedIesdsSets G k).2 ≤
      mixedSec₂ G (mixedIesdsSets G k).1 (mixedIesdsSets G (k + 1)).2 := by
    refine mixedSec₂_le_of_dom G (mixedIesdsSets G k).1 hstep.2 fun b hb2 hbnot => ?_
    obtain ⟨τ, hτ⟩ := exists_mixedUndom_dominating₂ G (mixedIesdsSets_nonempty G k).1 hb2 hbnot
    exact ⟨τ, fun a ha => (hτ a ha).le⟩
  have h2 : mixedSec₂ G (mixedIesdsSets G k).1 (mixedIesdsSets G (k + 1)).2 ≤
      mixedSec₂ G (mixedIesdsSets G (k + 1)).1 (mixedIesdsSets G (k + 1)).2 :=
    mixedSec₂_antitone_left G hstep.1 (mixedIesdsSets G (k + 1)).2
  exact le_trans h1 h2

/-- **Round-monotonicity (Player 1)**: `mixedIesdsMixedSec₁ G k` is monotone in `k`. -/
theorem mixedIesdsMixedSec₁_mono (G : TwoPlayerGame A B ℝ) {k m : ℕ} (h : k ≤ m) :
    mixedIesdsMixedSec₁ G k ≤ mixedIesdsMixedSec₁ G m := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; exact le_rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · exact le_trans (ih hkn) (mixedIesdsMixedSec₁_step_le G n)
    · have hkeq : k = n + 1 := by omega
      subst hkeq; exact le_rfl

/-- **Round-monotonicity (Player 2)**: `mixedIesdsMixedSec₂ G k` is monotone in `k`. -/
theorem mixedIesdsMixedSec₂_mono (G : TwoPlayerGame A B ℝ) {k m : ℕ} (h : k ≤ m) :
    mixedIesdsMixedSec₂ G k ≤ mixedIesdsMixedSec₂ G m := by
  induction m with
  | zero =>
    have hk : k = 0 := Nat.eq_zero_of_le_zero h
    subst hk; exact le_rfl
  | succ n ih =>
    by_cases hkn : k ≤ n
    · exact le_trans (ih hkn) (mixedIesdsMixedSec₂_step_le G n)
    · have hkeq : k = n + 1 := by omega
      subst hkeq; exact le_rfl

/-- Player 1's mixed maximin over the mixed-IESDS fixed point `mixedIesdsFix G`. -/
noncomputable def mixedIesdsFixMixedSec₁ (G : TwoPlayerGame A B ℝ) : ℝ :=
  mixedIesdsMixedSec₁ G (Fintype.card A + Fintype.card B)

/-- Player 2's mixed maximin over the mixed-IESDS fixed point `mixedIesdsFix G`. -/
noncomputable def mixedIesdsFixMixedSec₂ (G : TwoPlayerGame A B ℝ) : ℝ :=
  mixedIesdsMixedSec₂ G (Fintype.card A + Fintype.card B)

theorem mixedMaximin₁_le_mixedIesdsFixMixedSec₁ (G : TwoPlayerGame A B ℝ) :
    mixedMaximin₁ G ≤ mixedIesdsFixMixedSec₁ G :=
  mixedIesdsMixedSec₁_mono G (Nat.zero_le _)

theorem mixedMaximin₂_le_mixedIesdsFixMixedSec₂ (G : TwoPlayerGame A B ℝ) :
    mixedMaximin₂ G ≤ mixedIesdsFixMixedSec₂ G :=
  mixedIesdsMixedSec₂_mono G (Nat.zero_le _)

/-- **Full monotonicity restored (Player 1)**:
`G.security₁ ≤ mixedMaximin₁ G ≤ mixedIesdsFixMixedSec₁ G`. -/
theorem security₁_le_mixedIesdsFixMixedSec₁ (G : TwoPlayerGame A B ℝ) :
    G.security₁ ≤ mixedIesdsFixMixedSec₁ G :=
  le_trans (security₁_le_mixedMaximin₁ G) (mixedMaximin₁_le_mixedIesdsFixMixedSec₁ G)

/-- **Full monotonicity restored (Player 2)**:
`G.security₂ ≤ mixedMaximin₂ G ≤ mixedIesdsFixMixedSec₂ G`. -/
theorem security₂_le_mixedIesdsFixMixedSec₂ (G : TwoPlayerGame A B ℝ) :
    G.security₂ ≤ mixedIesdsFixMixedSec₂ G :=
  le_trans (security₂_le_mixedMaximin₂ G) (mixedMaximin₂_le_mixedIesdsFixMixedSec₂ G)

/-- Unconstrained mixed maximin as a `ContinuationFloor`. -/
noncomputable def mixedMaximinFloor : ContinuationFloor A B ℝ where
  val₁ := mixedMaximin₁
  val₂ := mixedMaximin₂
  add_le_maxSurplus G := by
    let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
      ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
    let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
      ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
    exact mixedSec_add_le_maxSurplus G Finset.univ Finset.univ

/-- Unconstrained mixed maximin as a `FloorFamily`. -/
noncomputable def mixedMaximinFamily : FloorFamily ℝ where
  floor _ _ := mixedMaximinFloor

/-- Mixed maximin over the mixed-IESDS fixed point as a `ContinuationFloor`. -/
noncomputable def mixedIesdsFixMixedFloor : ContinuationFloor A B ℝ where
  val₁ := mixedIesdsFixMixedSec₁
  val₂ := mixedIesdsFixMixedSec₂
  add_le_maxSurplus G := by
    let : Nonempty {a // a ∈ (mixedIesdsFix G).1} :=
      (mixedIesdsSets_nonempty G _).1.to_subtype
    let : Nonempty {b // b ∈ (mixedIesdsFix G).2} :=
      (mixedIesdsSets_nonempty G _).2.to_subtype
    exact mixedSec_add_le_maxSurplus G (mixedIesdsFix G).1 (mixedIesdsFix G).2

/-- Mixed maximin over the mixed-IESDS fixed point as a `FloorFamily`. -/
noncomputable def mixedIesdsFixMixedFamily : FloorFamily ℝ where
  floor _ _ := mixedIesdsFixMixedFloor

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₁_null (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    mixedSec₁ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) S₁ S₂ = 0 := by
  unfold mixedSec₁ simplexEU₁ TwoPlayerGame.null
  simp [finMin_const, cMax_const]

omit [Fintype A] [Nonempty A] [Fintype B] [Nonempty B] in
theorem mixedSec₂_null (S₁ : Finset A) (S₂ : Finset B)
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}] :
    mixedSec₂ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) S₁ S₂ = 0 := by
  unfold mixedSec₂ simplexEU₂ TwoPlayerGame.null
  simp [finMin_const, cMax_const]

theorem mixedMaximin₁_null :
    mixedMaximin₁ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) = 0 := by
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  exact mixedSec₁_null _ _

theorem mixedMaximin₂_null :
    mixedMaximin₂ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) = 0 := by
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  exact mixedSec₂_null _ _

theorem mixedIesdsFixMixedSec₁_null :
    mixedIesdsFixMixedSec₁ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) = 0 := by
  let : Nonempty {a // a ∈ (mixedIesdsSets (TwoPlayerGame.null : TwoPlayerGame A B ℝ)
      (Fintype.card A + Fintype.card B)).1} :=
    (mixedIesdsSets_nonempty _ _).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets (TwoPlayerGame.null : TwoPlayerGame A B ℝ)
      (Fintype.card A + Fintype.card B)).2} :=
    (mixedIesdsSets_nonempty _ _).2.to_subtype
  exact mixedSec₁_null _ _

theorem mixedIesdsFixMixedSec₂_null :
    mixedIesdsFixMixedSec₂ (TwoPlayerGame.null : TwoPlayerGame A B ℝ) = 0 := by
  let : Nonempty {a // a ∈ (mixedIesdsSets (TwoPlayerGame.null : TwoPlayerGame A B ℝ)
      (Fintype.card A + Fintype.card B)).1} :=
    (mixedIesdsSets_nonempty _ _).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets (TwoPlayerGame.null : TwoPlayerGame A B ℝ)
      (Fintype.card A + Fintype.card B)).2} :=
    (mixedIesdsSets_nonempty _ _).2.to_subtype
  exact mixedSec₂_null _ _

/-- **Exact leaf-level mixed-dominance invariance (`mixedIesdsFixMixedFloor`, Player 1)**:
Adding *any* action strictly dominated by a finite mixed strategy — even a conditional hedged
threat with arbitrary collateral harm `p₂ b` — leaves **both** `mixedIesdsFixMixedSec₁` and
`mixedIesdsFixMixedSec₂` identically unchanged. -/
theorem mixedIesdsFixMixedFloor_addAction₁_mixedDom (G : TwoPlayerGame A B ℝ) (p₁ p₂ : B → ℝ)
    (hdom : ∃ σ₀ : FinDist A ℝ Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b) :
    mixedIesdsFixMixedSec₁ (addAction₁ G p₁ p₂) = mixedIesdsFixMixedSec₁ G ∧
    mixedIesdsFixMixedSec₂ (addAction₁ G p₁ p₂) = mixedIesdsFixMixedSec₂ G := by
  classical
  obtain ⟨hA, hB⟩ := mixedIesdsFix_addAction₁_mixedDom G p₁ p₂ hdom
  let G' := addAction₁ G p₁ p₂
  let : Nonempty {a // a ∈ (mixedIesdsFix G).1} :=
    (mixedIesdsSets_nonempty G _).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsFix G).2} :=
    (mixedIesdsSets_nonempty G _).2.to_subtype
  let : Nonempty {x // x ∈ (mixedIesdsFix G').1} :=
    (mixedIesdsSets_nonempty G' _).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsFix G').2} :=
    (mixedIesdsSets_nonempty G' _).2.to_subtype
  have hA_sub : (mixedIesdsFix G').1 ⊆ (mixedIesdsFix G).1.image some := le_of_eq hA
  have hA_sup : (mixedIesdsFix G).1.image some ⊆ (mixedIesdsFix G').1 := le_of_eq hA.symm
  constructor
  · change mixedSec₁ G' (mixedIesdsFix G').1 (mixedIesdsFix G').2 =
      mixedSec₁ G (mixedIesdsFix G).1 (mixedIesdsFix G).2
    apply le_antisymm
    · refine mixedSec₁_le_of_forall_finDist G' _ _ fun σ' => ?_
      have hle : finMin (fun b : {b // b ∈ (mixedIesdsFix G).2} =>
          simplexEU₁ G (σ'.unmapSome hA_sub).toSimplex b.1) ≤
          mixedSec₁ G (mixedIesdsFix G).1 (mixedIesdsFix G).2 :=
        le_cMax (continuous_min_simplexEU₁ G _ _) (σ'.unmapSome hA_sub).toSimplex
      obtain ⟨⟨b, hb⟩, hmin⟩ := finMin_exists
        (fun b : {b // b ∈ (mixedIesdsFix G).2} =>
          simplexEU₁ G (σ'.unmapSome hA_sub).toSimplex b.1)
      refine ⟨b, hB.symm ▸ hb, ?_⟩
      rw [← eu₁_unmapSome G p₁ p₂ hA_sub σ' b, ← simplexEU₁_toSimplex, ← hmin]
      exact hle
    · refine mixedSec₁_le_of_forall_finDist G _ _ fun σ => ?_
      let σ' : FinDist (Option A) ℝ (mixedIesdsFix G').1 := σ.mapSome.mono hA_sup
      have hle : finMin (fun b : {b // b ∈ (mixedIesdsFix G').2} =>
          simplexEU₁ G' σ'.toSimplex b.1) ≤
          mixedSec₁ G' (mixedIesdsFix G').1 (mixedIesdsFix G').2 :=
        le_cMax (continuous_min_simplexEU₁ G' _ _) σ'.toSimplex
      obtain ⟨⟨b, hb'⟩, hmin⟩ := finMin_exists
        (fun b : {b // b ∈ (mixedIesdsFix G').2} => simplexEU₁ G' σ'.toSimplex b.1)
      refine ⟨b, hB ▸ hb', ?_⟩
      have heq : eu₁ G σ b = simplexEU₁ G' σ'.toSimplex b := by
        rw [simplexEU₁_toSimplex]
        dsimp only [σ']
        rw [eu₁_mono, eu₁_mapSome]
      rw [heq, ← hmin]
      exact hle
  · change mixedSec₂ G' (mixedIesdsFix G').1 (mixedIesdsFix G').2 =
      mixedSec₂ G (mixedIesdsFix G).1 (mixedIesdsFix G).2
    apply le_antisymm
    · refine mixedSec₂_le_of_forall_finDist G' _ _ fun τ' => ?_
      let τ : FinDist B ℝ (mixedIesdsFix G).2 := τ'.mono (le_of_eq hB)
      have hle : finMin (fun a : {a // a ∈ (mixedIesdsFix G).1} =>
          simplexEU₂ G a.1 τ.toSimplex) ≤
          mixedSec₂ G (mixedIesdsFix G).1 (mixedIesdsFix G).2 :=
        le_cMax (continuous_min_simplexEU₂ G _ _) τ.toSimplex
      obtain ⟨⟨a, ha⟩, hmin⟩ := finMin_exists
        (fun a : {a // a ∈ (mixedIesdsFix G).1} => simplexEU₂ G a.1 τ.toSimplex)
      refine ⟨some a, hA_sup (Finset.mem_image_of_mem some ha), ?_⟩
      have heq : eu₂ G' (some a) τ' = simplexEU₂ G a τ.toSimplex := by
        rw [simplexEU₂_toSimplex]
        dsimp only [τ]
        have hmono := eu₂_mono G' (le_of_eq hB) (some a) τ'
        exact hmono.symm
      rw [heq, ← hmin]
      exact hle
    · refine mixedSec₂_le_of_forall_finDist G _ _ fun τ => ?_
      let τ' : FinDist B ℝ (mixedIesdsFix G').2 := τ.mono (le_of_eq hB.symm)
      have hle : finMin (fun x : {x // x ∈ (mixedIesdsFix G').1} =>
          simplexEU₂ G' x.1 τ'.toSimplex) ≤
          mixedSec₂ G' (mixedIesdsFix G').1 (mixedIesdsFix G').2 :=
        le_cMax (continuous_min_simplexEU₂ G' _ _) τ'.toSimplex
      obtain ⟨⟨x, hx'⟩, hmin⟩ := finMin_exists
        (fun x : {x // x ∈ (mixedIesdsFix G').1} => simplexEU₂ G' x.1 τ'.toSimplex)
      rcases Finset.mem_image.mp (hA_sub hx') with ⟨a, ha, rfl⟩
      refine ⟨a, ha, ?_⟩
      have heq : eu₂ G a τ = simplexEU₂ G' (some a) τ'.toSimplex := by
        rw [simplexEU₂_toSimplex]
        dsimp only [τ']
        exact (eu₂_mono G' (le_of_eq hB.symm) (some a) τ).symm
      rw [heq, ← hmin]
      exact hle

/-- If the added mixture-dominated action creates no new surplus, then `maxSurplus` and the
entire `mixedIesdsFixMixedFloor` split outcome are invariant. -/
theorem mixedIesdsFixMixedFloor_addAction₁_nonSurplus_invariant (G : TwoPlayerGame A B ℝ)
    (p₁ p₂ : B → ℝ)
    (hdom : ∃ σ₀ : FinDist A ℝ Finset.univ, ∀ b : B, p₁ b < eu₁ G σ₀ b)
    (hsurp : ∀ b : B, p₁ b + p₂ b ≤ maxSurplus G) :
    maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G ∧
    (PreContact.trivial (addAction₁ G p₁ p₂)).splitOutcomeF mixedIesdsFixMixedFloor () () =
      (PreContact.trivial G).splitOutcomeF mixedIesdsFixMixedFloor () () := by
  have hM : maxSurplus (addAction₁ G p₁ p₂) = maxSurplus G :=
    (mixedIesdsFixFloor_addAction₁_nonSurplus_invariant G p₁ p₂ hdom hsurp).1
  obtain ⟨h1, h2⟩ := mixedIesdsFixMixedFloor_addAction₁_mixedDom G p₁ p₂ hdom
  refine ⟨hM, ?_⟩
  rw [splitOutcomeF_trivial, splitOutcomeF_trivial]
  change (mixedIesdsFixMixedSec₁ _ +
            (maxSurplus _ - mixedIesdsFixMixedSec₁ _ - mixedIesdsFixMixedSec₂ _) / 2,
          mixedIesdsFixMixedSec₂ _ +
            (maxSurplus _ - mixedIesdsFixMixedSec₁ _ - mixedIesdsFixMixedSec₂ _) / 2) =
         (mixedIesdsFixMixedSec₁ G +
            (maxSurplus G - mixedIesdsFixMixedSec₁ G - mixedIesdsFixMixedSec₂ G) / 2,
          mixedIesdsFixMixedSec₂ G +
            (maxSurplus G - mixedIesdsFixMixedSec₁ G - mixedIesdsFixMixedSec₂ G) / 2)
  rw [hM, h1, h2]

end MixedMonotonicity

/-! ### §3 Mixed-Essential Benchmarks & Separations -/

section Benchmarks

/-! #### 3.1 Hedged-Threat Game (`hedgedThreatGame v h d`) -/

theorem eu₂_matchingBase_half (v : ℝ) (a : Bool) :
    eu₂ (matchingBase v) a (halfBoolDist : FinDist Bool ℝ Finset.univ) = v / 2 := by
  unfold eu₂ halfBoolDist matchingBase
  rw [Fintype.sum_bool]
  cases a <;> simp <;> ring

/-- Exact mixed maximin on `matchingBase v` (`v > 0`): `(v / 2, v / 2)`. -/
theorem matchingBase_mixedMaximin (v : ℝ) (hv : 0 < v) :
    mixedMaximin₁ (matchingBase v) = v / 2 ∧
    mixedMaximin₂ (matchingBase v) = v / 2 := by
  let : Nonempty {a : Bool // a ∈ (Finset.univ : Finset Bool)} := ⟨⟨true, Finset.mem_univ _⟩⟩
  constructor
  · apply le_antisymm
    · refine mixedSec₁_le_of_forall_finDist (matchingBase v) _ _ fun σ => ?_
      have hsum : σ.w true + σ.w false = 1 := by
        have h := σ.sum_eq_one
        rwa [Fintype.sum_bool] at h
      have ht : eu₁ (matchingBase v) σ true = σ.w true * v := by
        unfold eu₁ matchingBase; rw [Fintype.sum_bool]; simp
      have hf : eu₁ (matchingBase v) σ false = σ.w false * v := by
        unfold eu₁ matchingBase; rw [Fintype.sum_bool]; simp
      by_cases hle : σ.w true ≤ 1 / 2
      · exact ⟨true, Finset.mem_univ _, by rw [ht]; nlinarith⟩
      · exact ⟨false, Finset.mem_univ _, by rw [hf]; nlinarith⟩
    · exact le_mixedSec₁_of_finDist (matchingBase v) _ _ halfBoolDist fun b _ => by
        rw [eu₁_matchingBase_half]
  · apply le_antisymm
    · refine mixedSec₂_le_of_forall_finDist (matchingBase v) _ _ fun τ => ?_
      have hsum : τ.w true + τ.w false = 1 := by
        have h := τ.sum_eq_one
        rwa [Fintype.sum_bool] at h
      have ht : eu₂ (matchingBase v) true τ = τ.w false * v := by
        unfold eu₂ matchingBase; rw [Fintype.sum_bool]; simp
      have hf : eu₂ (matchingBase v) false τ = τ.w true * v := by
        unfold eu₂ matchingBase; rw [Fintype.sum_bool]; simp
      by_cases hle : τ.w false ≤ 1 / 2
      · exact ⟨true, Finset.mem_univ _, by rw [ht]; nlinarith⟩
      · exact ⟨false, Finset.mem_univ _, by rw [hf]; nlinarith⟩
    · exact le_mixedSec₂_of_finDist (matchingBase v) _ _ halfBoolDist fun a _ => by
        rw [eu₂_matchingBase_half]

/-- Helper: equal surviving sets yield equal `mixedSec₁` and `mixedSec₂`. -/
theorem mixedSec₁_eq_of_sets_eq {A B : Type*}
    (G : TwoPlayerGame A B ℝ) {S₁ S₁' : Finset A} {S₂ S₂' : Finset B}
    (h1 : S₁ = S₁') (h2 : S₂ = S₂')
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}]
    [Nonempty {a // a ∈ S₁'}] [Nonempty {b // b ∈ S₂'}] :
    mixedSec₁ G S₁ S₂ = mixedSec₁ G S₁' S₂' := by
  subst h1; subst h2; rfl

theorem mixedSec₂_eq_of_sets_eq {A B : Type*}
    (G : TwoPlayerGame A B ℝ) {S₁ S₁' : Finset A} {S₂ S₂' : Finset B}
    (h1 : S₁ = S₁') (h2 : S₂ = S₂')
    [Nonempty {a // a ∈ S₁}] [Nonempty {b // b ∈ S₂}]
    [Nonempty {a // a ∈ S₁'}] [Nonempty {b // b ∈ S₂'}] :
    mixedSec₂ G S₁ S₂ = mixedSec₂ G S₁' S₂' := by
  subst h1; subst h2; rfl

theorem mixedIesdsMixedSec₁_eq_mixedMaximin₁_of_univ {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B ℝ) {k : ℕ}
    (h : mixedIesdsSets G k = (Finset.univ, Finset.univ)) :
    mixedIesdsMixedSec₁ G k = mixedMaximin₁ G := by
  let : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  exact mixedSec₁_eq_of_sets_eq G (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem mixedIesdsMixedSec₂_eq_mixedMaximin₂_of_univ {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B ℝ) {k : ℕ}
    (h : mixedIesdsSets G k = (Finset.univ, Finset.univ)) :
    mixedIesdsMixedSec₂ G k = mixedMaximin₂ G := by
  let : Nonempty {a // a ∈ (mixedIesdsSets G k).1} :=
    (mixedIesdsSets_nonempty G k).1.to_subtype
  let : Nonempty {b // b ∈ (mixedIesdsSets G k).2} :=
    (mixedIesdsSets_nonempty G k).2.to_subtype
  let : Nonempty {a : A // a ∈ (Finset.univ : Finset A)} :=
    ⟨⟨Classical.arbitrary A, Finset.mem_univ _⟩⟩
  let : Nonempty {b : B // b ∈ (Finset.univ : Finset B)} :=
    ⟨⟨Classical.arbitrary B, Finset.mem_univ _⟩⟩
  exact mixedSec₂_eq_of_sets_eq G (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem matchingBase_mixedIesdsFixMixed (v : ℝ) (hv : 0 < v) :
    mixedIesdsFixMixedSec₁ (matchingBase v) = v / 2 ∧
    mixedIesdsFixMixedSec₂ (matchingBase v) = v / 2 ∧
    (PreContact.trivial (matchingBase v)).splitOutcomeF mixedIesdsFixMixedFloor () () =
      (v / 2, v / 2) := by
  have hfix : mixedIesdsSets (matchingBase v) (Fintype.card Bool + Fintype.card Bool) =
      (Finset.univ, Finset.univ) :=
    matchingBase_mixedIesdsSets_eq_univ v hv _
  have h1 : mixedIesdsFixMixedSec₁ (matchingBase v) = v / 2 :=
    (mixedIesdsMixedSec₁_eq_mixedMaximin₁_of_univ (matchingBase v) hfix).trans
      (matchingBase_mixedMaximin v hv).1
  have h2 : mixedIesdsFixMixedSec₂ (matchingBase v) = v / 2 :=
    (mixedIesdsMixedSec₂_eq_mixedMaximin₂_of_univ (matchingBase v) hfix).trans
      (matchingBase_mixedMaximin v hv).2
  refine ⟨h1, h2, ?_⟩
  rw [splitOutcomeF_trivial]
  dsimp only [mixedIesdsFixMixedFloor]
  rw [matchingBase_maxSurplus, h1, h2]
  ext <;> ring

/-- **Resolution of `hedgedThreat_pure_vs_mixed_security` on `hedgedThreatGame v h d`**:
With `0 < h`, `2 * h < v`, `0 < d`:
* `mixedIesdsFixMixedSec₁ = v / 2` and `mixedIesdsFixMixedSec₂ = v / 2`,
* `G.security₁ = h < v / 2 = mixedIesdsFixMixedSec₁ G` (monotonicity strictly restored!),
* `mixedMaximin₂ G = -d < v / 2 = mixedIesdsFixMixedSec₂ G` (mixed maximin *without* IESDS still
  falls prey to the threat `d`, whereas `mixedIesdsFixMixedFloor` eliminates `d` completely),
* `splitOutcomeF mixedIesdsFixMixedFloor = (v / 2, v / 2)`. -/
theorem hedgedThreatGame_mixedIesdsFixMixed (v h d : ℝ)
    (hh : 0 < h) (hhv : 2 * h < v) (hd : 0 < d) :
    let G := hedgedThreatGame v h d
    mixedIesdsFixMixedSec₁ G = v / 2 ∧
    mixedIesdsFixMixedSec₂ G = v / 2 ∧
    G.security₁ = h ∧
    G.security₁ < mixedIesdsFixMixedSec₁ G ∧
    mixedMaximin₂ G = -d ∧
    mixedMaximin₂ G < mixedIesdsFixMixedSec₂ G ∧
    (PreContact.trivial G).splitOutcomeF mixedIesdsFixMixedFloor () () = (v / 2, v / 2) := by
  intro G
  have hv : 0 < v := by linarith
  have hdom : ∃ σ₀ : FinDist Bool ℝ Finset.univ, ∀ b : Bool,
      h < eu₁ (matchingBase v) σ₀ b :=
    ⟨halfBoolDist, fun b => by rw [eu₁_matchingBase_half]; linarith⟩
  have hsurp : ∀ b : Bool, h + -d ≤ maxSurplus (matchingBase v) := fun _ => by
    rw [matchingBase_maxSurplus]; linarith
  obtain ⟨h1, h2⟩ := mixedIesdsFixMixedFloor_addAction₁_mixedDom (matchingBase v)
    (fun _ => h) (fun _ => -d) hdom
  obtain ⟨_, hsplit⟩ := mixedIesdsFixMixedFloor_addAction₁_nonSurplus_invariant (matchingBase v)
    (fun _ => h) (fun _ => -d) hdom hsurp
  obtain ⟨hb1, hb2, hbsplit⟩ := matchingBase_mixedIesdsFixMixed v hv
  have hsec1 : G.security₁ = h := by
    have hpure := (hedgedThreatGame_pure_iesdsFix v h d hh hhv hd).1
    have hsets0 : iesdsSets G 0 = iesdsFix G := by
      have h0 : iesdsSets G 0 = (Finset.univ, Finset.univ) := rfl
      rw [h0, iesdsFix, hedgedThreatGame_pure_iesdsSets v h d hh hhv]
    rw [← iesdsSec₁_zero, iesdsSec₁_eq_of_sets_eq G hsets0]
    exact hpure
  have hmix2 : mixedMaximin₂ G = -d := by
    let : Nonempty {x : Option Bool // x ∈ (Finset.univ : Finset (Option Bool))} :=
      ⟨⟨none, Finset.mem_univ _⟩⟩
    let : Nonempty {b : Bool // b ∈ (Finset.univ : Finset Bool)} :=
      ⟨⟨true, Finset.mem_univ _⟩⟩
    apply le_antisymm
    · refine mixedSec₂_le_of_forall_finDist G _ _ fun τ => ?_
      refine ⟨none, Finset.mem_univ _, ?_⟩
      unfold eu₂
      have heq : ∑ b : Bool, τ.w b * G.u₂ none b = (∑ b : Bool, τ.w b) * (-d) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => rfl
      rw [heq, τ.sum_eq_one, one_mul]
    · refine le_mixedSec₂_of_finDist G _ _ (FinDist.dirac true (Finset.mem_univ true)) fun x _ => ?_
      rw [eu₂_dirac]
      cases x with
      | none => simp [G, hedgedThreatGame, addAction₁]
      | some a =>
        cases a <;> simp [G, hedgedThreatGame, addAction₁, matchingBase] <;> linarith
  have hG1 : mixedIesdsFixMixedSec₁ G = v / 2 := h1.trans hb1
  have hG2 : mixedIesdsFixMixedSec₂ G = v / 2 := h2.trans hb2
  refine ⟨hG1, hG2, hsec1, ?_, hmix2, ?_, hsplit.trans hbsplit⟩
  · rw [hsec1, hG1]; linarith
  · rw [hmix2, hG2]; linarith

/-! #### 3.2 Matching Pennies (`mpGame`) -/

/-- Classic zero-sum 2×2 Matching Pennies: `+1 / -1` on match, `-1 / +1` on mismatch. -/
def mpGame : TwoPlayerGame Bool Bool ℝ where
  u₁ a b := if a = b then 1 else -1
  u₂ a b := if a = b then -1 else 1

theorem mpGame_security :
    mpGame.security₁ = -1 ∧ mpGame.security₂ = -1 := by
  constructor
  · unfold TwoPlayerGame.security₁
    apply le_antisymm
    · refine finMax_le_iff.mpr fun a => ?_
      refine le_trans (finMin_le (fun b => mpGame.u₁ a b) (!a)) ?_
      cases a <;> simp [mpGame]
    · refine le_trans ?_ (le_finMax (fun a => finMin fun b => mpGame.u₁ a b) true)
      refine le_finMin_iff.mpr fun b => ?_
      cases b <;> norm_num [mpGame]
  · unfold TwoPlayerGame.security₂
    apply le_antisymm
    · refine finMax_le_iff.mpr fun b => ?_
      refine le_trans (finMin_le (fun a => mpGame.u₂ a b) b) ?_
      cases b <;> simp [mpGame]
    · refine le_trans ?_ (le_finMax (fun b => finMin fun a => mpGame.u₂ a b) true)
      refine le_finMin_iff.mpr fun a => ?_
      cases a <;> norm_num [mpGame]

theorem mpGame_mixedMaximin :
    mixedMaximin₁ mpGame = 0 ∧ mixedMaximin₂ mpGame = 0 := by
  let : Nonempty {a : Bool // a ∈ (Finset.univ : Finset Bool)} := ⟨⟨true, Finset.mem_univ _⟩⟩
  constructor
  · apply le_antisymm
    · refine mixedSec₁_le_of_forall_finDist mpGame _ _ fun σ => ?_
      have hsum : σ.w true + σ.w false = 1 := by
        have h := σ.sum_eq_one; rwa [Fintype.sum_bool] at h
      have ht : eu₁ mpGame σ true = σ.w true - σ.w false := by
        unfold eu₁ mpGame; rw [Fintype.sum_bool]; simp; ring
      have hf : eu₁ mpGame σ false = σ.w false - σ.w true := by
        unfold eu₁ mpGame; rw [Fintype.sum_bool]; simp; ring
      by_cases hle : σ.w true ≤ σ.w false
      · exact ⟨true, Finset.mem_univ _, by linarith⟩
      · exact ⟨false, Finset.mem_univ _, by linarith⟩
    · refine le_mixedSec₁_of_finDist mpGame _ _ halfBoolDist fun b _ => ?_
      unfold eu₁ halfBoolDist mpGame
      rw [Fintype.sum_bool]
      cases b <;> norm_num
  · apply le_antisymm
    · refine mixedSec₂_le_of_forall_finDist mpGame _ _ fun τ => ?_
      have hsum : τ.w true + τ.w false = 1 := by
        have h := τ.sum_eq_one; rwa [Fintype.sum_bool] at h
      have ht : eu₂ mpGame true τ = τ.w false - τ.w true := by
        unfold eu₂ mpGame; rw [Fintype.sum_bool]; simp; ring
      have hf : eu₂ mpGame false τ = τ.w true - τ.w false := by
        unfold eu₂ mpGame; rw [Fintype.sum_bool]; simp; ring
      by_cases hle : τ.w false ≤ τ.w true
      · exact ⟨true, Finset.mem_univ _, by linarith⟩
      · exact ⟨false, Finset.mem_univ _, by linarith⟩
    · refine le_mixedSec₂_of_finDist mpGame _ _ halfBoolDist fun a _ => ?_
      unfold eu₂ halfBoolDist mpGame
      rw [Fintype.sum_bool]
      cases a <;> norm_num

theorem mpGame_mixedIesdsSets (k : ℕ) :
    mixedIesdsSets mpGame k = (Finset.univ, Finset.univ) := by
  induction k with
  | zero => rfl
  | succ m ih =>
    change (mixedUndomStep₁ mpGame (mixedIesdsSets mpGame m).1 (mixedIesdsSets mpGame m).2,
            mixedUndomStep₂ mpGame (mixedIesdsSets mpGame m).1 (mixedIesdsSets mpGame m).2) =
      (Finset.univ, Finset.univ)
    rw [ih]
    refine Prod.ext ?_ ?_
    · ext a
      rw [mem_mixedUndomStep₁_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨σ, hlt⟩
      have hle : eu₁ mpGame σ a ≤ 1 :=
        eu₁_le_of_le mpGame σ a 1 fun a' _ => by cases a <;> cases a' <;> norm_num [mpGame]
      have h := hlt a (Finset.mem_univ a)
      have heq : mpGame.u₁ a a = 1 := by simp [mpGame]
      linarith
    · ext b
      rw [mem_mixedUndomStep₂_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨τ, hlt⟩
      have hle : eu₂ mpGame (!b) τ ≤ 1 :=
        eu₂_le_of_le mpGame (!b) τ 1 fun b' _ => by cases b <;> cases b' <;> norm_num [mpGame]
      have h := hlt (!b) (Finset.mem_univ (!b))
      have heq : mpGame.u₂ (!b) b = 1 := by cases b <;> simp [mpGame]
      linarith

/-- **Matching Pennies separation**: pure maximin is `(-1, -1)`, while mixed maximin and
`mixedIesdsFixMixedSec` both equal `(0, 0)`. -/
theorem mpGame_mixedIesdsFixMixed :
    mpGame.security₁ = -1 ∧
    mpGame.security₂ = -1 ∧
    mixedMaximin₁ mpGame = 0 ∧
    mixedMaximin₂ mpGame = 0 ∧
    mixedIesdsFixMixedSec₁ mpGame = 0 ∧
    mixedIesdsFixMixedSec₂ mpGame = 0 := by
  have hfix := mpGame_mixedIesdsSets (Fintype.card Bool + Fintype.card Bool)
  have h1 : mixedIesdsFixMixedSec₁ mpGame = 0 :=
    (mixedIesdsMixedSec₁_eq_mixedMaximin₁_of_univ mpGame hfix).trans mpGame_mixedMaximin.1
  have h2 : mixedIesdsFixMixedSec₂ mpGame = 0 :=
    (mixedIesdsMixedSec₂_eq_mixedMaximin₂_of_univ mpGame hfix).trans mpGame_mixedMaximin.2
  exact ⟨mpGame_security.1, mpGame_security.2, mpGame_mixedMaximin.1, mpGame_mixedMaximin.2, h1, h2⟩

/-! #### 3.3 Inspector / Auditing Deterrence Game (`inspectorGame v c p`) -/

/-- **2×2 Inspector / Auditing Deterrence Game** (`0 < c < v < p`):
* Player 1: `false` = comply, `true` = cheat.
* Player 2: `false` = ignore, `true` = inspect.
* Payoffs:
  - `(comply, ignore) ↦ (0, 0)`
  - `(comply, inspect) ↦ (0, -c)`
  - `(cheat, ignore) ↦ (v, -v)`
  - `(cheat, inspect) ↦ (v - p, p - c)` (fine `p` collected by inspector, minus audit cost `c`). -/
def inspectorGame (v c p : ℝ) : TwoPlayerGame Bool Bool ℝ where
  u₁
    | false, _ => 0
    | true, false => v
    | true, true => v - p
  u₂
    | false, false => 0
    | false, true => -c
    | true, false => -v
    | true, true => p - c

theorem inspectorGame_security (v c p : ℝ) (hc : 0 < c) (hcv : c < v) (hvp : v < p) :
    (inspectorGame v c p).security₁ = 0 ∧
    (inspectorGame v c p).security₂ = -c := by
  constructor
  · unfold TwoPlayerGame.security₁
    apply le_antisymm
    · refine finMax_le_iff.mpr fun a => ?_
      cases a with
      | false =>
        exact le_trans (finMin_le (fun b => (inspectorGame v c p).u₁ false b) false) (by
          simp [inspectorGame])
      | true =>
        refine le_trans (finMin_le (fun b => (inspectorGame v c p).u₁ true b) true) ?_
        simp [inspectorGame]; linarith
    · refine le_trans ?_ (le_finMax (fun a => finMin fun b => (inspectorGame v c p).u₁ a b) false)
      refine le_finMin_iff.mpr fun b => ?_
      cases b <;> simp [inspectorGame]
  · unfold TwoPlayerGame.security₂
    apply le_antisymm
    · refine finMax_le_iff.mpr fun b => ?_
      cases b with
      | false =>
        refine le_trans (finMin_le (fun a => (inspectorGame v c p).u₂ a false) true) ?_
        simp [inspectorGame]; linarith
      | true =>
        exact le_trans (finMin_le (fun a => (inspectorGame v c p).u₂ a true) false) (by
          simp [inspectorGame])
    · refine le_trans ?_ (le_finMax (fun b => finMin fun a => (inspectorGame v c p).u₂ a b) true)
      refine le_finMin_iff.mpr fun a => ?_
      cases a
      · simp [inspectorGame]
      · simp [inspectorGame]; linarith

/-- Exact mixed maximin on `inspectorGame v c p` (`0 < c < v < p`):
* Player 1's mixed maximin remains `0` (cheating with positive probability loses against `inspect`).
* Player 2's mixed maximin rises strictly from `-c` to `-c * v / (v + p)` by auditing with
  probability `v / (v + p)`! -/
theorem inspectorGame_mixedMaximin (v c p : ℝ) (hc : 0 < c) (hcv : c < v) (hvp : v < p) :
    mixedMaximin₁ (inspectorGame v c p) = 0 ∧
    mixedMaximin₂ (inspectorGame v c p) = -c * v / (v + p) := by
  let G := inspectorGame v c p
  let : Nonempty {a : Bool // a ∈ (Finset.univ : Finset Bool)} := ⟨⟨true, Finset.mem_univ _⟩⟩
  have hvp_pos : 0 < v + p := by linarith
  constructor
  · apply le_antisymm
    · refine mixedSec₁_le_of_forall_finDist G _ _ fun σ => ?_
      refine ⟨true, Finset.mem_univ _, ?_⟩
      unfold eu₁ G inspectorGame
      rw [Fintype.sum_bool]
      have hnonneg : 0 ≤ σ.w true := σ.nonneg true
      nlinarith
    · refine le_mixedSec₁_of_finDist G _ _
        (FinDist.dirac false (Finset.mem_univ false)) fun b _ => ?_
      rw [eu₁_dirac]
      cases b <;> simp [G, inspectorGame]
  · apply le_antisymm
    · refine mixedSec₂_le_of_forall_finDist G _ _ fun τ => ?_
      have hsum : τ.w true + τ.w false = 1 := by
        have h := τ.sum_eq_one; rwa [Fintype.sum_bool] at h
      have hcomply : eu₂ G false τ = -c * τ.w true := by
        unfold eu₂ G inspectorGame; rw [Fintype.sum_bool]; ring
      have hcheat : eu₂ G true τ = -v * τ.w false + (p - c) * τ.w true := by
        unfold eu₂ G inspectorGame; rw [Fintype.sum_bool]; ring
      -- Convex combination with weights `(v + p - c)/(v + p)` on comply and `c/(v + p)` on cheat
      -- equals `-c * v / (v + p)` identically in `τ`:
      have hcomb : (v + p - c) * eu₂ G false τ + c * eu₂ G true τ = -c * v := by
        rw [hcomply, hcheat]
        have hwf : τ.w false = 1 - τ.w true := by linarith
        rw [hwf]
        ring
      by_cases hle : eu₂ G false τ ≤ -c * v / (v + p)
      · exact ⟨false, Finset.mem_univ _, hle⟩
      · refine ⟨true, Finset.mem_univ _, ?_⟩
        push Not at hle
        have h1 : -c * v / (v + p) * (v + p) = -c * v := div_mul_cancel₀ _ hvp_pos.ne'
        have h2 : (v + p - c) * (-c * v / (v + p)) < (v + p - c) * eu₂ G false τ :=
          mul_lt_mul_of_pos_left hle (by linarith)
        have h3 : c * eu₂ G true τ < c * (-c * v / (v + p)) := by
          have hid : (v + p - c) * (-c * v / (v + p)) + c * (-c * v / (v + p)) = -c * v := by
            have : (v + p - c) * (-c * v / (v + p)) + c * (-c * v / (v + p)) =
                (v + p) * (-c * v / (v + p)) := by ring
            rw [this, mul_div_cancel₀ _ hvp_pos.ne']
          linarith
        exact (lt_of_mul_lt_mul_left h3 hc.le).le
    · -- Witness audit distribution: inspect with probability `v / (v + p)`.
      let τStar : FinDist Bool ℝ Finset.univ :=
        { w := fun b => if b then v / (v + p) else p / (v + p)
          nonneg := fun b => by
            cases b
            · exact div_nonneg (by linarith) hvp_pos.le
            · exact div_nonneg (by linarith) hvp_pos.le
          support_subset := fun _ h => absurd (Finset.mem_univ _) h
          sum_eq_one := by
            rw [Fintype.sum_bool]
            simp only [Bool.false_eq_true, ↓reduceIte]
            rw [← add_div, div_self hvp_pos.ne'] }
      refine le_mixedSec₂_of_finDist G _ _ τStar fun a _ => ?_
      cases a with
      | false =>
        unfold eu₂ τStar G inspectorGame
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero]
        have : v / (v + p) * -c = -c * v / (v + p) := by ring
        linarith
      | true =>
        unfold eu₂ τStar G inspectorGame
        rw [Fintype.sum_bool]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have : v / (v + p) * (p - c) + p / (v + p) * -v = -c * v / (v + p) := by
          field_simp [hvp_pos.ne']
          ring
        linarith

theorem inspectorGame_mixedIesdsSets (v c p : ℝ) (hc : 0 < c) (hcv : c < v) (hvp : v < p)
    (k : ℕ) :
    mixedIesdsSets (inspectorGame v c p) k = (Finset.univ, Finset.univ) := by
  let G := inspectorGame v c p
  induction k with
  | zero => rfl
  | succ m ih =>
    change (mixedUndomStep₁ G (mixedIesdsSets G m).1 (mixedIesdsSets G m).2,
            mixedUndomStep₂ G (mixedIesdsSets G m).1 (mixedIesdsSets G m).2) =
      (Finset.univ, Finset.univ)
    rw [ih]
    refine Prod.ext ?_ ?_
    · ext a
      rw [mem_mixedUndomStep₁_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨σ, hlt⟩
      cases a with
      | false =>
        have hle : eu₁ G σ true ≤ 0 :=
          eu₁_le_of_le G σ true 0 fun a' _ => by
            cases a' <;> simp [G, inspectorGame]; linarith
        have h := hlt true (Finset.mem_univ true)
        have heq : G.u₁ false true = 0 := rfl
        rw [heq] at h
        linarith
      | true =>
        have hle : eu₁ G σ false ≤ v :=
          eu₁_le_of_le G σ false v fun a' _ => by
            cases a' <;> simp [G, inspectorGame]; linarith
        have h := hlt false (Finset.mem_univ false)
        have heq : G.u₁ true false = v := rfl
        rw [heq] at h
        linarith
    · ext b
      rw [mem_mixedUndomStep₂_iff]
      simp only [Finset.mem_univ, true_and, iff_true]
      rintro ⟨τ, hlt⟩
      cases b with
      | false =>
        have hle : eu₂ G false τ ≤ 0 :=
          eu₂_le_of_le G false τ 0 fun b' _ => by
            cases b' <;> simp [G, inspectorGame]; linarith
        have h := hlt false (Finset.mem_univ false)
        have heq : G.u₂ false false = 0 := rfl
        rw [heq] at h
        linarith
      | true =>
        have hle : eu₂ G true τ ≤ p - c :=
          eu₂_le_of_le G true τ (p - c) fun b' _ => by
            cases b' <;> simp [G, inspectorGame]; linarith
        have h := hlt true (Finset.mem_univ true)
        have heq : G.u₂ true true = p - c := rfl
        rw [heq] at h
        linarith

/-- **Auditing deterrence separation**: on `inspectorGame v c p` (`0 < c < v < p`), mixed maximin
and `mixedIesdsFixMixedSec` strictly improve Player 2's security over pure maximin
(`-c < -c * v / (v + p)`), cutting audit cost by the deterrence factor `v / (v + p)`. -/
theorem inspectorGame_mixed_beats_pure (v c p : ℝ) (hc : 0 < c) (hcv : c < v) (hvp : v < p) :
    let G := inspectorGame v c p
    G.security₁ = 0 ∧
    G.security₂ = -c ∧
    mixedMaximin₁ G = 0 ∧
    mixedMaximin₂ G = -c * v / (v + p) ∧
    mixedIesdsFixMixedSec₁ G = 0 ∧
    mixedIesdsFixMixedSec₂ G = -c * v / (v + p) ∧
    G.security₂ < mixedMaximin₂ G := by
  intro G
  have hfix := inspectorGame_mixedIesdsSets v c p hc hcv hvp
    (Fintype.card Bool + Fintype.card Bool)
  have hsec := inspectorGame_security v c p hc hcv hvp
  have hmix := inspectorGame_mixedMaximin v c p hc hcv hvp
  have h1 : mixedIesdsFixMixedSec₁ G = 0 :=
    (mixedIesdsMixedSec₁_eq_mixedMaximin₁_of_univ G hfix).trans hmix.1
  have h2 : mixedIesdsFixMixedSec₂ G = -c * v / (v + p) :=
    (mixedIesdsMixedSec₂_eq_mixedMaximin₂_of_univ G hfix).trans hmix.2
  have hlt : G.security₂ < mixedMaximin₂ G := by
    rw [hsec.2, hmix.2]
    have hvp_pos : 0 < v + p := by linarith
    rw [lt_div_iff₀ hvp_pos]
    nlinarith
  exact ⟨hsec.1, hsec.2, hmix.1, hmix.2, h1, h2, hlt⟩

end Benchmarks

end Rati.Bargaining
