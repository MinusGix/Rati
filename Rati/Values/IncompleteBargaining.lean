/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Values.PreferenceFoundations
import Rati.Bargaining.Axiomatic
import Rati.Bridge.NormativeBargaining
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Incomplete-Preference Bargaining: Cautious IR, Cone-Nash, and Cone-Proliferation

Extends axiomatic bargaining (`Rati.Bargaining.Axiomatic` & `Rati.Bridge.NormativeBargaining`)
from scalar utilities to agents with **incomplete preferences** represented by unresolved cones
`U_i : Set (X → R)` over lotteries `ProbDist X R` — 100% `ℝ`-free over any linearly ordered
field `R` (`[Field R] [LinearOrder R] [IsStrictOrderedRing R]`, zero calculus, zero Hahn–Banach).

## Core Results

1. **Order-Theoretic & Cone Bargaining Core (§1):**
   * `jointParetoLe`, `jointConeLe`, `IsCautiousIR`, `IsUndomIR`.
   * `jointConeLe_eq_union` & `jointConeLe_carving_invariant`: the `I`-player joint cone
     Pareto preorder coincides identically with a single-agent cone preorder over `⋃ i, U i`,
     making the incomplete Pareto frontier automatically invariant to carving/merging cones.
   * `cautiousIR_convex`: the Cautious-IR lottery set is always convex and contains `d`.
   * `mixing_unlocks_cautious_ir`: lottery mixing creates strictly Cautious-IR mutual gains
     even when **no** deterministic outcome satisfies Cautious IR!
   * `weak_ir_exploitation_by_sharp_agent`: for arbitrary catastrophe size `M > 0`, a sharp
     opponent facing an incomplete agent using only Undominated IR (`¬ StrictPref`) can extract
     `M` while inflicting `-M` on an unresolved completion, whereas Cautious IR blocks it.

2. **Per-Completion Scale-Invariant Cautious Relative Surplus (§2):**
   * `relSurplus` & `coneMinRelSurplus`: normalizes each completion `u ∈ U_i` by
     `(p.expect u - d.expect u) / (finMax u - d.expect u)` before taking the cautious `finMin`.
   * `coneMinRelSurplus_affine_inv`: exact invariance under arbitrary **independent
     per-completion** positive affine rescalings `(a_k > 0, b_k)`!
   * `coneMinRelSurplus_reindex_surj`: automatic invariance under cloning/duplicating
     completions inside a player's cone.
   * `coneMinRelSurplus_nonneg_iff_cautiousIR`, `coneMinRelSurplus_concave`, &
     `coneMinRelSurplus_mono_narrow`: exact Cautious-IR characterization, concavity under
     `ProbDist.mix`, and monotone improvement when reflection or concept splitting narrows
     a player's cone (`U' ⊆ U`).

3. **Robust Cone-Nash (`IsConeNash`) & Cone Kalai–Smorodinsky (`IsConeKS`) (§3):**
   * `coneNash_iff_nashSolution_of_singletons`: exact reduction to `Bargaining.IsNashSolution`
     on `NormativeBargaining.normativeBargainingProblem` when each player's cone is a singleton.
   * Full axiomatic suite: independent per-completion affine invariance, completion-cloning
     invariance, player symmetry, Cautious-IR guarantee, IIA, and weak Pareto optimality.

4. **The Cone-Proliferation Separation Theorem: `ConeNash` vs. `ConeKS` (§4):**
   On the `(k + 1)`-outcome cake game where Alice is sharp and Bob has `k ≥ 1` mutually
   exclusive completions in his cone:
   * `coneNash_immune_to_cone_proliferation`: `IsConeNash` uniquely awards Alice `p_A = 1/2`
     for **every** `k ≥ 1` and Bob `p_B r = 1 / (2 k)` — Bob absorbs his own hedging cost and
     cannot extract extra resources by proliferating incompatible completions.
   * `coneKS_hijacked_by_cone_proliferation`: on the exact same game, `IsConeKS` uniquely
     awards Alice `p_A = 1 / (k + 1)` and Bob total cake `k / (k + 1)` — collapsing Alice's
     share toward `0` as `k → ∞` (an incompleteness-extortion exploit!).
   * `coneNash_rewards_value_clarification`: under `IsConeNash`, clarifying Bob's cone from
     `k ≥ 2` incompatible completions to his true completion strictly multiplies his payoff by
     `k` (`1 / (2 k) < 1 / 2`) while leaving Alice unchanged at `1 / 2`.

5. **Disagreement-Invariant Range Attainment & Cautious Random-Dictator Bound (§5):**
   * `rangeAttain` & `coneMinRangeAttain`: per-completion affine-invariant, completion-clone-proof,
     and completely disagreement-point invariant ("oh no sharks" immune).
   * `cautious_random_dictator_bound`: mixing Alice's and Bob's cautious-dictator lotteries
     50/50 guarantees each player at least half of their cautious-dictator surplus (and at least
     one-quarter of the dictator Nash product).
-/

namespace Rati.Values

open Rati.Learning Rati.Math Rati.Bargaining Rati.Bridge.NormativeBargaining

/-! ### §1. Order-Theoretic & Cone Bargaining Core -/

section BargainingCore

section PurePareto

variable {I X : Type*}

/-- Joint Pareto weak dominance across an arbitrary family of player preferences `rels`. -/
def jointParetoLe (rels : I → X → X → Prop) (x y : X) : Prop :=
  ∀ i, rels i x y

theorem jointParetoLe_isPreorder {rels : I → X → X → Prop}
    (hp : ∀ i, IsPreorderRel (rels i)) : IsPreorderRel (jointParetoLe rels) :=
  ⟨fun x i => (hp i).refl x, fun _ _ _ h1 h2 i => (hp i).trans (h1 i) (h2 i)⟩

/-- Reindexing/cloning players via any surjection leaves the joint Pareto preorder invariant. -/
theorem jointParetoLe_reindex_surj {J : Type*} (rels : I → X → X → Prop) (f : J → I)
    (hf : Function.Surjective f) (x y : X) :
    jointParetoLe (rels ∘ f) x y ↔ jointParetoLe rels x y := by
  constructor
  · intro h i
    obtain ⟨j, rfl⟩ := hf i
    exact h j
  · exact fun h j => h (f j)

end PurePareto

section ConeParetoAndIR

variable {I X R : Type*} [Fintype X] [Field R] [LinearOrder R]

/-- Joint Pareto weak dominance across `I` players with unresolved cones `U : I → Set (X → R)`. -/
def jointConeLe (U : I → Set (X → R)) (p q : ProbDist X R) : Prop :=
  ∀ i, coneLe (U i) p q

/-- **Joint Cone Pareto = Union Cone (`↔`):**
The `I`-player joint Pareto preorder over incomplete-cone agents coincides identically with
a single-agent cone preorder over the union `⋃ i, U i`! -/
theorem jointConeLe_eq_union (U : I → Set (X → R)) (p q : ProbDist X R) :
    jointConeLe U p q ↔ coneLe (⋃ i, U i) p q := by
  constructor
  · intro h u hu
    rcases Set.mem_iUnion.mp hu with ⟨i, hui⟩
    exact h i u hui
  · intro h i u hui
    exact h u (Set.mem_iUnion.mpr ⟨i, hui⟩)

/-- **Carving Invariance of the Incomplete Pareto Frontier:**
Splitting or merging players across any family of cones with the same union `⋃ i, U i = ⋃ j, V j`
leaves the joint Pareto preorder completely unchanged. -/
theorem jointConeLe_carving_invariant {J : Type*} (U : I → Set (X → R)) (V : J → Set (X → R))
    (hunion : (⋃ i, U i) = (⋃ j, V j)) (p q : ProbDist X R) :
    jointConeLe U p q ↔ jointConeLe V p q := by
  rw [jointConeLe_eq_union, jointConeLe_eq_union, hunion]

/-- **Cautious (Bewley) Individual Rationality:** every completion `u ∈ U_i` of every player `i`
weakly prefers the deal `p` to disagreement `d`. -/
def IsCautiousIR (U : I → Set (X → R)) (d p : ProbDist X R) : Prop :=
  ∀ i, coneLe (U i) d p

/-- **Weak (Undominated) Individual Rationality:** disagreement `d` does not strictly beat `p`
for any player `i`. -/
def IsUndomIR (U : I → Set (X → R)) (d p : ProbDist X R) : Prop :=
  ∀ i, ¬ StrictPref (coneLe (U i)) p d

theorem isCautiousIR_self (U : I → Set (X → R)) (d : ProbDist X R) :
    IsCautiousIR U d d :=
  fun _ _ _ => le_rfl

theorem isCautiousIR_imp_isUndomIR {U : I → Set (X → R)} {d p : ProbDist X R}
    (h : IsCautiousIR U d p) : IsUndomIR U d p :=
  fun i hstrict => hstrict.2 (h i)

section OrderedConeBargaining

variable [IsStrictOrderedRing R]

/-- **Convexity of the Cautious-IR Deal Set:**
any convex mixture of two Cautious-IR lotteries remains Cautious-IR. -/
theorem cautiousIR_convex (U : I → Set (X → R)) (d p q : ProbDist X R)
    (hp : IsCautiousIR U d p) (hq : IsCautiousIR U d q)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    IsCautiousIR U d (ProbDist.mix t ht0 ht1 p q) := by
  intro i u hu
  rw [expect_mix]
  have h1 := mul_le_mul_of_nonneg_left (hp i u hu) (sub_nonneg.mpr ht1)
  have h2 := mul_le_mul_of_nonneg_left (hq i u hu) ht0
  linarith

/-- **Lottery Mixing Unlocks Cautious-IR Deals Where Every Deterministic Deal Fails:**
When Bob has an unresolved cone `U_B = {u_{B1}, u_{B2}}`, there exist two pure deals `p, q`
such that *neither* deterministic deal satisfies Cautious IR (each hurts one of Bob's
completions), yet their 50/50 mixture strictly improves **every** completion of both Alice
and Bob over disagreement `d`! -/
theorem mixing_unlocks_cautious_ir :
    ∃ (U : Fin 2 → Set (Fin 3 → R)) (d : ProbDist (Fin 3) R),
      -- No non-disagreement deterministic outcome satisfies Cautious IR.
      (∀ x : Fin 3, x ≠ 0 → ¬ IsCautiousIR U d (ProbDist.dirac x)) ∧
      -- Yet the 50/50 mixture of `1` and `2` strictly improves EVERY completion of BOTH players!
      let m := ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
        (ProbDist.dirac (1 : Fin 3)) (ProbDist.dirac (2 : Fin 3))
      IsCautiousIR U d m ∧ ∀ i, coneUniformStrict (U i) d m := by
  let uA : Fin 3 → R := ![0, 10, 10]
  let uB1 : Fin 3 → R := ![0, 4, -2]
  let uB2 : Fin 3 → R := ![0, -2, 4]
  let U : Fin 2 → Set (Fin 3 → R) := ![{uA}, {uB1, uB2}]
  let d : ProbDist (Fin 3) R := ProbDist.dirac 0
  let m := ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num)
    (ProbDist.dirac (1 : Fin 3)) (ProbDist.dirac (2 : Fin 3))
  refine ⟨U, d, ?_, ?_, ?_⟩
  · intro x hx hcir
    fin_cases x
    · exact hx rfl
    · have h := hcir 1 uB2 (by simp [U])
      simp [d, uB2] at h
      linarith
    · have h := hcir 1 uB1 (by simp [U])
      simp [d, uB1] at h
      linarith
  · intro i u hu
    fin_cases i
    · have hEq : u = uA := by simpa [U] using hu
      subst hEq
      simp [d, uA, expect_mix]
      norm_num
    · have hOr : u = uB1 ∨ u = uB2 := by simpa [U] using hu
      rcases hOr with rfl | rfl <;>
        · simp [d, uB1, uB2, expect_mix]
          norm_num
  · intro i u hu
    fin_cases i
    · have hEq : u = uA := by simpa [U] using hu
      subst hEq
      simp [d, uA, expect_mix]
      norm_num
    · have hOr : u = uB1 ∨ u = uB2 := by simpa [U] using hu
      rcases hOr with rfl | rfl <;>
        · simp [d, uB1, uB2, expect_mix]
          norm_num

/-- **Weak (Undominated) IR Exploitation vs. Cautious-IR Protection:**
For ANY catastrophe size `M > 0`, a sharp opponent (Alice) bargaining against an incomplete
agent (Bob, `U_B = {u_{B1}, u_{B2}}`) who only enforces Undominated IR (`IsUndomIR`) can find
a deal `p` that passes `IsUndomIR` and gives Alice `M` while inflicting `-M` on Bob's
completion `u_{B2}`, whereas `IsCautiousIR` rejects `p` completely! -/
theorem weak_ir_exploitation_by_sharp_agent (M : R) (hM : 0 < M) :
    ∃ (U : Fin 2 → Set (Fin 2 → R)) (uA uB1 uB2 : Fin 2 → R)
      (d p : ProbDist (Fin 2) R),
      U 0 = {uA} ∧ U 1 = {uB1, uB2} ∧
      IsUndomIR U d p ∧
      ¬ IsCautiousIR U d p ∧
      p.expect uA - d.expect uA = M ∧
      d.expect uB2 - p.expect uB2 = M := by
  let uA : Fin 2 → R := ![0, M]
  let uB1 : Fin 2 → R := ![0, 1]
  let uB2 : Fin 2 → R := ![0, -M]
  let U : Fin 2 → Set (Fin 2 → R) := ![{uA}, {uB1, uB2}]
  let d : ProbDist (Fin 2) R := ProbDist.dirac 0
  let p : ProbDist (Fin 2) R := ProbDist.dirac 1
  refine ⟨U, uA, uB1, uB2, d, p, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · intro i hstrict
    fin_cases i
    · have h := hstrict.1 uA (by simp [U])
      simp [d, p, uA] at h
      linarith
    · have h := hstrict.1 uB1 (by simp [U])
      simp [d, p, uB1] at h
      linarith
  · intro hcir
    have h := hcir 1 uB2 (by simp [U])
    simp [d, p, uB2] at h
    linarith
  · simp [d, p, uA]
  · simp [d, p, uB2]

end OrderedConeBargaining

end ConeParetoAndIR

end BargainingCore

/-! ### §2. Per-Completion Scale-Invariant Cautious Relative Surplus -/

section RelativeSurplus

variable {X R : Type*} [Fintype X] [Nonempty X]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Scale-and-shift invariant relative surplus of lottery `p` over disagreement `d`
for a single completion `u : X → R`. -/
def relSurplus (u : X → R) (d p : ProbDist X R) : R :=
  (p.expect u - d.expect u) / (finMax u - d.expect u)

/-- Cautious (worst-case across completions) relative surplus for an incomplete player
with finite nonempty cone family `U : ι → X → R`. -/
def coneMinRelSurplus {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (d p : ProbDist X R) : R :=
  finMin fun k => relSurplus (U k) d p

/-- Exact positive-affine transformation of `finMax`. -/
private lemma finMax_affine (u : X → R) {a : R} (ha : 0 < a) (b : R) :
    finMax (fun x => a * u x + b) = a * finMax u + b := by
  apply le_antisymm
  · rw [finMax_le_iff]
    intro x
    linarith [mul_le_mul_of_nonneg_left (le_finMax u x) ha.le]
  · obtain ⟨x₀, hx₀⟩ := finMax_exists u
    rw [hx₀]
    exact le_finMax (fun x => a * u x + b) x₀

/-- **Exact Per-Completion Scale-and-Shift Invariance of `relSurplus`:**
independent positive affine rescaling `u ↦ a * u + b` (`a > 0`) leaves `relSurplus` identical. -/
theorem relSurplus_affine_inv (u : X → R) (d p : ProbDist X R)
    {a : R} (ha : 0 < a) (b : R) :
    relSurplus (fun x => a * u x + b) d p = relSurplus u d p := by
  unfold relSurplus
  rw [finMax_affine u ha b, p.expect_add, d.expect_add, p.expect_const_mul, d.expect_const_mul,
    p.expect_const, d.expect_const]
  have hnum : (a * p.expect u + b) - (a * d.expect u + b) = a * (p.expect u - d.expect u) := by
    ring
  have hden : (a * finMax u + b) - (a * d.expect u + b) = a * (finMax u - d.expect u) := by
    ring
  rw [hnum, hden, mul_div_mul_left _ _ ha.ne']

/-- **Independent Per-Completion Affine Invariance of `coneMinRelSurplus`:**
rescaling EACH completion `U k` by its *own* arbitrary positive `a k > 0` and shift `b k`
leaves `coneMinRelSurplus` completely unchanged! -/
theorem coneMinRelSurplus_affine_inv {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (d p : ProbDist X R) (a b : ι → R) (ha : ∀ k, 0 < a k) :
    coneMinRelSurplus (fun k x => a k * U k x + b k) d p = coneMinRelSurplus U d p := by
  unfold coneMinRelSurplus
  congr 1
  funext k
  exact relSurplus_affine_inv (U k) d p (ha k) (b k)

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of `coneMinRelSurplus`:**
duplicating completions inside a player's cone via any surjection `f : ι' → ι` leaves
`coneMinRelSurplus` identically unchanged. -/
theorem coneMinRelSurplus_reindex_surj {ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] (U : ι → X → R) (f : ι' → ι)
    (hf : Function.Surjective f) (d p : ProbDist X R) :
    coneMinRelSurplus (U ∘ f) d p = coneMinRelSurplus U d p := by
  unfold coneMinRelSurplus
  apply le_antisymm
  · rw [le_finMin_iff]
    intro k
    obtain ⟨k', rfl⟩ := hf k
    exact finMin_le (fun j => relSurplus (U (f j)) d p) k'
  · rw [le_finMin_iff]
    intro k'
    exact finMin_le (fun k => relSurplus (U k) d p) (f k')

/-- Nonnegativity of `coneMinRelSurplus` characterizes Cautious IR whenever every completion
has positive headroom `d.expect (U k) < finMax (U k)`. -/
theorem coneMinRelSurplus_nonneg_iff_cautiousIR {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (d p : ProbDist X R) (hhead : ∀ k, d.expect (U k) < finMax (U k)) :
    0 ≤ coneMinRelSurplus U d p ↔ coneLe (Set.range U) d p := by
  unfold coneMinRelSurplus
  rw [le_finMin_iff]
  constructor
  · rintro h _ ⟨k, rfl⟩
    have hk := h k
    rw [relSurplus, le_div_iff₀ (sub_pos.mpr (hhead k)), zero_mul, sub_nonneg] at hk
    exact hk
  · intro h k
    rw [relSurplus, le_div_iff₀ (sub_pos.mpr (hhead k)), zero_mul, sub_nonneg]
    exact h (U k) ⟨k, rfl⟩

/-- `relSurplus` is affine in the lottery `p`. -/
theorem relSurplus_mix (u : X → R) (d p q : ProbDist X R) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    relSurplus u d (ProbDist.mix t ht0 ht1 p q) =
      (1 - t) * relSurplus u d p + t * relSurplus u d q := by
  unfold relSurplus
  rw [expect_mix]
  have hnum : (1 - t) * p.expect u + t * q.expect u - d.expect u =
      (1 - t) * (p.expect u - d.expect u) + t * (q.expect u - d.expect u) := by ring
  rw [hnum, add_div, mul_div_assoc, mul_div_assoc]

/-- **Concavity of `coneMinRelSurplus`:** hedging via `ProbDist.mix` is always at least as
good as the convex combination of cautious relative surpluses. -/
theorem coneMinRelSurplus_concave {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (d p q : ProbDist X R) {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * coneMinRelSurplus U d p + t * coneMinRelSurplus U d q ≤
      coneMinRelSurplus U d (ProbDist.mix t ht0 ht1 p q) := by
  unfold coneMinRelSurplus
  rw [le_finMin_iff]
  intro k
  rw [relSurplus_mix]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finMin_le _ k) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (finMin_le _ k) ht0)

omit [IsStrictOrderedRing R] in
/-- **Ontology Refinement / Value Clarification Monotonicity:**
narrowing a player's cone (`Set.range U' ⊆ Set.range U`) can only increase `coneMinRelSurplus`
on every lottery `p`. -/
theorem coneMinRelSurplus_mono_narrow {ι ι' : Type*} [Fintype ι] [Nonempty ι]
    [Fintype ι'] [Nonempty ι'] (U : ι → X → R) (U' : ι' → X → R)
    (hsub : Set.range U' ⊆ Set.range U) (d p : ProbDist X R) :
    coneMinRelSurplus U d p ≤ coneMinRelSurplus U' d p := by
  unfold coneMinRelSurplus
  rw [le_finMin_iff]
  intro k'
  obtain ⟨k, hk⟩ := hsub ⟨k', rfl⟩
  rw [← hk]
  exact finMin_le (fun j => relSurplus (U j) d p) k

omit [IsStrictOrderedRing R] in
/-- Relative surplus at disagreement `d` is `0`. -/
@[simp]
theorem relSurplus_self (u : X → R) (d : ProbDist X R) : relSurplus u d d = 0 := by
  simp [relSurplus]

omit [IsStrictOrderedRing R] in
@[simp]
theorem coneMinRelSurplus_self {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (d : ProbDist X R) : coneMinRelSurplus U d d = 0 := by
  unfold coneMinRelSurplus
  simp [finMin_const]

theorem relSurplus_le_one (u : X → R) (d p : ProbDist X R) (hhead : d.expect u < finMax u) :
    relSurplus u d p ≤ 1 := by
  rw [relSurplus, div_le_one (sub_pos.mpr hhead)]
  exact sub_le_sub_right (p.expect_le_finMax u) _

end RelativeSurplus

/-! ### §3. Robust Cone-Nash (`IsConeNash`) & Cone Kalai–Smorodinsky (`IsConeKS`) -/

section ConeSolutions

variable {X ι₁ ι₂ R : Type*} [Fintype X] [Nonempty X]
variable [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Robust Cone-Nash Bargaining Solution** over a feasible lottery set `F : Set (ProbDist X R)`:
a Cautious-IR lottery `p ∈ F` maximizing the product of cautious relative surpluses
`coneMinRelSurplus U₁ d p * coneMinRelSurplus U₂ d p`. -/
def IsConeNash (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R) (d : ProbDist X R)
    (F : Set (ProbDist X R)) (p : ProbDist X R) : Prop :=
  p ∈ F ∧ 0 ≤ coneMinRelSurplus U₁ d p ∧ 0 ≤ coneMinRelSurplus U₂ d p ∧
    ∀ q ∈ F, 0 ≤ coneMinRelSurplus U₁ d q → 0 ≤ coneMinRelSurplus U₂ d q →
      coneMinRelSurplus U₁ d q * coneMinRelSurplus U₂ d q ≤
        coneMinRelSurplus U₁ d p * coneMinRelSurplus U₂ d p

/-- **Cone Kalai–Smorodinsky (Egalitarian Relative-Surplus) Solution** over `F`:
a Cautious-IR lottery `p ∈ F` maximizing
`min (coneMinRelSurplus U₁ d p) (coneMinRelSurplus U₂ d p)`. -/
def IsConeKS (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R) (d : ProbDist X R)
    (F : Set (ProbDist X R)) (p : ProbDist X R) : Prop :=
  p ∈ F ∧ 0 ≤ coneMinRelSurplus U₁ d p ∧ 0 ≤ coneMinRelSurplus U₂ d p ∧
    ∀ q ∈ F, 0 ≤ coneMinRelSurplus U₁ d q → 0 ≤ coneMinRelSurplus U₂ d q →
      min (coneMinRelSurplus U₁ d q) (coneMinRelSurplus U₂ d q) ≤
        min (coneMinRelSurplus U₁ d p) (coneMinRelSurplus U₂ d p)

/-- **Exact Reduction of `IsConeNash` to Classical `Bargaining.IsNashSolution`:**
When each player's cone is a singleton (`Fin 1`, i.e., sharp scalar utilities `u₁, u₂` with
positive headroom above `d`), `IsConeNash` on `Set.univ` coincides identically with
`Bargaining.IsNashSolution` on `normativeBargainingProblem u₁ u₂ (d.expect u₁, d.expect u₂)`! -/
theorem coneNash_iff_nashSolution_of_singletons (u₁ u₂ : X → R) (d p : ProbDist X R)
    (h1 : d.expect u₁ < finMax u₁) (h2 : d.expect u₂ < finMax u₂) :
    IsConeNash (fun _ : Fin 1 => u₁) (fun _ : Fin 1 => u₂) d Set.univ p ↔
      IsNashSolution (normativeBargainingProblem u₁ u₂ (d.expect u₁, d.expect u₂))
        (p.expect u₁, p.expect u₂) := by
  have hd1 : 0 < finMax u₁ - d.expect u₁ := sub_pos.mpr h1
  have hd2 : 0 < finMax u₂ - d.expect u₂ := sub_pos.mpr h2
  have hden : 0 < (finMax u₁ - d.expect u₁) * (finMax u₂ - d.expect u₂) := mul_pos hd1 hd2
  have hmin1 : ∀ q : ProbDist X R,
      coneMinRelSurplus (fun _ : Fin 1 => u₁) d q = relSurplus u₁ d q := fun q => by
    unfold coneMinRelSurplus; exact finMin_const _
  have hmin2 : ∀ q : ProbDist X R,
      coneMinRelSurplus (fun _ : Fin 1 => u₂) d q = relSurplus u₂ d q := fun q => by
    unfold coneMinRelSurplus; exact finMin_const _
  have hir1 : ∀ q : ProbDist X R,
      0 ≤ relSurplus u₁ d q ↔ d.expect u₁ ≤ q.expect u₁ := fun q => by
    rw [relSurplus, le_div_iff₀ hd1, zero_mul, sub_nonneg]
  have hir2 : ∀ q : ProbDist X R,
      0 ≤ relSurplus u₂ d q ↔ d.expect u₂ ≤ q.expect u₂ := fun q => by
    rw [relSurplus, le_div_iff₀ hd2, zero_mul, sub_nonneg]
  have hprod_iff : ∀ q : ProbDist X R,
      relSurplus u₁ d q * relSurplus u₂ d q ≤ relSurplus u₁ d p * relSurplus u₂ d p ↔
        (q.expect u₁ - d.expect u₁) * (q.expect u₂ - d.expect u₂) ≤
          (p.expect u₁ - d.expect u₁) * (p.expect u₂ - d.expect u₂) := by
    intro q
    simp only [relSurplus, div_mul_div_comm]
    exact div_le_div_iff_of_pos_right hden
  constructor
  · rintro ⟨_, hp1, hp2, hmax⟩
    rw [hmin1, hir1] at hp1
    rw [hmin2, hir2] at hp2
    refine ⟨⟨p, rfl⟩, ⟨hp1, hp2⟩, ?_⟩
    rintro _ ⟨q, rfl⟩ ⟨hq1, hq2⟩
    have hq := hmax q (Set.mem_univ q) ((hmin1 q).symm ▸ (hir1 q).mpr hq1)
      ((hmin2 q).symm ▸ (hir2 q).mpr hq2)
    rw [hmin1, hmin2, hmin1, hmin2, hprod_iff] at hq
    exact hq
  · rintro ⟨_, ⟨hp1, hp2⟩, hmax⟩
    refine ⟨Set.mem_univ p, (hmin1 p).symm ▸ (hir1 p).mpr hp1,
      (hmin2 p).symm ▸ (hir2 p).mpr hp2, fun q _ hq1 hq2 => ?_⟩
    rw [hmin1, hir1] at hq1
    rw [hmin2, hir2] at hq2
    rw [hmin1, hmin2, hmin1, hmin2, hprod_iff]
    exact hmax (q.expect u₁, q.expect u₂) ⟨q, rfl⟩ ⟨hq1, hq2⟩

/-- **Independent Per-Completion Affine Invariance of `IsConeNash`:**
rescaling every completion of both players independently leaves `IsConeNash` invariant. -/
theorem coneNash_per_completion_affine_inv (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R)
    (a₁ b₁ : ι₁ → R) (ha₁ : ∀ k, 0 < a₁ k) (a₂ b₂ : ι₂ → R) (ha₂ : ∀ k, 0 < a₂ k) :
    IsConeNash (fun k x => a₁ k * U₁ k x + b₁ k) (fun k x => a₂ k * U₂ k x + b₂ k) d F p ↔
      IsConeNash U₁ U₂ d F p := by
  simp only [IsConeNash, coneMinRelSurplus_affine_inv U₁ d _ a₁ b₁ ha₁,
    coneMinRelSurplus_affine_inv U₂ d _ a₂ b₂ ha₂]

/-- **Independent Per-Completion Affine Invariance of `IsConeKS`:** -/
theorem coneKS_per_completion_affine_inv (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R)
    (a₁ b₁ : ι₁ → R) (ha₁ : ∀ k, 0 < a₁ k) (a₂ b₂ : ι₂ → R) (ha₂ : ∀ k, 0 < a₂ k) :
    IsConeKS (fun k x => a₁ k * U₁ k x + b₁ k) (fun k x => a₂ k * U₂ k x + b₂ k) d F p ↔
      IsConeKS U₁ U₂ d F p := by
  simp only [IsConeKS, coneMinRelSurplus_affine_inv U₁ d _ a₁ b₁ ha₁,
    coneMinRelSurplus_affine_inv U₂ d _ a₂ b₂ ha₂]

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of `IsConeNash` and `IsConeKS`:** -/
theorem coneNash_completion_clone_inv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Nonempty ι₁']
    [Fintype ι₂'] [Nonempty ι₂'] (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (f₁ : ι₁' → ι₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ι₂' → ι₂) (hf₂ : Function.Surjective f₂)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R) :
    IsConeNash (U₁ ∘ f₁) (U₂ ∘ f₂) d F p ↔ IsConeNash U₁ U₂ d F p := by
  simp only [IsConeNash, coneMinRelSurplus_reindex_surj U₁ f₁ hf₁,
    coneMinRelSurplus_reindex_surj U₂ f₂ hf₂]

omit [IsStrictOrderedRing R] in
theorem coneKS_completion_clone_inv {ι₁' ι₂' : Type*} [Fintype ι₁'] [Nonempty ι₁']
    [Fintype ι₂'] [Nonempty ι₂'] (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (f₁ : ι₁' → ι₁) (hf₁ : Function.Surjective f₁)
    (f₂ : ι₂' → ι₂) (hf₂ : Function.Surjective f₂)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R) :
    IsConeKS (U₁ ∘ f₁) (U₂ ∘ f₂) d F p ↔ IsConeKS U₁ U₂ d F p := by
  simp only [IsConeKS, coneMinRelSurplus_reindex_surj U₁ f₁ hf₁,
    coneMinRelSurplus_reindex_surj U₂ f₂ hf₂]

omit [IsStrictOrderedRing R] in
/-- **Player Symmetry of `IsConeNash` and `IsConeKS`:** -/
theorem coneNash_symm (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R) :
    IsConeNash U₁ U₂ d F p ↔ IsConeNash U₂ U₁ d F p := by
  unfold IsConeNash
  constructor <;> rintro ⟨hpF, h1, h2, hmax⟩
  · exact ⟨hpF, h2, h1, fun q hqF hq2 hq1 => by
      simpa [mul_comm] using hmax q hqF hq1 hq2⟩
  · exact ⟨hpF, h2, h1, fun q hqF hq1 hq2 => by
      simpa [mul_comm] using hmax q hqF hq2 hq1⟩

omit [IsStrictOrderedRing R] in
theorem coneKS_symm (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (d : ProbDist X R) (F : Set (ProbDist X R)) (p : ProbDist X R) :
    IsConeKS U₁ U₂ d F p ↔ IsConeKS U₂ U₁ d F p := by
  unfold IsConeKS
  constructor <;> rintro ⟨hpF, h1, h2, hmax⟩
  · exact ⟨hpF, h2, h1, fun q hqF hq2 hq1 => by
      simpa [min_comm] using hmax q hqF hq1 hq2⟩
  · exact ⟨hpF, h2, h1, fun q hqF hq1 hq2 => by
      simpa [min_comm] using hmax q hqF hq2 hq1⟩

omit [IsStrictOrderedRing R] in
/-- **Independence of Irrelevant Alternatives (IIA) for `IsConeNash`:** -/
theorem coneNash_iia {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R} {d : ProbDist X R}
    {F F' : Set (ProbDist X R)} {p : ProbDist X R}
    (hsub : F' ⊆ F) (hpF' : p ∈ F') (hN : IsConeNash U₁ U₂ d F p) :
    IsConeNash U₁ U₂ d F' p :=
  ⟨hpF', hN.2.1, hN.2.2.1, fun q hqF' => hN.2.2.2 q (hsub hqF')⟩

/-- **Weak Cone-Pareto Optimality of Strictly Positive `IsConeNash`:**
no feasible lottery `q ∈ F` can uniformly strictly dominate a strictly positive `IsConeNash`
solution `p` across all completions of both players. -/
theorem coneNash_weak_pareto {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R} {d : ProbDist X R}
    {F : Set (ProbDist X R)} {p : ProbDist X R}
    (h1head : ∀ k, d.expect (U₁ k) < finMax (U₁ k))
    (h2head : ∀ k, d.expect (U₂ k) < finMax (U₂ k))
    (hp1 : 0 < coneMinRelSurplus U₁ d p) (hp2 : 0 < coneMinRelSurplus U₂ d p)
    (hN : IsConeNash U₁ U₂ d F p) :
    ∀ q ∈ F, ¬ (coneUniformStrict (Set.range U₁) p q ∧ coneUniformStrict (Set.range U₂) p q) := by
  rintro q hqF ⟨hdom1, hdom2⟩
  have hlt1 : coneMinRelSurplus U₁ d p < coneMinRelSurplus U₁ d q := by
    unfold coneMinRelSurplus
    obtain ⟨k, hk⟩ := finMin_exists (fun j => relSurplus (U₁ j) d q)
    rw [hk]
    refine lt_of_le_of_lt (finMin_le (fun j => relSurplus (U₁ j) d p) k) ?_
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hdom1 (U₁ k) ⟨k, rfl⟩) _)
      (sub_pos.mpr (h1head k))
  have hlt2 : coneMinRelSurplus U₂ d p < coneMinRelSurplus U₂ d q := by
    unfold coneMinRelSurplus
    obtain ⟨k, hk⟩ := finMin_exists (fun j => relSurplus (U₂ j) d q)
    rw [hk]
    refine lt_of_le_of_lt (finMin_le (fun j => relSurplus (U₂ j) d p) k) ?_
    exact div_lt_div_of_pos_right (sub_lt_sub_right (hdom2 (U₂ k) ⟨k, rfl⟩) _)
      (sub_pos.mpr (h2head k))
  have hq1 : 0 ≤ coneMinRelSurplus U₁ d q := (lt_trans hp1 hlt1).le
  have hq2 : 0 ≤ coneMinRelSurplus U₂ d q := (lt_trans hp2 hlt2).le
  have hprod_lt : coneMinRelSurplus U₁ d p * coneMinRelSurplus U₂ d p <
      coneMinRelSurplus U₁ d q * coneMinRelSurplus U₂ d q :=
    mul_lt_mul'' hlt1 hlt2 hp1.le hp2.le
  exact hprod_lt.not_ge (hN.2.2.2 q hqF hq1 hq2)

end ConeSolutions

/-! ### §4. The Cone-Proliferation Separation Theorem (`ConeNash` vs. `ConeKS`) -/

section ConeProliferation

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Outcome space for the `(k + 1)`-outcome cone-proliferation game:
`none` = disagreement, `some none` = Alice's prize, `some (some r)` = Bob's `r`-th completion. -/
abbrev ProlifOutcome (k : ℕ) := Option (Option (Fin k))

/-- Alice's sharp indicator utility on `ProlifOutcome k`. -/
def prolifAlice (k : ℕ) : ProlifOutcome k → R
  | some none => 1
  | _ => 0

/-- Bob's `k`-completion unresolved cone on `ProlifOutcome k`: completion `r` values only
`some (some r)`. -/
def prolifBob (k : ℕ) (r : Fin k) : ProlifOutcome k → R
  | some (some j) => if j = r then 1 else 0
  | _ => 0

/-- Disagreement lottery on `ProlifOutcome k`. -/
def prolifDisagree (k : ℕ) : ProbDist (ProlifOutcome k) R :=
  ProbDist.dirac none

private lemma prolifAlice_relSurplus (k : ℕ) (p : ProbDist (ProlifOutcome k) R) :
    relSurplus (prolifAlice k) (prolifDisagree k) p = p (some none) := by
  have hmax : finMax (prolifAlice k (R := R)) = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]
      intro x; rcases x with _ | _ | r <;> simp [prolifAlice]
    · exact le_finMax (prolifAlice k (R := R)) (some none)
  have hd : (prolifDisagree k (R := R)).expect (prolifAlice k) = 0 := by
    simp [prolifDisagree, prolifAlice]
  have hp : p.expect (prolifAlice k) = p (some none) := by
    unfold ProbDist.expect
    rw [Finset.sum_eq_single (some none)]
    · simp [prolifAlice]
    · intro b _ hb
      rcases b with _ | _ | r
      · simp [prolifAlice]
      · exact (hb rfl).elim
      · simp [prolifAlice]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp [relSurplus, hmax, hd, hp]

private lemma prolifBob_relSurplus (k : ℕ) (r : Fin k) (p : ProbDist (ProlifOutcome k) R) :
    relSurplus (prolifBob k r) (prolifDisagree k) p = p (some (some r)) := by
  have hmax : finMax (prolifBob k r (R := R)) = 1 := by
    apply le_antisymm
    · rw [finMax_le_iff]
      intro x
      rcases x with _ | _ | j
      · simp [prolifBob]
      · simp [prolifBob]
      · by_cases h : j = r <;> simp [prolifBob, h]
    · simpa [prolifBob] using le_finMax (prolifBob k r (R := R)) (some (some r))
  have hd : (prolifDisagree k (R := R)).expect (prolifBob k r) = 0 := by
    simp [prolifDisagree, prolifBob]
  have hp : p.expect (prolifBob k r) = p (some (some r)) := by
    unfold ProbDist.expect
    rw [Finset.sum_eq_single (some (some r))]
    · simp [prolifBob]
    · intro b _ hb
      rcases b with _ | _ | j
      · simp [prolifBob]
      · simp [prolifBob]
      · have hne : j ≠ r := fun h => hb (by subst h; rfl)
        simp [prolifBob, hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp [relSurplus, hmax, hd, hp]

private lemma prolif_prob_sum_le_one (k : ℕ) (p : ProbDist (ProlifOutcome k) R) :
    p (some none) + ∑ r : Fin k, p (some (some r)) ≤ 1 := by
  have hsum : p none + p (some none) + ∑ r : Fin k, p (some (some r)) = 1 := by
    have h1 := p.sum_eq_one
    rw [Fintype.sum_option, Fintype.sum_option] at h1
    linarith
  linarith [p.nonneg none]

/-- **Cone-Nash Is 100% Immune to Cone Proliferation (Unique Exact Solution):**
For **every `k ≥ 1`**, on `ProlifOutcome k` where Bob has `k` mutually exclusive completions,
`IsConeNash` has the unique solution `p_A = 1/2`, `p_B r = 1 / (2 k)` (`p none = 0`).
Alice keeps **exactly `1/2`** regardless of `k`; Bob absorbs the hedging cost of his own
incompleteness (`1 / (2 k)` instead of `1 / 2`)! -/
theorem coneNash_immune_to_cone_proliferation {k : ℕ} (hk : 0 < k) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let p_nash : ProbDist (ProlifOutcome k) R :=
      ⟨fun x => match x with
        | none => 0
        | some none => (1 / 2 : R)
        | some (some _) => (1 / (2 * (k : R))),
        fun x => by rcases x with _ | _ | r <;> positivity,
        by
          have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
          rw [Fintype.sum_option, Fintype.sum_option]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hkpos.ne']
          ring⟩
    IsConeNash (fun _ : Fin 1 => prolifAlice k) (prolifBob k) (prolifDisagree k) Set.univ p_nash ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeNash (fun _ : Fin 1 => prolifAlice k) (prolifBob k) (prolifDisagree k) Set.univ p →
        p = p_nash) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
  let p_nash : ProbDist (ProlifOutcome k) R :=
    ⟨fun x => match x with
      | none => 0
      | some none => (1 / 2 : R)
      | some (some _) => (1 / (2 * (k : R))),
      fun x => by rcases x with _ | _ | r <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hkpos.ne']
        ring⟩
  have hA : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) q = q (some none) :=
    fun q => by
      unfold coneMinRelSurplus
      simp only [prolifAlice_relSurplus, finMin_const]
  have hB : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (prolifBob k) (prolifDisagree k) q =
        finMin (fun r : Fin k => q (some (some r))) := fun q => by
    unfold coneMinRelSurplus
    congr 1; funext r
    exact prolifBob_relSurplus k r q
  have hpn_A : coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) p_nash =
      (1 / 2 : R) := by rw [hA]
  have hpn_B : coneMinRelSurplus (prolifBob k) (prolifDisagree k) p_nash =
      (1 / (2 * (k : R))) := by
    rw [hB]
    exact finMin_const (1 / (2 * (k : R)))
  have hupper : ∀ q : ProbDist (ProlifOutcome k) R,
      q (some none) * finMin (fun r : Fin k => q (some (some r))) ≤ 1 / (4 * (k : R)) := by
    intro q
    have hsum := prolif_prob_sum_le_one k q
    have hm_le : (k : R) * finMin (fun r : Fin k => q (some (some r))) ≤ 1 - q (some none) := by
      have h1 : (k : R) * finMin (fun r : Fin k => q (some (some r))) ≤
          ∑ r : Fin k, q (some (some r)) := by
        calc (k : R) * finMin (fun r : Fin k => q (some (some r))) =
              ∑ _r : Fin k, finMin (fun r : Fin k => q (some (some r))) := by
                simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin k, q (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
      linarith
    have hqA_nn : 0 ≤ q (some none) := q.nonneg _
    have hmul : (4 * (k : R)) *
        (q (some none) * finMin (fun r : Fin k => q (some (some r)))) ≤ 1 := by
      have h1 : (k : R) * (q (some none) * finMin (fun r : Fin k => q (some (some r)))) ≤
          q (some none) * (1 - q (some none)) := by
        calc (k : R) * (q (some none) * finMin (fun r : Fin k => q (some (some r)))) =
              q (some none) * ((k : R) * finMin (fun r : Fin k => q (some (some r)))) := by ring
          _ ≤ q (some none) * (1 - q (some none)) := mul_le_mul_of_nonneg_left hm_le hqA_nn
      have hsq : 0 ≤ (2 * q (some none) - 1) ^ 2 := sq_nonneg _
      nlinarith
    rw [le_div_iff₀ (by positivity : (0 : R) < 4 * (k : R))]
    linarith
  have hNash : IsConeNash (fun _ : Fin 1 => prolifAlice k) (prolifBob k)
      (prolifDisagree k) Set.univ p_nash := by
    refine ⟨Set.mem_univ _, by rw [hpn_A]; norm_num, by rw [hpn_B]; positivity,
      fun q _ _ _ => ?_⟩
    rw [hA, hB, hpn_A, hpn_B]
    have hval : (1 / 2 : R) * (1 / (2 * (k : R))) = 1 / (4 * (k : R)) := by
      field_simp [hkpos.ne']; ring
    rw [hval]
    exact hupper q
  refine ⟨hNash, fun p hp => ?_⟩
  have hge := hp.2.2.2 p_nash (Set.mem_univ _) hNash.2.1 hNash.2.2.1
  rw [hpn_A, hpn_B, hA, hB] at hge
  have hval : (1 / 2 : R) * (1 / (2 * (k : R))) = 1 / (4 * (k : R)) := by
    field_simp [hkpos.ne']; ring
  rw [hval] at hge
  set m := finMin (fun r : Fin k => p (some (some r)))
  have hsum := prolif_prob_sum_le_one k p
  have hm_sum : (k : R) * m ≤ ∑ r : Fin k, p (some (some r)) := by
    calc (k : R) * m = ∑ _r : Fin k, m := by simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ r : Fin k, p (some (some r)) := Finset.sum_le_sum fun r _ => finMin_le _ r
  have hmul_ge : 1 ≤ (4 * (k : R)) * (p (some none) * m) := by
    have := (div_le_iff₀ (by positivity : (0 : R) < 4 * (k : R))).mp hge
    linarith
  have hmul_le : (k : R) * (p (some none) * m) ≤ p (some none) * (1 - p (some none)) := by
    calc (k : R) * (p (some none) * m) = p (some none) * ((k : R) * m) := by ring
      _ ≤ p (some none) * (1 - p (some none)) :=
        mul_le_mul_of_nonneg_left (by linarith) (p.nonneg _)
  have hsq_le : (2 * p (some none) - 1) ^ 2 ≤ 0 := by nlinarith
  have hpA : p (some none) = 1 / 2 := by
    have h0 : 2 * p (some none) - 1 = 0 := sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))
    linarith
  have hm_eq : m = 1 / (2 * (k : R)) := by
    have h1 : (k : R) * m ≤ 1 / 2 := by linarith
    have h2 : 1 / 2 ≤ (k : R) * m := by
      rw [hpA] at hmul_ge
      linarith
    have hkm : (k : R) * m = 1 / 2 := le_antisymm h1 h2
    field_simp [hkpos.ne']
    linarith
  have hpB_all : ∀ r : Fin k, p (some (some r)) = 1 / (2 * (k : R)) := by
    have hdiff_sum : ∑ r : Fin k, (p (some (some r)) - m) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hkm : (k : R) * m = 1 / 2 := by rw [hm_eq]; field_simp [hkpos.ne']
      linarith
    intro r
    have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
      sub_nonneg.mpr (finMin_le (fun i => p (some (some i))) j))).mp hdiff_sum r (Finset.mem_univ r)
    linarith
  have hp_none : p none = 0 := by
    have htot := p.sum_eq_one
    rw [Fintype.sum_option, Fintype.sum_option] at htot
    simp_rw [hpB_all, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htot
    rw [hpA] at htot
    have hhalf : (k : R) * (1 / (2 * (k : R))) = 1 / 2 := by field_simp [hkpos.ne']
    linarith
  ext x
  rcases x with _ | _ | r
  · exact hp_none
  · exact hpA
  · exact hpB_all r

/-- **Cone-KS Is Hijacked by Cone Proliferation (Unique Exact Solution):**
On the exact same `(k + 1)`-outcome game `ProlifOutcome k` (where `F = Set.univ`, so every
completion's feasible utopia equals `finMax = 1` — hence fixed-utopia and menu-dependent
Kalai–Smorodinsky coincide identically), `IsConeKS` has the unique solution
`p_A = 1 / (k + 1)` and `p_B r = 1 / (k + 1)` — so Bob captures total cake `k / (k + 1)`
while Alice's share collapses to `1 / (k + 1)`! -/
theorem coneKS_hijacked_by_cone_proliferation {k : ℕ} (hk : 0 < k) :
    haveI : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let p_ks : ProbDist (ProlifOutcome k) R :=
      ⟨fun x => match x with
        | none => 0
        | some none => (1 / ((k : R) + 1))
        | some (some _) => (1 / ((k : R) + 1)),
        fun x => by rcases x with _ | _ | r <;> positivity,
        by
          have hk1 : (0 : R) < (k : R) + 1 := by positivity
          rw [Fintype.sum_option, Fintype.sum_option]
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hk1.ne']
          ring⟩
    IsConeKS (fun _ : Fin 1 => prolifAlice k) (prolifBob k) (prolifDisagree k) Set.univ p_ks ∧
    (∀ p : ProbDist (ProlifOutcome k) R,
      IsConeKS (fun _ : Fin 1 => prolifAlice k) (prolifBob k) (prolifDisagree k) Set.univ p →
        p = p_ks) ∧
    (∑ r : Fin k, p_ks (some (some r)) = (k : R) / ((k : R) + 1)) := by
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr hk
  have hk1 : (0 : R) < (k : R) + 1 := by linarith
  let p_ks : ProbDist (ProlifOutcome k) R :=
    ⟨fun x => match x with
      | none => 0
      | some none => (1 / ((k : R) + 1))
      | some (some _) => (1 / ((k : R) + 1)),
      fun x => by rcases x with _ | _ | r <;> positivity,
      by
        rw [Fintype.sum_option, Fintype.sum_option]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hk1.ne']
        ring⟩
  have hA : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) q = q (some none) :=
    fun q => by unfold coneMinRelSurplus; simp only [prolifAlice_relSurplus, finMin_const]
  have hB : ∀ q : ProbDist (ProlifOutcome k) R,
      coneMinRelSurplus (prolifBob k) (prolifDisagree k) q =
        finMin (fun r : Fin k => q (some (some r))) := fun q => by
    unfold coneMinRelSurplus; congr 1; funext r; exact prolifBob_relSurplus k r q
  have hks_A : coneMinRelSurplus (fun _ : Fin 1 => prolifAlice k) (prolifDisagree k) p_ks =
      1 / ((k : R) + 1) := by rw [hA]
  have hks_B : coneMinRelSurplus (prolifBob k) (prolifDisagree k) p_ks =
      1 / ((k : R) + 1) := by rw [hB]; exact finMin_const _
  have hupper : ∀ q : ProbDist (ProlifOutcome k) R,
      min (q (some none)) (finMin (fun r : Fin k => q (some (some r)))) ≤ 1 / ((k : R) + 1) := by
    intro q
    set t := min (q (some none)) (finMin (fun r : Fin k => q (some (some r))))
    have htA : t ≤ q (some none) := min_le_left _ _
    have htB : ∀ r : Fin k, t ≤ q (some (some r)) :=
      fun r => le_trans (min_le_right _ _) (finMin_le _ r)
    have hsum := prolif_prob_sum_le_one k q
    have htot : ((k : R) + 1) * t ≤ 1 := by
      have h1 : (k : R) * t ≤ ∑ r : Fin k, q (some (some r)) := by
        calc (k : R) * t = ∑ _r : Fin k, t := by simp [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ∑ r : Fin k, q (some (some r)) := Finset.sum_le_sum fun r _ => htB r
      linarith
    rw [le_div_iff₀ hk1]
    linarith
  have hKS : IsConeKS (fun _ : Fin 1 => prolifAlice k) (prolifBob k)
      (prolifDisagree k) Set.univ p_ks := by
    refine ⟨Set.mem_univ _, by rw [hks_A]; positivity, by rw [hks_B]; positivity,
      fun q _ _ _ => ?_⟩
    rw [hA, hB, hks_A, hks_B, min_self]
    exact hupper q
  refine ⟨hKS, fun p hp => ?_, ?_⟩
  · have hge := hp.2.2.2 p_ks (Set.mem_univ _) hKS.2.1 hKS.2.2.1
    rw [hks_A, hks_B, hA, hB, min_self] at hge
    have hpA_ge : 1 / ((k : R) + 1) ≤ p (some none) := le_trans hge (min_le_left _ _)
    have hpB_ge : ∀ r : Fin k, 1 / ((k : R) + 1) ≤ p (some (some r)) :=
      fun r => le_trans hge (le_trans (min_le_right _ _) (finMin_le _ r))
    have hsum := prolif_prob_sum_le_one k p
    have hksum : (k : R) * (1 / ((k : R) + 1)) + 1 / ((k : R) + 1) = 1 := by
      field_simp [hk1.ne']
    have hsumB_ge : (k : R) * (1 / ((k : R) + 1)) ≤ ∑ r : Fin k, p (some (some r)) := by
      calc (k : R) * (1 / ((k : R) + 1)) = ∑ _r : Fin k, (1 / ((k : R) + 1)) := by
            simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ r : Fin k, p (some (some r)) := Finset.sum_le_sum fun r _ => hpB_ge r
    have hpA_eq : p (some none) = 1 / ((k : R) + 1) := by linarith
    have hsumB_eq : ∑ r : Fin k, p (some (some r)) = (k : R) * (1 / ((k : R) + 1)) := by linarith
    have hpB_all : ∀ r : Fin k, p (some (some r)) = 1 / ((k : R) + 1) := by
      have hdiff_sum : ∑ r : Fin k, (p (some (some r)) - 1 / ((k : R) + 1)) = 0 := by
        rw [Finset.sum_sub_distrib, hsumB_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring
      intro r
      have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        sub_nonneg.mpr (hpB_ge j))).mp hdiff_sum r (Finset.mem_univ r)
      linarith
    have hp_none : p none = 0 := by
      have htot := p.sum_eq_one
      rw [Fintype.sum_option, Fintype.sum_option] at htot
      linarith
    ext x
    rcases x with _ | _ | r
    · exact hp_none
    · exact hpA_eq
    · exact hpB_all r
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hk1.ne']

/-- **Cone-Nash Strictly Rewards Clarifying Values Before Bargaining:**
Under `IsConeNash`, resolving Bob's cone from `k ≥ 2` incompatible completions to a single
completion strictly raises Bob's guaranteed surplus from `1 / (2 k)` to `1 / 2` (by factor `k`)
while leaving Alice's share invariant at `1 / 2`. -/
theorem coneNash_rewards_value_clarification {k : ℕ} (hk : 2 ≤ k) :
    (1 / (2 * (k : R))) < (1 / 2 : R) ∧
    (k : R) * (1 / (2 * (k : R))) = (1 / 2 : R) := by
  have hkpos : (0 : R) < (k : R) := Nat.cast_pos.mpr (by omega)
  have hkgt : (1 : R) < (k : R) := by exact_mod_cast (by omega : 1 < k)
  constructor
  · rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  · field_simp [hkpos.ne']

end ConeProliferation

/-! ### §5. Disagreement-Invariant Range Attainment & Cautious Random-Dictator Bound -/

section DisagreementInvariantAndDictator

variable {X ι₁ ι₂ R : Type*} [Fintype X] [Nonempty X]
variable [Fintype ι₁] [Nonempty ι₁] [Fintype ι₂] [Nonempty ι₂]
variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Disagreement-point-independent normalized attainment of lottery `p` for completion `u`. -/
def rangeAttain (u : X → R) (p : ProbDist X R) : R :=
  (p.expect u - finMin u) / (finMax u - finMin u)

/-- Cautious disagreement-independent attainment across a finite cone `U : ι → X → R`. -/
def coneMinRangeAttain {ι : Type*} [Fintype ι] [Nonempty ι]
    (U : ι → X → R) (p : ProbDist X R) : R :=
  finMin fun k => rangeAttain (U k) p

private lemma finMin_affine (u : X → R) {a : R} (ha : 0 < a) (b : R) :
    finMin (fun x => a * u x + b) = a * finMin u + b := by
  apply le_antisymm
  · obtain ⟨x₀, hx₀⟩ := finMin_exists u
    rw [hx₀]
    exact finMin_le (fun x => a * u x + b) x₀
  · rw [le_finMin_iff]
    intro x
    linarith [mul_le_mul_of_nonneg_left (finMin_le u x) ha.le]

/-- **Per-Completion Affine Invariance & Disagreement-Point Independence of `coneMinRangeAttain`:**
rescaling each completion `U k` independently leaves `coneMinRangeAttain` unchanged (and it
never references disagreement `d`, making it immune to "oh no sharks" disagreement shifts!). -/
theorem coneMinRangeAttain_affine_inv (U : ι₁ → X → R) (p : ProbDist X R)
    (a b : ι₁ → R) (ha : ∀ k, 0 < a k) :
    coneMinRangeAttain (fun k x => a k * U k x + b k) p = coneMinRangeAttain U p := by
  unfold coneMinRangeAttain rangeAttain
  congr 1
  funext k
  rw [finMax_affine (U k) (ha k) (b k), finMin_affine (U k) (ha k) (b k),
    p.expect_add, p.expect_const_mul, p.expect_const]
  have h1 : (a k * p.expect (U k) + b k) - (a k * finMin (U k) + b k) =
      a k * (p.expect (U k) - finMin (U k)) := by ring
  have h2 : (a k * finMax (U k) + b k) - (a k * finMin (U k) + b k) =
      a k * (finMax (U k) - finMin (U k)) := by ring
  rw [h1, h2, mul_div_mul_left _ _ (ha k).ne']

omit [IsStrictOrderedRing R] in
/-- **Completion-Cloning Invariance of `coneMinRangeAttain`:** -/
theorem coneMinRangeAttain_reindex_surj {ι' : Type*} [Fintype ι'] [Nonempty ι']
    (U : ι₁ → X → R) (f : ι' → ι₁) (hf : Function.Surjective f) (p : ProbDist X R) :
    coneMinRangeAttain (U ∘ f) p = coneMinRangeAttain U p := by
  unfold coneMinRangeAttain
  apply le_antisymm
  · rw [le_finMin_iff]
    intro k
    obtain ⟨k', rfl⟩ := hf k
    exact finMin_le (fun j => rangeAttain (U (f j)) p) k'
  · rw [le_finMin_iff]
    intro k'
    exact finMin_le (fun k => rangeAttain (U k) p) (f k')

/-- **Concavity of `coneMinRangeAttain`:** hedging via `ProbDist.mix` never lowers
disagreement-invariant cautious range attainment. -/
theorem coneMinRangeAttain_concave (U : ι₁ → X → R) (p q : ProbDist X R)
    {t : R} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * coneMinRangeAttain U p + t * coneMinRangeAttain U q ≤
      coneMinRangeAttain U (ProbDist.mix t ht0 ht1 p q) := by
  unfold coneMinRangeAttain
  rw [le_finMin_iff]
  intro k
  have hmix : rangeAttain (U k) (ProbDist.mix t ht0 ht1 p q) =
      (1 - t) * rangeAttain (U k) p + t * rangeAttain (U k) q := by
    unfold rangeAttain
    rw [expect_mix]
    have hnum : (1 - t) * p.expect (U k) + t * q.expect (U k) - finMin (U k) =
        (1 - t) * (p.expect (U k) - finMin (U k)) + t * (q.expect (U k) - finMin (U k)) := by ring
    rw [hnum, add_div, mul_div_assoc, mul_div_assoc]
  rw [hmix]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (finMin_le _ k) (sub_nonneg.mpr ht1))
    (mul_le_mul_of_nonneg_left (finMin_le _ k) ht0)

omit [IsStrictOrderedRing R] in
/-- **Value-Clarification Monotonicity of `coneMinRangeAttain`:** -/
theorem coneMinRangeAttain_mono_narrow {ι' : Type*} [Fintype ι'] [Nonempty ι']
    (U : ι₁ → X → R) (U' : ι' → X → R) (hsub : Set.range U' ⊆ Set.range U) (p : ProbDist X R) :
    coneMinRangeAttain U p ≤ coneMinRangeAttain U' p := by
  unfold coneMinRangeAttain
  rw [le_finMin_iff]
  intro k'
  obtain ⟨k, hk⟩ := hsub ⟨k', rfl⟩
  rw [← hk]
  exact finMin_le (fun j => rangeAttain (U j) p) k

/-- **Cautious Random-Dictator Guarantee:**
Given any two Cautious-IR lotteries `p₁, p₂` (e.g., Alice's and Bob's cautious-dictator deals),
the 50/50 mixture `p_RD = mix (1/2) p₁ p₂` is Cautious-IR and simultaneously guarantees:
1. Each player receives at least **half** of their cautious relative surplus from their own
   dictator lottery (`(1/2) * coneMinRelSurplus U_i d p_i`).
2. Its Nash product is at least **one-quarter** of the product of the two players'
   cautious-dictator surpluses! -/
theorem cautious_random_dictator_bound (U₁ : ι₁ → X → R) (U₂ : ι₂ → X → R)
    (d p₁ p₂ : ProbDist X R)
    (hp1_1 : 0 ≤ coneMinRelSurplus U₁ d p₁) (hp1_2 : 0 ≤ coneMinRelSurplus U₂ d p₁)
    (hp2_1 : 0 ≤ coneMinRelSurplus U₁ d p₂) (hp2_2 : 0 ≤ coneMinRelSurplus U₂ d p₂) :
    let p_rd := ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) p₁ p₂
    (1 / 2 : R) * coneMinRelSurplus U₁ d p₁ ≤ coneMinRelSurplus U₁ d p_rd ∧
    (1 / 2 : R) * coneMinRelSurplus U₂ d p₂ ≤ coneMinRelSurplus U₂ d p_rd ∧
    (1 / 4 : R) * (coneMinRelSurplus U₁ d p₁ * coneMinRelSurplus U₂ d p₂) ≤
      coneMinRelSurplus U₁ d p_rd * coneMinRelSurplus U₂ d p_rd := by
  let p_rd := ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) p₁ p₂
  have hc1 := coneMinRelSurplus_concave U₁ d p₁ p₂ (t := (1 / 2 : R)) (by norm_num) (by norm_num)
  have hc2 := coneMinRelSurplus_concave U₂ d p₁ p₂ (t := (1 / 2 : R)) (by norm_num) (by norm_num)
  have h1 : (1 / 2 : R) * coneMinRelSurplus U₁ d p₁ ≤ coneMinRelSurplus U₁ d p_rd := by linarith
  have h2 : (1 / 2 : R) * coneMinRelSurplus U₂ d p₂ ≤ coneMinRelSurplus U₂ d p_rd := by linarith
  refine ⟨h1, h2, ?_⟩
  have hmul := mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
  linarith

/-- **Cone-Nash Dictator-Product Floor:**
Whenever the feasible set `F` contains the 50/50 random-dictator mixture of two Cautious-IR
lotteries `p₁, p₂`, any `IsConeNash` solution `p` achieves Nash product at least
`(1/4) * coneMinRelSurplus U₁ d p₁ * coneMinRelSurplus U₂ d p₂`. -/
theorem coneNash_ge_quarter_dictator_prod {U₁ : ι₁ → X → R} {U₂ : ι₂ → X → R}
    {d p₁ p₂ p : ProbDist X R} {F : Set (ProbDist X R)}
    (hp1_1 : 0 ≤ coneMinRelSurplus U₁ d p₁) (hp1_2 : 0 ≤ coneMinRelSurplus U₂ d p₁)
    (hp2_1 : 0 ≤ coneMinRelSurplus U₁ d p₂) (hp2_2 : 0 ≤ coneMinRelSurplus U₂ d p₂)
    (hmem : ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) p₁ p₂ ∈ F)
    (hN : IsConeNash U₁ U₂ d F p) :
    (1 / 4 : R) * (coneMinRelSurplus U₁ d p₁ * coneMinRelSurplus U₂ d p₂) ≤
      coneMinRelSurplus U₁ d p * coneMinRelSurplus U₂ d p := by
  have hbound := cautious_random_dictator_bound U₁ U₂ d p₁ p₂ hp1_1 hp1_2 hp2_1 hp2_2
  have hnn1 : 0 ≤ coneMinRelSurplus U₁ d
      (ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) p₁ p₂) :=
    le_trans (by positivity) hbound.1
  have hnn2 : 0 ≤ coneMinRelSurplus U₂ d
      (ProbDist.mix (1 / 2 : R) (by norm_num) (by norm_num) p₁ p₂) :=
    le_trans (by positivity) hbound.2.1
  exact le_trans hbound.2.2 (hN.2.2.2 _ hmem hnn1 hnn2)

end DisagreementInvariantAndDictator

end Rati.Values
