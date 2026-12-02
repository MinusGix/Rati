/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.AlphaCore
import Rati.Bargaining.WeightedROSE

/-!
# Suffix-Protected ROSE, Prefix–Suffix Duality, & the Kingmaker `α`-Core Obstruction

This module resolves the coalitional architecture question for `n ≥ 3` threat-resistant bargaining
(`docs/BARGAINING_PHILOSOPHY.md` §5), completely `ℝ`-free over any linearly ordered field `R`:

1. **§1 All-Prefix `α`-Maximin for Chain-ROSE (`initVal_prefix_ge_alphaMaximin`)**:
   * Although Diffractor's recursive Chain-ROSE (`initVal`) violates suffix-coalition `α`-maximin
     (`chainFrictionGame_suffix_violates_alphaMaximin`), we prove it ALWAYS satisfies
     **all-prefix `α`-maximin**: for every `n`, ordering `σ`, and prefix length `k ≤ n`,
     `alphaMaximin G {σ 0, ..., σ (k-1)} ≤ ∑_{b < k} initVal G σ b`.

2. **§2 The Kingmaker Obstruction Theorems (`kingmakerGame`)**:
   * A 3-player, 3-outcome game (`some true ↦ (10, 0, 0)`, `some false ↦ (0, 0, 10)`,
     `none ↦ (0, 0, 0)`, controlled by Null Player `1`, with passive players `0, 2`) whose
     unique `α`-core point is `![0, 10, 0]`.
   * **`no_joint_prefix_suffix_alphaMaximin`**: NO Pareto-efficient allocation satisfying Sub-Max
     (or Null Player) can simultaneously satisfy Prefix-2 `α`-maximin (`{0, 1} ≥ 10`) and
     Suffix-2 `α`-maximin (`{1, 2} ≥ 10`).
   * **`no_alphaCore_selection_with_subMax`**: NO bargaining rule satisfying Sub-Max (or Null
     Player) can always select from the `α`-core whenever the `α`-core is nonempty.

3. **§3 Suffix-Protected ROSE (`suffixInitId`, `suffixInitVal`, `suffixRoseVal`)**:
   * A **second canonical, axiom-complete `N`-player extension of 2-player ROSE**, defined by
     structural recursion on `n`: fixing first mover `σ 0` to action `v`, recursively evaluating
     the `(n - 1)`-player subgame `subgameHead`, and telescoping
     `P_k = max_v (M_N(v) - ∑_{j ≥ k-1} r(v, j))`.
   * Satisfies **ALL of Diffractor's Propositions 3–13** for arbitrary `n`:
     - Exact `n = 2` coincidence with `rose2` (`suffixInitVal_two_eq`, `suffixRoseVal_two_eq_rose2`),
     - Pareto Efficiency (`suffixInitVal_pareto`, `suffixRoseVal_pareto`),
     - Linearity & Shift-Invariance (`suffixRoseVal_linear`, `suffixRoseVal_shift`),
     - Polynomial `2 n²` `ℝ`-free Lipschitz Continuity (`suffixInitVal_lipschitz`,
       `suffixRoseVal_lipschitz`),
     - Surjective / Redundancy Invariance (`suffixRoseVal_surjective_invariance`),
     - Exact Unified `IsNonProductive` Perturbation Invariance — yielding BOTH Threat-Resistance
       (Prop 7) and Money-Redundancy (Prop 8) (`suffixRoseVal_perturb_invariance`,
       `suffixRoseVal_threat_resistant`, `suffixRoseVal_money_redundant`),
     - Symmetry (`suffixRoseVal_symmetric`) & Null Player (`suffixRoseVal_nullPlayer`),
     - Individual Maximin Dominance (`suffixRoseVal_ge_maximin`, passes Bomb!) & Sub-Max
       (`suffixRoseVal_le_max`),
     - First-Mover Action Monotonicity (`suffixInitId_zero_action_mono`),
     - **AND All-Suffix Coalitional `α`-Maximin (`suffixInitVal_suffix_ge_alphaMaximin`)**:
       for every `n`, ordering `σ`, and suffix start `k ≤ n`,
       `alphaMaximin G {σ k, ..., σ (n-1)} ≤ ∑_{b ≥ k} suffixInitVal G σ b`!

4. **§4 Non-Uniqueness of `N`-Player ROSE & Canonical 2-Block Partition Evaluation**:
   * **`roseVal_ne_suffixRoseVal`**: On `chainFrictionGame`, `suffixInitVal 1 = ![0, 0, 10]`
     (fixing Chain-ROSE's `6 < 10` suffix failure!) and `suffixRoseVal 0 = 4/3 ≠ 8/3 = roseVal 0`,
     proving Propositions 3–13 + `n = 2` coincidence do NOT uniquely characterize Chain-ROSE!
   * **`kingmakerGame_prefix_suffix_duality`**: Under `σ = 1`, Chain-ROSE gives `(10, 0, 0)`
     (prefix-protected) while Suffix-ROSE gives `(0, 0, 10)` (suffix-protected).
   * **`block2Val` & `block2Val_both_blocks_ge_alphaMaximin`**: Canonical evaluation of every
     ordered 2-block partition `(E, W)` of `Fin 3` (using Chain-ROSE average when `|E| = 2` and
     Suffix-ROSE average when `|E| = 1`), guaranteeing BOTH blocks achieve their `α`-maximin.
-/

namespace Rati.Bargaining

open Rati.Math

/-! ### §1 All-Prefix `α`-Maximin for Chain-ROSE -/

section ChainPrefixAlphaMaximin

variable {n : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- The prefix coalition `{σ 0, ..., σ (k - 1)} ⊆ Fin n`. -/
def prefixSet (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun b : Fin n => b.val < k)).image σ

/-- The suffix coalition `{σ k, ..., σ (n - 1)} ⊆ Fin n`. -/
def suffixSet (σ : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  (Finset.univ.filter (fun b : Fin n => k ≤ b.val)).image σ

/-- Key inductive bound for Chain-ROSE: for any `a ≤ c ≤ n - 1 - r`,
`V^σ_{x, a:b} - V^σ_{x, c:b}` is at least the minimum of `∑_{j ∈ [a, c)} U(y, σ j)`
over all profiles `y` agreeing with `x` on ranks `< b`. -/
private theorem contextValAux_sub_ge_min_tail (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n)) :
    ∀ (r : ℕ) (hr : r < n) (a c : ℕ) (hac : a ≤ c) (hc : c ≤ n - 1 - r) (x : ∀ i, G.A i),
      finMin (fun y : ∀ i, G.A i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < c),
          G.U (fun i => if (σ.symm i).val < n - 1 - r then x i else y i) (σ j)) ≤
      contextValAux G σ a r hr x - contextValAux G σ c r hr x
  | 0, hr, a, c, hac, hc, x => by
    unfold contextValAux
    let p : Fin n := σ ⟨n - 1, by omega⟩
    let fC : G.A p → R := fun v =>
      ∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ k.val),
        G.U (Function.update x p v) (σ k)
    rcases finMax_exists fC with ⟨v₀, hv₀⟩
    have hleA :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x p v₀) (σ k) ≤
        finMax (fun v : G.A p =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x p v) (σ k)) :=
      le_finMax (fun v : G.A p =>
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x p v) (σ k)) v₀
    have hsplit :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
          G.U (Function.update x p v₀) (σ k) =
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < c),
          G.U (Function.update x p v₀) (σ k)) +
        (∑ k ∈ Finset.univ.filter (fun k : Fin n => c ≤ k.val),
          G.U (Function.update x p v₀) (σ k)) := by
      rw [← Finset.sum_union]
      · congr 1; ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
        omega
      · rw [Finset.disjoint_left]
        intro k hk1 hk2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk1 hk2
        omega
    have hupd_eq : Function.update x p v₀ =
        (fun i => if (σ.symm i).val < n - 1 - 0 then x i else Function.update x p v₀ i) := by
      funext i
      by_cases hi : i = p
      · subst hi
        have hs : (σ.symm p).val = n - 1 := by simp [p]
        have hlt : ¬ ((σ.symm p).val < n - 1) := by omega
        simp [hlt]
      · have hne : σ.symm i ≠ ⟨n - 1, by omega⟩ := fun h => hi (by simpa [p] using congrArg σ h)
        have hlt : (σ.symm i).val < n - 1 - 0 := by
          have := (σ.symm i).isLt
          have : (σ.symm i).val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        simp [hlt, Function.update_of_ne hi]
    have hmin := finMin_le (fun y : ∀ i, G.A i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < c),
          G.U (fun i => if (σ.symm i).val < n - 1 - 0 then x i else y i) (σ j))
      (Function.update x p v₀)
    rw [← hupd_eq] at hmin
    have hdiff :
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val ∧ k.val < c),
          G.U (Function.update x p v₀) (σ k) ≤
        finMax (fun v : G.A p =>
          ∑ k ∈ Finset.univ.filter (fun k : Fin n => a ≤ k.val),
            G.U (Function.update x p v) (σ k)) - finMax fC := by
      rw [hv₀]; dsimp only [fC]; linarith
    exact le_trans hmin hdiff
  | r + 1, hr, a, c, hac, hc, x => by
    unfold contextValAux
    let p : Fin n := σ ⟨n - 1 - (r + 1), by omega⟩
    let fC : G.A p → R := fun v =>
      contextValAux G σ c r (by omega) (Function.update x p v) -
      contextValAux G σ (n - 1 - r) r (by omega) (Function.update x p v)
    rcases finMax_exists fC with ⟨v₀, hv₀⟩
    have hleA := le_finMax (fun v : G.A p =>
      contextValAux G σ a r (by omega) (Function.update x p v) -
      contextValAux G σ (n - 1 - r) r (by omega) (Function.update x p v)) v₀
    have hcancel :
        contextValAux G σ a r (by omega) (Function.update x p v₀) -
        contextValAux G σ c r (by omega) (Function.update x p v₀) ≤
        finMax (fun v : G.A p =>
          contextValAux G σ a r (by omega) (Function.update x p v) -
          contextValAux G σ (n - 1 - r) r (by omega) (Function.update x p v)) -
        finMax fC := by
      rw [hv₀]; dsimp only [fC]; linarith
    have hih := contextValAux_sub_ge_min_tail G σ r (by omega) a c hac (by omega)
      (Function.update x p v₀)
    refine le_trans ?_ (le_trans hih hcancel)
    refine le_finMin_iff.mpr fun y => ?_
    let y' : ∀ i, G.A i := Function.update y p v₀
    have hmin_y' := finMin_le (fun z : ∀ i, G.A i =>
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => a ≤ j.val ∧ j.val < c),
          G.U (fun i => if (σ.symm i).val < n - 1 - (r + 1) then x i else z i) (σ j)) y'
    have hprof :
        (fun i => if (σ.symm i).val < n - 1 - (r + 1) then x i else y' i) =
        (fun i => if (σ.symm i).val < n - 1 - r then Function.update x p v₀ i else y i) := by
      funext i
      by_cases hi : i = p
      · subst hi
        have hs : (σ.symm p).val = n - 1 - (r + 1) := by simp [p]
        have hlt1 : ¬ ((σ.symm p).val < n - 1 - (r + 1)) := by omega
        have hlt2 : (σ.symm p).val < n - 1 - r := by omega
        simp [hlt1, hlt2, y', Function.update_self]
      · have hne : σ.symm i ≠ ⟨n - 1 - (r + 1), by omega⟩ :=
          fun h => hi (by simpa [p] using congrArg σ h)
        have hne_val : (σ.symm i).val ≠ n - 1 - (r + 1) := fun h => hne (Fin.ext h)
        by_cases hlt : (σ.symm i).val < n - 1 - (r + 1)
        · have hlt2 : (σ.symm i).val < n - 1 - r := by omega
          simp [hlt, hlt2, Function.update_of_ne hi]
        · have hlt2 : ¬ ((σ.symm i).val < n - 1 - r) := by omega
          simp [hlt, hlt2, y', Function.update_of_ne hi]
    rw [hprof] at hmin_y'
    exact hmin_y'

/-- **All-Prefix Coalitional `α`-Maximin for Chain-ROSE (`initVal_prefix_ge_alphaMaximin`)**:
For EVERY `n`-player game `G`, ordering `σ : Equiv.Perm (Fin n)`, and prefix length `k ≤ n`,
the sum of Chain-ROSE initiative payoffs over the first `k` players is at least the coalitional
`α`-maximin value of that prefix coalition `{σ 0, ..., σ (k - 1)}`! -/
theorem initVal_prefix_ge_alphaMaximin (G : NPlayerGame n R) (σ : Equiv.Perm (Fin n))
    (k : ℕ) (hk : k ≤ n) :
    alphaMaximin G (prefixSet σ k) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), initVal G σ b := by
  have htelesc :
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), initVal G σ b =
      prefixMax G σ k := by
    induction k with
    | zero =>
      have hemp : Finset.univ.filter (fun b : Fin n => b.val < 0) = ∅ := by
        ext b; simp
      rw [hemp, Finset.sum_empty]
      simp [prefixMax]
    | succ m ih =>
      have hm : m ≤ n := by omega
      let bm : Fin n := ⟨m, by omega⟩
      have hmem : bm ∈ Finset.univ.filter (fun b : Fin n => b.val < m + 1) := by
        simp [bm]
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.univ.filter (fun b : Fin n => b.val < m + 1)).erase bm =
          Finset.univ.filter (fun b : Fin n => b.val < m) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, bm,
          ne_eq, Fin.ext_iff]
        omega
      rw [herase, ih hm]
      unfold initVal
      dsimp [bm]
      ring
  rw [htelesc]
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · have hemp : prefixSet σ 0 = ∅ := by
      ext i; simp [prefixSet]
    rw [hemp, alphaMaximin_empty]
    simp [prefixMax]
  · rcases Nat.eq_or_lt_of_le hk with hkn | hklt
    · subst hkn
      have huniv : prefixSet σ k = Finset.univ := by
        ext i
        simp only [prefixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          iff_true]
        exact ⟨σ.symm i, (σ.symm i).isLt, σ.apply_symm_apply i⟩
      rw [huniv, alphaMaximin_univ, prefixMax_top G σ hkpos]
    · have hcond : 0 < k ∧ k ≤ n := ⟨hkpos, hk⟩
      simp only [prefixMax, hcond, and_self, ↓reduceDIte, contextVal]
      let r : ℕ := n - 1 - k
      have hr_eq : n - 1 - (k - 1) = r + 1 := by omega
      unfold alphaMaximin
      refine finMax_le_iff.mpr fun xS => ?_
      let x0 : ∀ i, G.A i := fun i =>
        if h : i ∈ prefixSet σ k then xS ⟨i, h⟩ else Classical.arbitrary _
      refine le_trans ?_ (le_finMax (fun x : ∀ i, G.A i =>
        contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x) x0)
      have hctx_eq : contextValAux G σ 0 (n - 1 - (k - 1)) (by omega) x0 =
          contextValAux G σ 0 (r + 1) (by omega) x0 := by
        congr 1
      rw [hctx_eq]
      unfold contextValAux
      let p : Fin n := σ ⟨n - 1 - (r + 1), by omega⟩
      refine le_trans ?_ (le_finMax (fun v : G.A p =>
        contextValAux G σ 0 r (by omega) (Function.update x0 p v) -
        contextValAux G σ (n - 1 - r) r (by omega) (Function.update x0 p v)) (x0 p))
      rw [Function.update_eq_self]
      have hsub := contextValAux_sub_ge_min_tail G σ r (by omega) 0 (n - 1 - r)
        (by omega) (by omega) x0
      refine le_trans ?_ hsub
      refine le_finMin_iff.mpr fun y => ?_
      let xC : ∀ i : {j : Fin n // j ∉ prefixSet σ k}, G.A i.1 := fun i => y i.1
      refine le_trans (finMin_le _ xC) ?_
      have hsum_eq :
          ∑ i ∈ prefixSet σ k, G.U (combineProfile G (prefixSet σ k) xS xC) i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val < n - 1 - r),
            G.U (fun i => if (σ.symm i).val < n - 1 - r then x0 i else y i) (σ j) := by
        have hfilt : Finset.univ.filter (fun j : Fin n => 0 ≤ j.val ∧ j.val < n - 1 - r) =
            Finset.univ.filter (fun b : Fin n => b.val < k) := by
          ext j
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          omega
        rw [hfilt]
        have himg : ∑ i ∈ prefixSet σ k, G.U (combineProfile G (prefixSet σ k) xS xC) i =
            ∑ j ∈ Finset.univ.filter (fun b : Fin n => b.val < k),
              G.U (combineProfile G (prefixSet σ k) xS xC) (σ j) := by
          unfold prefixSet
          exact Finset.sum_image (fun a _ b _ h => σ.injective h)
        rw [himg]
        refine Finset.sum_congr rfl fun j _ => ?_
        congr 1; funext i
        by_cases hi : i ∈ prefixSet σ k
        · have hlt : (σ.symm i).val < n - 1 - r := by
            rcases Finset.mem_image.mp hi with ⟨b, hb, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            simp only [Equiv.symm_apply_apply]
            omega
          simp [combineProfile, hi, hlt, x0]
        · have hnlt : ¬ ((σ.symm i).val < n - 1 - r) := by
            intro hlt
            apply hi
            refine Finset.mem_image.mpr ⟨σ.symm i, ?_, σ.apply_symm_apply i⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            omega
          simp [combineProfile, hi, hnlt, xC]
      rw [hsum_eq]

end ChainPrefixAlphaMaximin

/-! ### §2 The Kingmaker Obstruction Theorems -/

section KingmakerObstruction

/-- Action types for the 3-player **Kingmaker Game**:
Player `1` (a Null Player with `U_1 ≡ 0`) chooses `Option Bool`:
* `some true`  → `(10, 0, 0)` (favor Player `0`)
* `some false` → `(0, 0, 10)` (favor Player `2`)
* `none`       → `(0, 0, 0)`  (veto / burn both)
Players `0` and `2` are passive (`PUnit`). -/
def kingmakerAct : Fin 3 → Type
  | ⟨0, _⟩ => PUnit
  | ⟨1, _⟩ => Option Bool
  | ⟨2, _⟩ => PUnit

instance (i : Fin 3) : Fintype (kingmakerAct i) :=
  match i with
  | ⟨0, _⟩ => inferInstanceAs (Fintype PUnit)
  | ⟨1, _⟩ => inferInstanceAs (Fintype (Option Bool))
  | ⟨2, _⟩ => inferInstanceAs (Fintype PUnit)

instance (i : Fin 3) : Nonempty (kingmakerAct i) :=
  match i with
  | ⟨0, _⟩ => ⟨PUnit.unit⟩
  | ⟨1, _⟩ => ⟨none⟩
  | ⟨2, _⟩ => ⟨PUnit.unit⟩

def kingmakerPayoff : Option Bool → Fin 3 → ℚ
  | some true  => ![10, 0, 0]
  | some false => ![0, 0, 10]
  | none       => ![0, 0, 0]

/-- The 3-player, 3-outcome **Kingmaker Game**: Player `1` is a Null Player (`U_1 ≡ 0`),
yet `v_α({0, 1}) = v_α({1, 2}) = 10 = M` while `v_α({0, 2}) = 0`, making `![0, 10, 0]` the
unique point in the `α`-core! -/
def kingmakerGame : NPlayerGame.{0, 0} 3 ℚ where
  A := kingmakerAct
  U x := kingmakerPayoff (x 1)

private def mkKM (a : Option Bool) : ∀ i, kingmakerGame.A i
  | ⟨0, _⟩ => PUnit.unit
  | ⟨1, _⟩ => a
  | ⟨2, _⟩ => PUnit.unit

theorem kingmakerGame_null1 (x : ∀ i, kingmakerGame.A i) : kingmakerGame.U x 1 = 0 := by
  change kingmakerPayoff (x 1) 1 = 0
  rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]

theorem kingmakerGame_maxPayoff1 : maxPayoff kingmakerGame 1 = 0 := by
  unfold maxPayoff
  have hfun : (fun x : ∀ i, kingmakerGame.A i => kingmakerGame.U x 1) = fun _ => 0 :=
    funext kingmakerGame_null1
  rw [hfun, finMax_const]

theorem kingmakerGame_maxSurplus :
    finMax (fun x : ∀ i, kingmakerGame.A i => ∑ i : Fin 3, kingmakerGame.U x i) = 10 := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun x => ?_
    rw [Fin.sum_univ_three]
    change kingmakerPayoff (x 1) 0 + kingmakerPayoff (x 1) 1 + kingmakerPayoff (x 1) 2 ≤ 10
    rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
  · have h := le_finMax (fun x : ∀ i, kingmakerGame.A i => ∑ i : Fin 3, kingmakerGame.U x i)
      (mkKM (some true))
    have hval : ∑ i : Fin 3, kingmakerGame.U (mkKM (some true)) i = 10 := by
      rw [Fin.sum_univ_three]
      change kingmakerPayoff (some true) 0 + kingmakerPayoff (some true) 1 +
        kingmakerPayoff (some true) 2 = 10
      norm_num [kingmakerPayoff]
    linarith

theorem kingmakerGame_alphaMaximin_01 :
    alphaMaximin kingmakerGame ({0, 1} : Finset (Fin 3)) = 10 := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun xS => ?_
    let xC : ∀ k : {j : Fin 3 // j ∉ ({0, 1} : Finset (Fin 3))}, kingmakerGame.A k.1 :=
      fun k => mkKM (some true) k.1
    refine le_trans (finMin_le _ xC) ?_
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    let x := combineProfile kingmakerGame {0, 1} xS xC
    change kingmakerPayoff (x 1) 0 + kingmakerPayoff (x 1) 1 ≤ 10
    rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
  · let xS : ∀ k : {j : Fin 3 // j ∈ ({0, 1} : Finset (Fin 3))}, kingmakerGame.A k.1 :=
      fun k => mkKM (some true) k.1
    refine le_trans ?_ (le_finMax _ xS)
    refine le_finMin_iff.mpr fun xC => ?_
    rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)]
    have h1 : (combineProfile kingmakerGame {0, 1} xS xC 1 : Option Bool) = some true := by
      simp [combineProfile, xS, mkKM]; rfl
    change (10 : ℚ) ≤ kingmakerPayoff (combineProfile kingmakerGame {0, 1} xS xC 1) 0 +
      kingmakerPayoff (combineProfile kingmakerGame {0, 1} xS xC 1) 1
    rw [h1]; norm_num [kingmakerPayoff]

theorem kingmakerGame_alphaMaximin_12 :
    alphaMaximin kingmakerGame ({1, 2} : Finset (Fin 3)) = 10 := by
  apply le_antisymm
  · refine finMax_le_iff.mpr fun xS => ?_
    let xC : ∀ k : {j : Fin 3 // j ∉ ({1, 2} : Finset (Fin 3))}, kingmakerGame.A k.1 :=
      fun k => mkKM (some false) k.1
    refine le_trans (finMin_le _ xC) ?_
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    let x := combineProfile kingmakerGame {1, 2} xS xC
    change kingmakerPayoff (x 1) 1 + kingmakerPayoff (x 1) 2 ≤ 10
    rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
  · let xS : ∀ k : {j : Fin 3 // j ∈ ({1, 2} : Finset (Fin 3))}, kingmakerGame.A k.1 :=
      fun k => mkKM (some false) k.1
    refine le_trans ?_ (le_finMax _ xS)
    refine le_finMin_iff.mpr fun xC => ?_
    rw [Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)]
    have h1 : (combineProfile kingmakerGame {1, 2} xS xC 1 : Option Bool) = some false := by
      simp [combineProfile, xS, mkKM]; rfl
    change (10 : ℚ) ≤ kingmakerPayoff (combineProfile kingmakerGame {1, 2} xS xC 1) 1 +
      kingmakerPayoff (combineProfile kingmakerGame {1, 2} xS xC 1) 2
    rw [h1]; norm_num [kingmakerPayoff]

/-- **The `α`-Core of `kingmakerGame` Is Nonempty and Forces `pay 1 ≥ 10`!** -/
theorem kingmakerGame_alphaCore_unique :
    InAlphaCore kingmakerGame ![0, 10, 0] ∧
    ∀ pay : Fin 3 → ℚ, InAlphaCore kingmakerGame pay → 10 ≤ pay 1 := by
  constructor
  · refine ⟨by rw [kingmakerGame_maxSurplus, Fin.sum_univ_three]; norm_num, fun S => ?_⟩
    refine finMax_le_iff.mpr fun xS => ?_
    by_cases h1 : (1 : Fin 3) ∈ S
    · let xC : ∀ k : {j : Fin 3 // j ∉ S}, kingmakerGame.A k.1 := fun k => mkKM none k.1
      refine le_trans (finMin_le _ xC) ?_
      let x := combineProfile kingmakerGame S xS xC
      have hle10 : ∑ i ∈ S, kingmakerGame.U x i ≤ 10 := by
        have hnn : ∀ i : Fin 3, 0 ≤ kingmakerGame.U x i := fun i => by
          change 0 ≤ kingmakerPayoff (x 1) i
          fin_cases i <;> rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
        calc ∑ i ∈ S, kingmakerGame.U x i
            ≤ ∑ i : Fin 3, kingmakerGame.U x i := Finset.sum_le_univ_sum_of_nonneg hnn
          _ ≤ 10 := by
              rw [Fin.sum_univ_three]
              change kingmakerPayoff (x 1) 0 + kingmakerPayoff (x 1) 1 +
                kingmakerPayoff (x 1) 2 ≤ 10
              rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
      have hrhs : (10 : ℚ) ≤ ∑ i ∈ S, (![0, 10, 0] : Fin 3 → ℚ) i := by
        rw [← Finset.add_sum_erase _ _ h1]
        have hnn : 0 ≤ ∑ i ∈ S.erase 1, (![0, 10, 0] : Fin 3 → ℚ) i :=
          Finset.sum_nonneg fun i _ => by fin_cases i <;> norm_num
        have h1val : (![0, 10, 0] : Fin 3 → ℚ) 1 = 10 := by norm_num
        linarith
      linarith
    · -- `1 ∉ S`: Player `1` counters with `none` → all utilities are `0`!
      let xC : ∀ k : {j : Fin 3 // j ∉ S}, kingmakerGame.A k.1 := fun k => mkKM none k.1
      refine le_trans (finMin_le _ xC) ?_
      have hx1 : (combineProfile kingmakerGame S xS xC 1 : Option Bool) = none := by
        simp [combineProfile, h1, xC, mkKM]; rfl
      have hzero : ∑ i ∈ S, kingmakerGame.U (combineProfile kingmakerGame S xS xC) i = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        change kingmakerPayoff (combineProfile kingmakerGame S xS xC 1) i = 0
        rw [hx1]; fin_cases i <;> norm_num [kingmakerPayoff]
      rw [hzero]
      exact Finset.sum_nonneg fun i _ => by fin_cases i <;> norm_num
  · intro pay ⟨hpar, hcoal⟩
    rw [kingmakerGame_maxSurplus, Fin.sum_univ_three] at hpar
    have h01 := hcoal {0, 1}
    have h12 := hcoal {1, 2}
    rw [kingmakerGame_alphaMaximin_01, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h01
    rw [kingmakerGame_alphaMaximin_12, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at h12
    linarith

/-- **Obstruction 1 — Impossibility of Simultaneous Prefix-2 and Suffix-2 `α`-Maximin**:
On `kingmakerGame`, NO Pareto-efficient allocation satisfying Sub-Max (`pay 1 ≤ maxPayoff 1 = 0`)
can simultaneously satisfy Prefix-2 `α`-maximin (`pay 0 + pay 1 ≥ v_α({0, 1})`) AND
Suffix-2 `α`-maximin (`pay 1 + pay 2 ≥ v_α({1, 2})`)! -/
theorem no_joint_prefix_suffix_alphaMaximin (pay : Fin 3 → ℚ)
    (hpar : ∑ i : Fin 3, pay i =
      finMax (fun x : ∀ i, kingmakerGame.A i => ∑ i : Fin 3, kingmakerGame.U x i))
    (hsub : pay 1 ≤ maxPayoff kingmakerGame 1) :
    ¬ (alphaMaximin kingmakerGame {0, 1} ≤ pay 0 + pay 1 ∧
       alphaMaximin kingmakerGame {1, 2} ≤ pay 1 + pay 2) := by
  rintro ⟨h01, h12⟩
  rw [kingmakerGame_maxSurplus, Fin.sum_univ_three] at hpar
  rw [kingmakerGame_maxPayoff1] at hsub
  rw [kingmakerGame_alphaMaximin_01] at h01
  rw [kingmakerGame_alphaMaximin_12] at h12
  linarith

/-- **Obstruction 2 — Impossibility of `α`-Core Selection under Sub-Max (or Null Player)**:
NO 3-player bargaining rule satisfying Sub-Max (even just for Null Players!) can always select
an allocation in `InAlphaCore G` whenever `InAlphaCore G` is nonempty. -/
theorem no_alphaCore_selection_with_subMax
    (Φ : NPlayerGame.{0, 0} 3 ℚ → Fin 3 → ℚ)
    (hsub : ∀ (G : NPlayerGame.{0, 0} 3 ℚ) (i : Fin 3), Φ G i ≤ maxPayoff G i) :
    ∃ G : NPlayerGame.{0, 0} 3 ℚ,
      (∃ pay, InAlphaCore G pay) ∧ ¬ InAlphaCore G (Φ G) := by
  refine ⟨kingmakerGame, ⟨![0, 10, 0], kingmakerGame_alphaCore_unique.1⟩, fun hcore => ?_⟩
  have h10 := kingmakerGame_alphaCore_unique.2 (Φ kingmakerGame) hcore
  have hle0 := hsub kingmakerGame 1
  rw [kingmakerGame_maxPayoff1] at hle0
  linarith

end KingmakerObstruction

/-! ### §3 Suffix-Protected ROSE (`suffixInitId`, `suffixInitVal`, `suffixRoseVal`) -/

section SuffixProtectedROSE

universe uR uA
variable {R : Type uR} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Relabel players of an `n`-player game `G` along `σ : Equiv.Perm (Fin n)`:
new rank `k` plays the role of original player `σ k`. -/
def NPlayerGame.permute {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n)) :
    NPlayerGame.{uR, uA} n R where
  A k := G.A (σ k)
  U x k := G.U (fun i => cast (congrArg G.A (σ.apply_symm_apply i)) (x (σ.symm i))) (σ k)

/-- Pull back a profile `y` of `G` to a profile of `G.permute σ`. -/
def pullProfile {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (y : ∀ i, G.A i) : ∀ k, (G.permute σ).A k :=
  fun k => y (σ k)

/-- Push forward a profile `x` of `G.permute σ` to a profile of `G`. -/
def pushProfile {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (x : ∀ k, (G.permute σ).A k) : ∀ i, G.A i :=
  fun i => cast (congrArg G.A (σ.apply_symm_apply i)) (x (σ.symm i))

theorem pushProfile_pullProfile {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (y : ∀ i, G.A i) :
    pushProfile G σ (pullProfile G σ y) = y := by
  funext i
  dsimp [pushProfile, pullProfile]
  have h : ∀ (j : Fin n) (hj : σ j = i), cast (congrArg G.A hj) (y (σ j)) = y i := by
    rintro j rfl; rfl
  exact h (σ.symm i) (σ.apply_symm_apply i)

theorem pullProfile_pushProfile {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (x : ∀ k, (G.permute σ).A k) :
    pullProfile G σ (pushProfile G σ x) = x := by
  funext k
  dsimp [pushProfile, pullProfile]
  have h : ∀ (j : Fin n) (hj : σ j = σ k),
      cast (congrArg G.A hj) (x j) = x k := by
    intro j hj
    have heq : j = k := σ.injective hj
    subst heq; rfl
  exact h (σ.symm (σ k)) (σ.apply_symm_apply (σ k))

theorem pushProfile_apply_eq {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (x : ∀ k, (G.permute σ).A k) (k i : Fin n) (h : σ k = i) :
    pushProfile G σ x i = cast (congrArg G.A h) (x k) := by
  subst h
  exact congrFun (pullProfile_pushProfile G σ x) k

theorem pushProfile_surjective {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n)) :
    Function.Surjective (pushProfile G σ) :=
  fun y => ⟨pullProfile G σ y, pushProfile_pullProfile G σ y⟩

/-- Fix player `0` to action `v` and restrict to the remaining `n` players `j.succ`. -/
def NPlayerGame.subgameHead {n : ℕ} (G : NPlayerGame.{uR, uA} (n + 1) R) (v : G.A 0) :
    NPlayerGame.{uR, uA} n R where
  A j := G.A j.succ
  U x j := G.U (Fin.cons v x) j.succ

/-- Combine a head action `v : G.A 0` and a tail profile `x : ∀ j : Fin n, G.A j.succ`. -/
theorem cons_surjective {n : ℕ} (G : NPlayerGame.{uR, uA} (n + 1) R) :
    Function.Surjective (fun p : G.A 0 × (∀ j : Fin n, G.A j.succ) => Fin.cons p.1 p.2) := by
  intro y
  refine ⟨(y 0, fun j => y j.succ), ?_⟩
  funext i
  refine Fin.cases ?_ ?_ i
  · simp
  · intro j; simp

/-- Maximum grand-coalition surplus in `G` when player `0` plays `v`. -/
def headMaxSurplus {n : ℕ} (G : NPlayerGame.{uR, uA} (n + 1) R) (v : G.A 0) : R :=
  finMax (fun x : ∀ j : Fin n, G.A j.succ => ∑ i : Fin (n + 1), G.U (Fin.cons v x) i)

mutual
/-- **Recursive Suffix-Protected ROSE (`suffixInitId` & `suffixPrefixId`)** for the identity
ordering `(0, 1, ..., n - 1)`, defined by structural recursion on `n`:
* For `n = 0`: empty allocation.
* For `n + 1`:
  - `suffixPrefixId G 0 = 0`,
  - `suffixPrefixId G (k + 1) = max_{v ∈ A_0} (M_N(v) - ∑_{j ≥ k} suffixInitId (G.subgameHead v) j)`,
  - `suffixInitId G b = suffixPrefixId G (b + 1) - suffixPrefixId G b`. -/
def suffixPrefixId : {n : ℕ} → (G : NPlayerGame.{uR, uA} n R) → ℕ → R
  | 0, _, _ => 0
  | _ + 1, _, 0 => 0
  | n + 1, G, k + 1 =>
    finMax (fun v : G.A 0 =>
      headMaxSurplus G v -
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => k ≤ j.val),
        suffixInitId (G.subgameHead v) j)

def suffixInitId : {n : ℕ} → (G : NPlayerGame.{uR, uA} n R) → Fin n → R
  | 0, _, i => i.elim0
  | n + 1, G, b => suffixPrefixId G (b.val + 1) - suffixPrefixId G b.val
end

/-- **Suffix-Protected Initiative Value** for an arbitrary ordering `σ : Equiv.Perm (Fin n)`:
`suffixInitVal G σ b` is the payoff to rank-`b` player `σ b`. -/
def suffixInitVal {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n)) (b : Fin n) : R :=
  suffixInitId (G.permute σ) b

/-- **Suffix-Protected ROSE Value (`suffixRoseVal`)**:
Uniform average of `suffixInitVal G σ (σ.symm i)` over all `n!` orderings `σ ∈ S_n`. -/
def suffixRoseVal {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (i : Fin n) : R :=
  (∑ σ : Equiv.Perm (Fin n), suffixInitVal G σ (σ.symm i)) / ((n.factorial : ℕ) : R)

/-! #### Basic Telescoping & Pareto Efficiency (Prop 4) -/

private theorem finMax_prod_curry {α β R : Type*} [Fintype α] [Nonempty α]
    [Fintype β] [Nonempty β] [LinearOrder R] (f : α × β → R) :
    finMax f = finMax (fun a => finMax (fun b => f (a, b))) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun p =>
      le_trans (le_finMax (fun b => f (p.1, b)) p.2)
        (le_finMax (fun a => finMax (fun b => f (a, b))) p.1)
  · exact finMax_le_iff.mpr fun a => finMax_le_iff.mpr fun b => le_finMax f (a, b)

/-- Telescoping prefix sum for `suffixInitId`. -/
theorem sum_suffixInitId_lt {n : ℕ} (G : NPlayerGame.{uR, uA} n R) :
    ∀ k : ℕ, k ≤ n →
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), suffixInitId G b =
        suffixPrefixId G k
  | 0, _ => by
    have hemp : Finset.univ.filter (fun b : Fin n => b.val < 0) = ∅ := by ext b; simp
    rw [hemp, Finset.sum_empty]
    cases n <;> simp [suffixPrefixId]
  | k + 1, hk => by
    cases n with
    | zero => omega
    | succ m =>
      let bk : Fin (m + 1) := ⟨k, by omega⟩
      have hmem : bk ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1) := by
        simp [bk]
      rw [← Finset.add_sum_erase _ _ hmem]
      have herase : (Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1)).erase bk =
          Finset.univ.filter (fun b : Fin (m + 1) => b.val < k) := by
        ext b
        simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and, bk,
          ne_eq, Fin.ext_iff]
        omega
      rw [herase, sum_suffixInitId_lt G k (by omega)]
      simp only [suffixInitId, bk]
      ring

/-- At `k = n + 1`, `suffixPrefixId G (n + 1)` equals the global maximum social surplus `M`. -/
theorem suffixPrefixId_top {n : ℕ} (G : NPlayerGame.{uR, uA} (n + 1) R) :
    suffixPrefixId G (n + 1) = finMax (fun y : ∀ i, G.A i => ∑ i : Fin (n + 1), G.U y i) := by
  simp only [suffixPrefixId]
  have hemp : Finset.univ.filter (fun j : Fin n => n ≤ j.val) = ∅ := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]; omega
  simp_rw [hemp, Finset.sum_empty, sub_zero, headMaxSurplus]
  rw [← finMax_prod_curry (fun p : G.A 0 × (∀ j : Fin n, G.A j.succ) =>
    ∑ i : Fin (n + 1), G.U (Fin.cons p.1 p.2) i)]
  exact finMax_comp_surj (fun y : ∀ i, G.A i => ∑ i : Fin (n + 1), G.U y i) (cons_surjective G)

/-- **Pareto Efficiency of `suffixInitId`**: `∑_b suffixInitId G b = maxSurplus G`. -/
theorem suffixInitId_pareto {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (hn : 0 < n) :
    ∑ b : Fin n, suffixInitId G b = finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) := by
  cases n with
  | zero => omega
  | succ m =>
    have huniv : (Finset.univ : Finset (Fin (m + 1))) =
        Finset.univ.filter (fun b : Fin (m + 1) => b.val < m + 1) := by
      ext b; simp
    conv_lhs => rw [huniv]
    rw [sum_suffixInitId_lt G (m + 1) le_rfl]
    exact suffixPrefixId_top G

/-- Telescoping suffix sum: `∑_{b ≥ k} suffixInitId G b = M - suffixPrefixId G k`. -/
theorem sum_suffixInitId_ge {n : ℕ} (G : NPlayerGame.{uR, uA} (n + 1) R) (k : ℕ) (hk : k ≤ n + 1) :
    ∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => k ≤ b.val), suffixInitId G b =
      finMax (fun y : ∀ i, G.A i => ∑ i : Fin (n + 1), G.U y i) - suffixPrefixId G k := by
  have hsplit :
      (∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => b.val < k), suffixInitId G b) +
      (∑ b ∈ Finset.univ.filter (fun b : Fin (n + 1) => k ≤ b.val), suffixInitId G b) =
      ∑ b : Fin (n + 1), suffixInitId G b := by
    rw [← Finset.sum_union]
    · congr 1; ext b; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        iff_true]; omega
    · rw [Finset.disjoint_left]
      intro b h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  rw [sum_suffixInitId_lt G k hk, suffixInitId_pareto G (by omega)] at hsplit
  linarith

/-- Helper: `maxSurplus (G.permute σ) = maxSurplus G`. -/
theorem maxSurplus_permute {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n)) :
    finMax (fun x : ∀ k, (G.permute σ).A k => ∑ k : Fin n, (G.permute σ).U x k) =
    finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) := by
  have hfn : (fun x : ∀ k, (G.permute σ).A k => ∑ k : Fin n, (G.permute σ).U x k) =
      fun x => ∑ i : Fin n, G.U (pushProfile G σ x) i := by
    funext x
    exact Equiv.sum_comp σ (fun i => G.U (pushProfile G σ x) i)
  rw [hfn]
  exact finMax_comp_surj (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) (pushProfile_surjective G σ)

/-- **Proposition 4 — Pareto Efficiency of `suffixInitVal` and `suffixRoseVal`**. -/
theorem suffixInitVal_pareto {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (hn : 0 < n) :
    ∑ b : Fin n, suffixInitVal G σ b = finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) := by
  unfold suffixInitVal
  rw [suffixInitId_pareto (G.permute σ) hn, maxSurplus_permute G σ]

theorem suffixRoseVal_pareto {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (hn : 0 < n) :
    ∑ i : Fin n, suffixRoseVal G i = finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) := by
  unfold suffixRoseVal
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ σ : Equiv.Perm (Fin n),
      ∑ i : Fin n, suffixInitVal G σ (σ.symm i) =
        finMax (fun y : ∀ i, G.A i => ∑ i : Fin n, G.U y i) := fun σ => by
    rw [Equiv.sum_comp σ.symm (suffixInitVal G σ)]
    exact suffixInitVal_pareto G σ hn
  rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n.factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  exact mul_div_cancel_left₀ _ hne

/-! #### Exact `n = 2` Coincidence with 2-Player ROSE -/

/-- Exact evaluation of `suffixInitVal` on a 2-player game `G.toNPlayer`: coincides identically
with `initROSE₁`, `yieldROSE₂`, `initROSE₂`, `yieldROSE₁`! -/
theorem suffixInitVal_two_eq {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    suffixInitVal G.toNPlayer 1 0 = initROSE₁ G ∧
    suffixInitVal G.toNPlayer 1 1 = yieldROSE₂ G ∧
    suffixInitVal G.toNPlayer (Equiv.swap 0 1) 0 = initROSE₂ G ∧
    suffixInitVal G.toNPlayer (Equiv.swap 0 1) 1 = yieldROSE₁ G := by
  let H := G.toNPlayer
  have hM : finMax (fun y : ∀ i, H.A i => ∑ i : Fin 2, H.U y i) = maxSurplus G := by
    unfold maxSurplus
    let toPair : (∀ i, H.A i) → A × B := fun y => (y 0, y 1)
    let fromPair : A × B → ∀ i, H.A i := fun p i => match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
    have hsurj : Function.Surjective toPair := fun p => ⟨fromPair p, rfl⟩
    rw [← finMax_comp_surj _ hsurj]
    congr 1; funext y; rw [Fin.sum_univ_two]; rfl
  have h0_id : suffixInitVal H 1 0 = initROSE₁ G := by
    unfold suffixInitVal suffixInitId suffixPrefixId headMaxSurplus
    simp only [Fin.val_zero, Nat.zero_add, sub_zero]
    have hfilt : Finset.univ.filter (fun j : Fin 1 => 0 ≤ j.val) = {0} := by decide
    simp_rw [hfilt, Finset.sum_singleton]
    unfold initROSE₁ extractSurp₁
    congr 1; funext a
    have h1 : finMax (fun x : ∀ j : Fin 1, (H.permute 1).A j.succ =>
        ∑ i : Fin 2, (H.permute 1).U (Fin.cons a x) i) =
        finMax (fun b : B => G.u₁ a b + G.u₂ a b) := by
      let toB : (∀ j : Fin 1, (H.permute 1).A j.succ) → B := fun x => x 0
      have hsurj : Function.Surjective toB := fun b =>
        ⟨fun j => match j with | ⟨0, _⟩ => b, rfl⟩
      rw [← finMax_comp_surj _ hsurj]
      congr 1; funext x; rw [Fin.sum_univ_two]; rfl
    have h2 : suffixInitId ((H.permute 1).subgameHead a) 0 = finMax (fun b : B => G.u₂ a b) := by
      rw [show suffixInitId ((H.permute 1).subgameHead a) 0 =
          ∑ b : Fin 1, suffixInitId ((H.permute 1).subgameHead a) b from by simp,
        suffixInitId_pareto _ (by omega)]
      let toB : (∀ j : Fin 1, ((H.permute 1).subgameHead a).A j) → B := fun x => x 0
      have hsurj : Function.Surjective toB := fun b =>
        ⟨fun j => match j with | ⟨0, _⟩ => b, rfl⟩
      rw [← finMax_comp_surj _ hsurj]
      congr 1; funext x; rw [Fin.sum_univ_one]; rfl
    rw [h1, h2]
  have h1_id : suffixInitVal H 1 1 = yieldROSE₂ G := by
    have hp := suffixInitVal_pareto H 1 (by omega)
    rw [Fin.sum_univ_two, h0_id, hM] at hp
    unfold yieldROSE₂; linarith
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have h0_sw : suffixInitVal H sw 0 = initROSE₂ G := by
    unfold suffixInitVal suffixInitId suffixPrefixId headMaxSurplus
    simp only [Fin.val_zero, Nat.zero_add, sub_zero]
    have hfilt : Finset.univ.filter (fun j : Fin 1 => 0 ≤ j.val) = {0} := by decide
    simp_rw [hfilt, Finset.sum_singleton]
    unfold initROSE₂ extractSurp₂
    have hsw0 : sw 0 = 1 := by decide
    have hsw1 : sw 1 = 0 := by decide
    change finMax (fun b : B => _) = _
    congr 1; funext b
    have h1 : finMax (fun x : ∀ j : Fin 1, (H.permute sw).A j.succ =>
        ∑ i : Fin 2, (H.permute sw).U (Fin.cons b x) i) =
        finMax (fun a : A => G.u₁ a b + G.u₂ a b) := by
      let toA : (∀ j : Fin 1, (H.permute sw).A j.succ) → A := fun x => x 0
      have hsurj : Function.Surjective toA := fun a =>
        ⟨fun j => match j with | ⟨0, _⟩ => a, rfl⟩
      rw [← finMax_comp_surj _ hsurj]
      congr 1; funext x
      rw [Fin.sum_univ_two]
      change H.U (pushProfile H sw (Fin.cons b x)) (sw 0) +
        H.U (pushProfile H sw (Fin.cons b x)) (sw 1) = G.u₁ (x 0) b + G.u₂ (x 0) b
      have hp0 : pushProfile H sw (Fin.cons b x) 0 = (x 0 : H.A 0) := by
        rw [pushProfile_apply_eq H sw (Fin.cons b x) 1 0 hsw1]; rfl
      have hp1 : pushProfile H sw (Fin.cons b x) 1 = (b : H.A 1) := by
        rw [pushProfile_apply_eq H sw (Fin.cons b x) 0 1 hsw0]; rfl
      rw [hsw0, hsw1]
      change G.u₂ (pushProfile H sw (Fin.cons b x) 0) (pushProfile H sw (Fin.cons b x) 1) +
        G.u₁ (pushProfile H sw (Fin.cons b x) 0) (pushProfile H sw (Fin.cons b x) 1) = _
      rw [hp0, hp1]; ring
    have h2 : suffixInitId ((H.permute sw).subgameHead b) 0 = finMax (fun a : A => G.u₁ a b) := by
      rw [show suffixInitId ((H.permute sw).subgameHead b) 0 =
          ∑ j : Fin 1, suffixInitId ((H.permute sw).subgameHead b) j from by simp,
        suffixInitId_pareto _ (by omega)]
      let toA : (∀ j : Fin 1, ((H.permute sw).subgameHead b).A j) → A := fun x => x 0
      have hsurj : Function.Surjective toA := fun a =>
        ⟨fun j => match j with | ⟨0, _⟩ => a, rfl⟩
      rw [← finMax_comp_surj _ hsurj]
      congr 1; funext x
      rw [Fin.sum_univ_one]
      change H.U (pushProfile H sw (Fin.cons b x)) (sw 1) = G.u₁ (x 0) b
      have hp0 : pushProfile H sw (Fin.cons b x) 0 = (x 0 : H.A 0) := by
        rw [pushProfile_apply_eq H sw (Fin.cons b x) 1 0 hsw1]; rfl
      have hp1 : pushProfile H sw (Fin.cons b x) 1 = (b : H.A 1) := by
        rw [pushProfile_apply_eq H sw (Fin.cons b x) 0 1 hsw0]; rfl
      rw [hsw1]
      change G.u₁ (pushProfile H sw (Fin.cons b x) 0) (pushProfile H sw (Fin.cons b x) 1) = _
      rw [hp0, hp1]
    rw [h1, h2]
  have h1_sw : suffixInitVal H sw 1 = yieldROSE₁ G := by
    have hp := suffixInitVal_pareto H sw (by omega)
    rw [Fin.sum_univ_two, h0_sw, hM] at hp
    unfold yieldROSE₁; linarith
  exact ⟨h0_id, h1_id, h0_sw, h1_sw⟩

/-- **Exact `n = 2` Coincidence**: `suffixRoseVal G.toNPlayer` equals `(rose2₁ G, rose2₂ G)`. -/
theorem suffixRoseVal_two_eq_rose2 {A B : Type u} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (G : TwoPlayerGame A B R) :
    suffixRoseVal G.toNPlayer 0 = rose2₁ G ∧ suffixRoseVal G.toNPlayer 1 = rose2₂ G := by
  let sw : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, sw} := by decide
  have hne : (1 : Equiv.Perm (Fin 2)) ≠ sw := by decide
  have ⟨h10, h11, hsw0, hsw1⟩ := suffixInitVal_two_eq G
  have hfact : ((Nat.factorial 2 : ℕ) : R) = 2 := by norm_num [Nat.factorial]
  constructor
  · unfold suffixRoseVal rose2₁
    rw [huniv, Finset.sum_pair hne, hfact]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 0 = 0 := by decide
    have h2 : sw.symm 0 = 1 := by decide
    rw [h1, h2, h10, hsw1]
  · unfold suffixRoseVal rose2₂
    rw [huniv, Finset.sum_pair hne, hfact]
    have h1 : (1 : Equiv.Perm (Fin 2)).symm 1 = 1 := by decide
    have h2 : sw.symm 1 = 0 := by decide
    rw [h1, h2, h11, hsw0, add_comm]

/-! #### Proposition 3: Linearity (Positive Scaling & Parallel Additivity) & Shift-Invariance -/

theorem suffixPrefixId_scale :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) {d : R} (hd : 0 ≤ d) (k : ℕ),
      suffixPrefixId (G.scale d) k = d * suffixPrefixId G k
  | 0, _, _, _, _ => by simp [suffixPrefixId]
  | _ + 1, _, _, _, 0 => by simp [suffixPrefixId]
  | m + 1, G, d, hd, k + 1 => by
    simp only [suffixPrefixId]
    have hfn : (fun v : G.A 0 =>
        headMaxSurplus (G.scale d) v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.scale d).subgameHead v) j) =
      fun v : G.A 0 =>
        d * (headMaxSurplus G v -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j) := by
      funext v
      have hM : headMaxSurplus (G.scale d) v = d * headMaxSurplus G v := by
        unfold headMaxSurplus
        change finMax (fun x : ∀ j : Fin m, G.A j.succ =>
            ∑ i : Fin (m + 1), d * G.U (Fin.cons v x) i) = _
        simp_rw [← Finset.mul_sum]
        exact finMax_mul_nonneg hd (fun x : ∀ j : Fin m, G.A j.succ =>
          ∑ i : Fin (m + 1), G.U (Fin.cons v x) i)
      have hsub : (G.scale d).subgameHead v = (G.subgameHead v).scale d := rfl
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId ((G.scale d).subgameHead v) j =
          d * ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j := by
        rw [hsub, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases m with
        | zero => exact j.elim0
        | succ m' =>
          simp only [suffixInitId]
          rw [suffixPrefixId_scale (G.subgameHead v) hd (j.val + 1),
            suffixPrefixId_scale (G.subgameHead v) hd j.val]
          ring
      rw [hM, hsum]; ring
    change finMax (fun v : G.A 0 =>
        headMaxSurplus (G.scale d) v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.scale d).subgameHead v) j) = _
    rw [hfn]
    exact finMax_mul_nonneg hd _

theorem suffixInitId_scale {n : ℕ} (G : NPlayerGame.{uR, uA} n R) {d : R} (hd : 0 ≤ d) (b : Fin n) :
    suffixInitId (G.scale d) b = d * suffixInitId G b := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    rw [suffixPrefixId_scale G hd (b.val + 1), suffixPrefixId_scale G hd b.val]
    ring

theorem suffixPrefixId_shift :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (c : Fin n → R) (k : ℕ) (hk : k ≤ n),
      suffixPrefixId (G.shift c) k =
        suffixPrefixId G k + ∑ b ∈ Finset.univ.filter (fun b : Fin n => b.val < k), c b
  | 0, _, _, _, _ => by simp [suffixPrefixId]
  | m + 1, _, _, 0, _ => by
    have hemp : Finset.univ.filter (fun b : Fin (m + 1) => b.val < 0) = ∅ := by ext b; simp
    simp [suffixPrefixId, hemp]
  | m + 1, G, c, k + 1, hk => by
    simp only [suffixPrefixId]
    have hfn : (fun v : G.A 0 =>
        headMaxSurplus (G.shift c) v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.shift c).subgameHead v) j) =
      fun v : G.A 0 =>
        (headMaxSurplus G v -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), c b := by
      funext v
      have hM : headMaxSurplus (G.shift c) v = headMaxSurplus G v + ∑ i : Fin (m + 1), c i := by
        unfold headMaxSurplus
        change finMax (fun x : ∀ j : Fin m, G.A j.succ =>
            ∑ i : Fin (m + 1), (G.U (Fin.cons v x) i + c i)) = _
        simp_rw [Finset.sum_add_distrib]
        exact finMax_add_const (fun x : ∀ j : Fin m, G.A j.succ =>
          ∑ i : Fin (m + 1), G.U (Fin.cons v x) i) (∑ i : Fin (m + 1), c i)
      have hsub : (G.shift c).subgameHead v = (G.subgameHead v).shift (fun j => c j.succ) := rfl
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId ((G.shift c).subgameHead v) j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), c j.succ := by
        rw [hsub, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases m with
        | zero => exact j.elim0
        | succ m' =>
          simp only [suffixInitId]
          rw [suffixPrefixId_shift (G.subgameHead v) (fun j => c j.succ) (j.val + 1) (by omega),
            suffixPrefixId_shift (G.subgameHead v) (fun j => c j.succ) j.val (by omega)]
          have hmem : j ∈ Finset.univ.filter (fun b : Fin (m' + 1) => b.val < j.val + 1) := by
            simp
          rw [← Finset.add_sum_erase _ _ hmem]
          have herase : (Finset.univ.filter (fun b : Fin (m' + 1) => b.val < j.val + 1)).erase j =
              Finset.univ.filter (fun b : Fin (m' + 1) => b.val < j.val) := by
            ext b; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              ne_eq, Fin.ext_iff]; omega
          rw [herase]; ring
      have hc_split :
          (∑ i : Fin (m + 1), c i) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), c j.succ) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), c b := by
        rw [Fin.sum_univ_succ]
        have h1 :
            ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), c b =
            c 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), c j.succ := by
          have h0 : (0 : Fin (m + 1)) ∈
              Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1) := by simp
          rw [← Finset.add_sum_erase _ _ h0]
          congr 1
          refine Finset.sum_bij (fun (b : Fin (m + 1)) hb =>
            ⟨b.val - 1, by
              have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
              have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
              have hlt := b.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro b hb
            have hne : b ≠ 0 := (Finset.mem_erase.mp hb).1
            have hpos : 0 < b.val := Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))
            have hlt := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro b₁ hb₁ b₂ hb₂ heq
            have hpos₁ : 0 < b₁.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb₁).1 (Fin.ext h))
            have hpos₂ : 0 < b₂.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb₂).1 (Fin.ext h))
            have hval := congrArg Fin.val heq
            dsimp at hval
            exact Fin.ext (by omega)
          · intro j hj
            refine ⟨j.succ, ?_, by ext; simp⟩
            have hjlt := (Finset.mem_filter.mp hj).2
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.val_succ]
            exact ⟨Fin.succ_ne_zero j, by omega⟩
          · intro b hb
            have hpos : 0 < b.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h))
            have hlt := b.isLt
            refine congrArg c (Fin.ext ?_)
            change b.val = b.val - 1 + 1
            omega
        have h2 :
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), c j.succ) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), c j.succ) =
            ∑ j : Fin m, c j.succ := by
          rw [← Finset.sum_union]
          · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; omega
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
        linarith
      rw [hM, hsum]; linarith
    change finMax (fun v : G.A 0 =>
        headMaxSurplus (G.shift c) v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.shift c).subgameHead v) j) = _
    rw [hfn]
    exact finMax_add_const _ _

theorem suffixInitId_shift {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (c : Fin n → R) (b : Fin n) :
    suffixInitId (G.shift c) b = suffixInitId G b + c b := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    rw [suffixPrefixId_shift G c (b.val + 1) (by omega),
      suffixPrefixId_shift G c b.val (by omega)]
    have hmem : b ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.val < b.val + 1) := by simp
    rw [← Finset.add_sum_erase _ _ hmem]
    have herase : (Finset.univ.filter (fun j : Fin (m + 1) => j.val < b.val + 1)).erase b =
        Finset.univ.filter (fun j : Fin (m + 1) => j.val < b.val) := by
      ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
        ne_eq, Fin.ext_iff]; omega
    rw [herase]; ring

theorem suffixPrefixId_parallelAdd :
    ∀ {n : ℕ} (G H : NPlayerGame.{uR, uA} n R) (k : ℕ),
      suffixPrefixId (G.parallelAdd H) k = suffixPrefixId G k + suffixPrefixId H k
  | 0, _, _, _ => by simp [suffixPrefixId]
  | _ + 1, _, _, 0 => by simp [suffixPrefixId]
  | m + 1, G, H, k + 1 => by
    simp only [suffixPrefixId]
    have hfn : (fun p : G.A 0 × H.A 0 =>
        headMaxSurplus (G.parallelAdd H) p -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.parallelAdd H).subgameHead p) j) =
      fun p : G.A 0 × H.A 0 =>
        (headMaxSurplus G p.1 -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead p.1) j) +
        (headMaxSurplus H p.2 -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (H.subgameHead p.2) j) := by
      funext ⟨vG, vH⟩
      have hM : headMaxSurplus (G.parallelAdd H) (vG, vH) =
          headMaxSurplus G vG + headMaxSurplus H vH := by
        unfold headMaxSurplus
        let split : (∀ j : Fin m, G.A j.succ × H.A j.succ) →
            (∀ j : Fin m, G.A j.succ) × (∀ j : Fin m, H.A j.succ) :=
          fun x => (fun j => (x j).1, fun j => (x j).2)
        have hsurj : Function.Surjective split :=
          fun p => ⟨fun j => (p.1 j, p.2 j), rfl⟩
        have heq : (fun x : ∀ j : Fin m, G.A j.succ × H.A j.succ =>
            ∑ i : Fin (m + 1), (G.parallelAdd H).U (Fin.cons (vG, vH) x) i) =
            fun x : ∀ j : Fin m, G.A j.succ × H.A j.succ =>
              (∑ i : Fin (m + 1), G.U (Fin.cons vG (split x).1) i) +
              (∑ i : Fin (m + 1), H.U (Fin.cons vH (split x).2) i) := by
          funext x
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          let p : ∀ j : Fin (m + 1), G.A j × H.A j := Fin.cons (vG, vH) x
          change G.U (fun j => (p j).1) i + H.U (fun j => (p j).2) i = _
          have h1 : (fun j : Fin (m + 1) => (p j).1) = Fin.cons vG (split x).1 := by
            funext j; refine Fin.cases ?_ ?_ j
            · rfl
            · intro r; rfl
          have h2 : (fun j : Fin (m + 1) => (p j).2) = Fin.cons vH (split x).2 := by
            funext j; refine Fin.cases ?_ ?_ j
            · rfl
            · intro r; rfl
          rw [h1, h2]
        change finMax (fun x : ∀ j : Fin m, G.A j.succ × H.A j.succ =>
            ∑ i : Fin (m + 1), (G.parallelAdd H).U (Fin.cons (vG, vH) x) i) = _
        rw [heq]
        rw [finMax_comp_surj (fun p : (∀ j : Fin m, G.A j.succ) × (∀ j : Fin m, H.A j.succ) =>
            (∑ i : Fin (m + 1), G.U (Fin.cons vG p.1) i) +
            (∑ i : Fin (m + 1), H.U (Fin.cons vH p.2) i)) hsurj]
        exact finMax_prod_add
          (fun p₁ : ∀ j : Fin m, G.A j.succ => ∑ i : Fin (m + 1), G.U (Fin.cons vG p₁) i)
          (fun p₂ : ∀ j : Fin m, H.A j.succ => ∑ i : Fin (m + 1), H.U (Fin.cons vH p₂) i)
      have hsub : (G.parallelAdd H).subgameHead (vG, vH) =
          (G.subgameHead vG).parallelAdd (H.subgameHead vH) := by
        rcases G with ⟨GA, GU⟩; rcases H with ⟨HA, HU⟩
        dsimp [NPlayerGame.parallelAdd, NPlayerGame.subgameHead]
        congr 1; funext x j
        have h1 : (fun i : Fin (m + 1) => (Fin.cons (α := fun i => GA i × HA i) (vG, vH) x i).1) =
            Fin.cons vG (fun k => (x k).1) := by
          funext i; refine Fin.cases ?_ ?_ i
          · rfl
          · intro r; rfl
        have h2 : (fun i : Fin (m + 1) => (Fin.cons (α := fun i => GA i × HA i) (vG, vH) x i).2) =
            Fin.cons vH (fun k => (x k).2) := by
          funext i; refine Fin.cases ?_ ?_ i
          · rfl
          · intro r; rfl
        rw [h1, h2]
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId ((G.parallelAdd H).subgameHead (vG, vH)) j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead vG) j) +
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (H.subgameHead vH) j) := by
        rw [hsub, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases m with
        | zero => exact j.elim0
        | succ m' =>
          simp only [suffixInitId]
          rw [suffixPrefixId_parallelAdd (G.subgameHead vG) (H.subgameHead vH) (j.val + 1),
            suffixPrefixId_parallelAdd (G.subgameHead vG) (H.subgameHead vH) j.val]
          ring
      rw [hM, hsum]; ring
    change finMax (fun p : G.A 0 × H.A 0 =>
        headMaxSurplus (G.parallelAdd H) p -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.parallelAdd H).subgameHead p) j) = _
    rw [hfn]
    exact finMax_prod_add
      (fun v : G.A 0 => headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G.subgameHead v) j)
      (fun v : H.A 0 => headMaxSurplus H v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (H.subgameHead v) j)

theorem suffixInitId_parallelAdd {n : ℕ} (G H : NPlayerGame.{uR, uA} n R) (b : Fin n) :
    suffixInitId (G.parallelAdd H) b = suffixInitId G b + suffixInitId H b := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    rw [suffixPrefixId_parallelAdd G H (b.val + 1), suffixPrefixId_parallelAdd G H b.val]
    ring

theorem suffixRoseVal_linear {n : ℕ} (G H : NPlayerGame.{uR, uA} n R)
    {d₁ d₂ : R} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) (i : Fin n) :
    suffixRoseVal ((G.scale d₁).parallelAdd (H.scale d₂)) i =
      d₁ * suffixRoseVal G i + d₂ * suffixRoseVal H i := by
  unfold suffixRoseVal suffixInitVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      suffixInitId (((G.scale d₁).parallelAdd (H.scale d₂)).permute σ) (σ.symm i) =
      d₁ * suffixInitId (G.permute σ) (σ.symm i) + d₂ * suffixInitId (H.permute σ) (σ.symm i) := by
    intro σ
    have hperm : ((G.scale d₁).parallelAdd (H.scale d₂)).permute σ =
        ((G.permute σ).scale d₁).parallelAdd ((H.permute σ).scale d₂) := by
      rcases G with ⟨GA, GU⟩; rcases H with ⟨HA, HU⟩
      dsimp [NPlayerGame.permute, NPlayerGame.parallelAdd, NPlayerGame.scale]
      congr 1; funext x k
      have h1 : (fun j => (cast (congrArg (fun a => GA a × HA a) (σ.apply_symm_apply j)) (x (σ.symm j))).1) =
          fun j => cast (congrArg GA (σ.apply_symm_apply j)) (x (σ.symm j)).1 := by
        funext j
        have hc : ∀ (m : Fin n) (hm : σ m = j) (p : GA (σ m) × HA (σ m)),
            (cast (congrArg (fun a => GA a × HA a) hm) p).1 = cast (congrArg GA hm) p.1 := by
          rintro m rfl p; rfl
        exact hc (σ.symm j) (σ.apply_symm_apply j) (x (σ.symm j))
      have h2 : (fun j => (cast (congrArg (fun a => GA a × HA a) (σ.apply_symm_apply j)) (x (σ.symm j))).2) =
          fun j => cast (congrArg HA (σ.apply_symm_apply j)) (x (σ.symm j)).2 := by
        funext j
        have hc : ∀ (m : Fin n) (hm : σ m = j) (p : GA (σ m) × HA (σ m)),
            (cast (congrArg (fun a => GA a × HA a) hm) p).2 = cast (congrArg HA hm) p.2 := by
          rintro m rfl p; rfl
        exact hc (σ.symm j) (σ.apply_symm_apply j) (x (σ.symm j))
      rw [h1, h2]
    rw [hperm, suffixInitId_parallelAdd, suffixInitId_scale _ hd₁, suffixInitId_scale _ hd₂]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

theorem suffixRoseVal_shift {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (c : Fin n → R) (i : Fin n) :
    suffixRoseVal (G.shift c) i = suffixRoseVal G i + c i := by
  unfold suffixRoseVal suffixInitVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      suffixInitId ((G.shift c).permute σ) (σ.symm i) =
      suffixInitId (G.permute σ) (σ.symm i) + c i := by
    intro σ
    have hperm : (G.shift c).permute σ = (G.permute σ).shift (fun k => c (σ k)) := rfl
    rw [hperm, suffixInitId_shift, Equiv.apply_symm_apply]
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  have hne : ((n.factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [add_div, mul_div_cancel_left₀ _ hne]

/-! #### Proposition 5: Polynomial `2 n²` `ℝ`-Free Lipschitz Continuity -/

/-- Exact quadratic Lipschitz bound on `suffixPrefixId`: `≤ n² * ε`! -/
theorem suffixPrefixId_lipschitz :
    ∀ {n : ℕ} (A : Fin n → Type uA) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
      (U₁ U₂ : (∀ i, A i) → Fin n → R) {ε : R} (hε : 0 ≤ ε)
      (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (k : ℕ) (hk : k ≤ n),
      |suffixPrefixId ⟨A, U₁⟩ k - suffixPrefixId ⟨A, U₂⟩ k| ≤ ((n : R) ^ 2) * ε
  | 0, _, _, _, _, _, _, _, _, _, _ => by simp [suffixPrefixId]
  | m + 1, _, _, _, _, _, _, hε, _, 0, _ => by
    simp only [suffixPrefixId, sub_self, abs_zero]
    positivity
  | m + 1, A, _, _, U₁, U₂, ε, hε, hclose, k + 1, hk => by
    simp only [suffixPrefixId]
    refine abs_finMax_sub_le fun v => ?_
    -- Rewrite the tail sum as `M_S(v) - suffixPrefixId (subgameHead v) k`!
    have hM_diff :
        |headMaxSurplus ⟨A, U₁⟩ v - headMaxSurplus ⟨A, U₂⟩ v| ≤ ((m + 1 : ℕ) : R) * ε := by
      unfold headMaxSurplus
      refine abs_finMax_sub_le fun x => ?_
      rw [← Finset.sum_sub_distrib]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine le_trans (Finset.sum_le_sum fun i _ => hclose (Fin.cons v x) i) ?_
      simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    cases m with
    | zero =>
      have hemp : Finset.univ.filter (fun j : Fin 0 => k ≤ j.val) = ∅ := by ext j; exact j.elim0
      simp only [hemp, Finset.sum_empty, sub_zero]
      simpa using hM_diff
    | succ m' =>
      let G₁ : NPlayerGame.{uR, uA} (m' + 2) R := ⟨A, U₁⟩
      let G₂ : NPlayerGame.{uR, uA} (m' + 2) R := ⟨A, U₂⟩
      rw [sum_suffixInitId_ge (G₁.subgameHead v) k (by omega),
        sum_suffixInitId_ge (G₂.subgameHead v) k (by omega)]
      have hMS_diff :
          |finMax (fun y : ∀ j : Fin (m' + 1), A j.succ =>
              ∑ j : Fin (m' + 1), U₁ (Fin.cons v y) j.succ) -
           finMax (fun y : ∀ j : Fin (m' + 1), A j.succ =>
              ∑ j : Fin (m' + 1), U₂ (Fin.cons v y) j.succ)| ≤ ((m' + 1 : ℕ) : R) * ε := by
        refine abs_finMax_sub_le fun y => ?_
        rw [← Finset.sum_sub_distrib]
        refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
        refine le_trans (Finset.sum_le_sum fun j _ => hclose (Fin.cons v y) j.succ) ?_
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hih := suffixPrefixId_lipschitz (fun j : Fin (m' + 1) => A j.succ)
        (fun y j => U₁ (Fin.cons v y) j.succ) (fun y j => U₂ (Fin.cons v y) j.succ)
        hε (fun y j => hclose (Fin.cons v y) j.succ) k (by omega)
      have htri :
          |(headMaxSurplus G₁ v -
              (finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
                suffixPrefixId (G₁.subgameHead v) k)) -
           (headMaxSurplus G₂ v -
              (finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j) -
                suffixPrefixId (G₂.subgameHead v) k))| ≤
          |headMaxSurplus G₁ v - headMaxSurplus G₂ v| +
          |finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
            finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j)| +
          |suffixPrefixId (G₁.subgameHead v) k - suffixPrefixId (G₂.subgameHead v) k| := by
        have hrew :
            (headMaxSurplus G₁ v -
              (finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
                suffixPrefixId (G₁.subgameHead v) k)) -
            (headMaxSurplus G₂ v -
              (finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j) -
                suffixPrefixId (G₂.subgameHead v) k)) =
            ((headMaxSurplus G₁ v - headMaxSurplus G₂ v) +
              (-(finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
                 finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j)))) +
              (suffixPrefixId (G₁.subgameHead v) k - suffixPrefixId (G₂.subgameHead v) k) := by ring
        rw [hrew]
        refine le_trans (abs_add_le _ _) ?_
        have h1 := abs_add_le (headMaxSurplus G₁ v - headMaxSurplus G₂ v)
          (-(finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
             finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j)))
        rw [abs_neg] at h1
        linarith
      refine le_trans htri ?_
      have hcast : (((m' + 1 + 1 : ℕ) : R) + ((m' + 1 : ℕ) : R) + ((m' + 1 : ℕ) : R) ^ 2) * ε =
          (((m' + 1 + 1 : ℕ) : R) ^ 2) * ε := by
        push_cast; ring
      have h1 : |headMaxSurplus G₁ v - headMaxSurplus G₂ v| ≤ ((m' + 1 + 1 : ℕ) : R) * ε := hM_diff
      have h2 : |finMax (fun y => ∑ j : Fin (m' + 1), (G₁.subgameHead v).U y j) -
          finMax (fun y => ∑ j : Fin (m' + 1), (G₂.subgameHead v).U y j)| ≤
          ((m' + 1 : ℕ) : R) * ε := hMS_diff
      have h3 : |suffixPrefixId (G₁.subgameHead v) k - suffixPrefixId (G₂.subgameHead v) k| ≤
          ((m' + 1 : ℕ) : R) ^ 2 * ε := hih
      linarith

/-- **Proposition 5 — Polynomial `2 n²` `ℝ`-Free Lipschitz Continuity of `suffixInitId`,
`suffixInitVal`, and `suffixRoseVal`** (strictly tighter than Chain-ROSE's `2^n * n`)! -/
theorem suffixInitId_lipschitz {n : ℕ}
    (A : Fin n → Type uA) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R) {ε : R} (hε : 0 ≤ ε)
    (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (b : Fin n) :
    |suffixInitId ⟨A, U₁⟩ b - suffixInitId ⟨A, U₂⟩ b| ≤ (2 * (n : R) ^ 2) * ε := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    have hrew : (suffixPrefixId ⟨A, U₁⟩ (b.val + 1) - suffixPrefixId ⟨A, U₁⟩ b.val) -
        (suffixPrefixId ⟨A, U₂⟩ (b.val + 1) - suffixPrefixId ⟨A, U₂⟩ b.val) =
        (suffixPrefixId ⟨A, U₁⟩ (b.val + 1) - suffixPrefixId ⟨A, U₂⟩ (b.val + 1)) +
        (-(suffixPrefixId ⟨A, U₁⟩ b.val - suffixPrefixId ⟨A, U₂⟩ b.val)) := by ring
    rw [hrew]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
    have h1 := suffixPrefixId_lipschitz A U₁ U₂ hε hclose (b.val + 1) (by omega)
    have h2 := suffixPrefixId_lipschitz A U₁ U₂ hε hclose b.val (by omega)
    linarith

theorem suffixRoseVal_lipschitz {n : ℕ}
    (A : Fin n → Type uA) [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (U₁ U₂ : (∀ i, A i) → Fin n → R) {ε : R} (hε : 0 ≤ ε)
    (hclose : ∀ x j, |U₁ x j - U₂ x j| ≤ ε) (i : Fin n) :
    |suffixRoseVal ⟨A, U₁⟩ i - suffixRoseVal ⟨A, U₂⟩ i| ≤ (2 * (n : R) ^ 2) * ε := by
  unfold suffixRoseVal suffixInitVal
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div]
  have hfact_pos : (0 : R) < ((n.factorial : ℕ) : R) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [abs_of_pos hfact_pos, div_le_iff₀ hfact_pos]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      |suffixInitId (NPlayerGame.permute ⟨A, U₁⟩ σ) (σ.symm i) -
       suffixInitId (NPlayerGame.permute ⟨A, U₂⟩ σ) (σ.symm i)| ≤ (2 * (n : R) ^ 2) * ε := fun σ =>
    suffixInitId_lipschitz (fun k => A (σ k))
      (fun x k => U₁ (pushProfile ⟨A, U₁⟩ σ x) (σ k))
      (fun x k => U₂ (pushProfile ⟨A, U₂⟩ σ x) (σ k))
      hε (fun x k => hclose (pushProfile ⟨A, U₁⟩ σ x) (σ k)) (σ.symm i)
  refine le_trans (Finset.sum_le_sum fun σ _ => hterm σ) ?_
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_comm]

/-! #### Proposition 6: Surjective / Redundancy Invariance -/

theorem suffixPrefixId_surjective_invariance :
    ∀ {n : ℕ} (G G' : NPlayerGame.{uR, uA} n R)
      (f : ∀ i, G'.A i → G.A i) (hsurj : ∀ i, Function.Surjective (f i))
      (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i) (k : ℕ),
      suffixPrefixId G' k = suffixPrefixId G k
  | 0, _, _, _, _, _, _ => by simp [suffixPrefixId]
  | _ + 1, _, _, _, _, _, 0 => by simp [suffixPrefixId]
  | m + 1, G, G', f, hsurj, hU, k + 1 => by
    simp only [suffixPrefixId]
    have hpt : ∀ v' : G'.A 0,
        headMaxSurplus G' v' -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G'.subgameHead v') j =
        headMaxSurplus G (f 0 v') -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G.subgameHead (f 0 v')) j := by
      intro v'
      have hM : headMaxSurplus G' v' = headMaxSurplus G (f 0 v') := by
        unfold headMaxSurplus
        let mapTail : (∀ j : Fin m, G'.A j.succ) → (∀ j : Fin m, G.A j.succ) :=
          fun x j => f j.succ (x j)
        have hsurjT : Function.Surjective mapTail := fun y =>
          ⟨fun j => Classical.choose (hsurj j.succ (y j)),
           funext fun j => Classical.choose_spec (hsurj j.succ (y j))⟩
        have heq : (fun x : ∀ j : Fin m, G'.A j.succ =>
            ∑ i : Fin (m + 1), G'.U (Fin.cons v' x) i) =
            fun x => ∑ i : Fin (m + 1), G.U (Fin.cons (f 0 v') (mapTail x)) i := by
          funext x
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hU]
          congr 1; funext j; refine Fin.cases ?_ ?_ j <;> simp [mapTail]
        rw [heq]
        exact finMax_comp_surj
          (fun y : ∀ j : Fin m, G.A j.succ => ∑ i : Fin (m + 1), G.U (Fin.cons (f 0 v') y) i)
          hsurjT
      have hsum :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G'.subgameHead v') j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead (f 0 v')) j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        cases m with
        | zero => exact j.elim0
        | succ m' =>
          simp only [suffixInitId]
          have hUsub : ∀ (x : ∀ i : Fin (m' + 1), (G'.subgameHead v').A i) (i : Fin (m' + 1)),
              (G'.subgameHead v').U x i =
              (G.subgameHead (f 0 v')).U (fun r => f r.succ (x r)) i := by
            intro x i
            change G'.U (Fin.cons v' x) i.succ = _
            rw [hU]
            congr 1; funext r
            refine Fin.cases ?_ ?_ r
            · rfl
            · intro j; rfl
          rw [suffixPrefixId_surjective_invariance (G.subgameHead (f 0 v')) (G'.subgameHead v')
              (fun r => f r.succ) (fun r => hsurj r.succ) hUsub (j.val + 1),
            suffixPrefixId_surjective_invariance (G.subgameHead (f 0 v')) (G'.subgameHead v')
              (fun r => f r.succ) (fun r => hsurj r.succ) hUsub j.val]
      rw [hM, hsum]
    have hfun : (fun v' : G'.A 0 =>
        headMaxSurplus G' v' -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G'.subgameHead v') j) =
      fun v' =>
        (fun v : G.A 0 =>
          headMaxSurplus G v -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j) (f 0 v') := funext hpt
    rw [hfun]
    exact finMax_comp_surj
      (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G.subgameHead v) j)
      (hsurj 0)

theorem suffixInitId_surjective_invariance {n : ℕ} (G G' : NPlayerGame.{uR, uA} n R)
    (f : ∀ i, G'.A i → G.A i) (hsurj : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i) (b : Fin n) :
    suffixInitId G' b = suffixInitId G b := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    rw [suffixPrefixId_surjective_invariance G G' f hsurj hU (b.val + 1),
      suffixPrefixId_surjective_invariance G G' f hsurj hU b.val]

theorem suffixRoseVal_surjective_invariance {n : ℕ} (G G' : NPlayerGame.{uR, uA} n R)
    (f : ∀ i, G'.A i → G.A i) (hsurj : ∀ i, Function.Surjective (f i))
    (hU : ∀ x i, G'.U x i = G.U (fun j => f j (x j)) i) (i : Fin n) :
    suffixRoseVal G' i = suffixRoseVal G i := by
  unfold suffixRoseVal suffixInitVal
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      suffixInitId (G'.permute σ) (σ.symm i) = suffixInitId (G.permute σ) (σ.symm i) := by
    intro σ
    refine suffixInitId_surjective_invariance (G.permute σ) (G'.permute σ)
      (fun k => f (σ k)) (fun k => hsurj (σ k)) ?_ (σ.symm i)
    intro x k
    change G'.U (pushProfile G' σ x) (σ k) = G.U (pushProfile G σ (fun j => f (σ j) (x j))) (σ k)
    rw [hU]
    congr 1; funext j
    have hc : ∀ (m : Fin n) (hm : σ m = j) (a : G'.A (σ m)),
        f j (cast (congrArg G'.A hm) a) = cast (congrArg G.A hm) (f (σ m) a) := by
      rintro m rfl a; rfl
    exact hc (σ.symm j) (σ.apply_symm_apply j) (x (σ.symm j))
  simp_rw [hterm]

/-! #### Propositions 7 & 8: Unified `IsNonProductive` Perturbation Invariance -/

/-- Master perturbation invariance for `suffixPrefixId`:
Under the exact non-productive condition `∀ i d S, i ∈ S → ∑_{j ∈ S} δ i d j ≤ 0` (with zero
action available), `suffixPrefixId (G.addPerturb D δ) k = suffixPrefixId G k`! -/
theorem suffixPrefixId_perturb_invariance :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
      (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
      (δ : ∀ i, D i → Fin n → R)
      (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
      (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
      (k : ℕ) (hk : k ≤ n),
      suffixPrefixId (G.addPerturb D δ) k = suffixPrefixId G k
  | 0, _, _, _, _, _, _, _, _, _ => by simp [suffixPrefixId]
  | _ + 1, _, _, _, _, _, _, _, 0, _ => by simp [suffixPrefixId]
  | m + 1, G, D, _, _, δ, hzero, hnonpos, k + 1, hk => by
    simp only [suffixPrefixId]
    -- For each `(v, d₀) : G.A 0 × D 0`:
    -- `(G.addPerturb D δ).subgameHead (v, d₀)` is `((G.subgameHead v).shift (δ 0 d₀ ∘ succ)).addPerturb`!
    have hpt : ∀ p : G.A 0 × D 0,
        headMaxSurplus (G.addPerturb D δ) p -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.addPerturb D δ).subgameHead p) j =
        (headMaxSurplus G p.1 -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead p.1) j) +
        ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 p.2 b := by
      rintro ⟨v, d₀⟩
      -- 1) Evaluate `headMaxSurplus (G.addPerturb D δ) (v, d₀)`
      have hM : headMaxSurplus (G.addPerturb D δ) (v, d₀) =
          headMaxSurplus G v + ∑ i : Fin (m + 1), δ 0 d₀ i := by
        unfold headMaxSurplus
        apply le_antisymm
        · refine finMax_le_iff.mpr fun x => ?_
          have hsum_eq :
              ∑ i : Fin (m + 1), (G.addPerturb D δ).U (Fin.cons (v, d₀) x) i =
              (∑ i : Fin (m + 1), G.U (Fin.cons v (fun j => (x j).1)) i) +
              (∑ i : Fin (m + 1), δ 0 d₀ i) +
              ∑ j : Fin m, ∑ i : Fin (m + 1), δ j.succ (x j).2 i := by
            have h1 : ∀ i : Fin (m + 1),
                (G.addPerturb D δ).U (Fin.cons (v, d₀) x) i =
                G.U (Fin.cons v (fun j => (x j).1)) i + δ 0 d₀ i +
                ∑ j : Fin m, δ j.succ (x j).2 i := by
              intro i
              change G.U (fun r => (Fin.cons (v, d₀) x r).1) i +
                ∑ r : Fin (m + 1), δ r (Fin.cons (v, d₀) x r).2 i = _
              have hfst : (fun r : Fin (m + 1) =>
                  (Fin.cons (α := fun r => G.A r × D r) (v, d₀) x r).1) =
                  Fin.cons v (fun j => (x j).1) := by
                funext r; refine Fin.cases ?_ ?_ r
                · rfl
                · intro j; rfl
              change G.U (fun r => (Fin.cons (α := fun r => G.A r × D r) (v, d₀) x r).1) i +
                ∑ r : Fin (m + 1), δ r (Fin.cons (α := fun r => G.A r × D r) (v, d₀) x r).2 i = _
              rw [hfst, Fin.sum_univ_succ]
              exact (add_assoc _ _ _).symm
            simp_rw [h1, Finset.sum_add_distrib]
            congr 1; exact Finset.sum_comm
          rw [hsum_eq]
          have htail_le : ∑ j : Fin m, ∑ i : Fin (m + 1), δ j.succ (x j).2 i ≤ 0 :=
            Finset.sum_nonpos fun j _ => hnonpos j.succ (x j).2 Finset.univ (Finset.mem_univ _)
          have hleM := le_finMax (fun y : ∀ j : Fin m, G.A j.succ =>
            ∑ i : Fin (m + 1), G.U (Fin.cons v y) i) (fun j => (x j).1)
          linarith
        · have hzero_choice : ∃ dtail : ∀ j : Fin m, D j.succ, ∀ j i, δ j.succ (dtail j) i = 0 :=
            ⟨fun j => Classical.choose (hzero j.succ), fun j => Classical.choose_spec (hzero j.succ)⟩
          rcases hzero_choice with ⟨dtail, hdtail⟩
          rw [← finMax_add_const]
          refine finMax_le_iff.mpr fun y => ?_
          let xdt : ∀ j : Fin m, (G.addPerturb D δ).A j.succ := fun j => (y j, dtail j)
          have hle := le_finMax (fun x : ∀ j : Fin m, (G.addPerturb D δ).A j.succ =>
            ∑ i : Fin (m + 1), (G.addPerturb D δ).U (Fin.cons (v, d₀) x) i) xdt
          have hval :
              ∑ i : Fin (m + 1), (G.addPerturb D δ).U (Fin.cons (v, d₀) xdt) i =
              (∑ i : Fin (m + 1), G.U (Fin.cons v y) i) + ∑ i : Fin (m + 1), δ 0 d₀ i := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => ?_
            let q : ∀ r : Fin (m + 1), G.A r × D r := Fin.cons (v, d₀) xdt
            change G.U (fun r => (q r).1) i + ∑ r : Fin (m + 1), δ r (q r).2 i = _
            have hfst : (fun r : Fin (m + 1) => (q r).1) = Fin.cons v y := by
              funext r; refine Fin.cases ?_ ?_ r
              · rfl
              · intro j; rfl
            rw [hfst, Fin.sum_univ_succ]
            simp [q, xdt, hdtail]
          linarith
      -- 2) Evaluate the tail sum using IH on `subgameHead` (shifted by `δ 0 d₀ ∘ succ`)
      let Gsub : NPlayerGame.{uR, uA} m R := (G.subgameHead v).shift (fun j => δ 0 d₀ j.succ)
      let Dsub : Fin m → Type uA := fun j => D j.succ
      let δsub : ∀ j : Fin m, Dsub j → Fin m → R := fun j d r => δ j.succ d r.succ
      have hsub_eq : (G.addPerturb D δ).subgameHead (v, d₀) = Gsub.addPerturb Dsub δsub := by
        rcases G with ⟨GA, GU⟩
        dsimp [NPlayerGame.addPerturb, NPlayerGame.subgameHead, NPlayerGame.shift, Gsub, Dsub, δsub]
        congr 1; funext x j
        let q : ∀ r : Fin (m + 1), GA r × D r := Fin.cons (v, d₀) x
        have hfst : (fun r : Fin (m + 1) => (q r).1) = Fin.cons v (fun i => (x i).1) := by
          funext r; refine Fin.cases ?_ ?_ r
          · rfl
          · intro i; rfl
        change GU (fun r => (q r).1) j.succ + ∑ r : Fin (m + 1), δ r (q r).2 j.succ = _
        rw [hfst, Fin.sum_univ_succ]
        simp [q, add_assoc]
      have hzero_sub : ∀ r : Fin m, ∃ d : Dsub r, ∀ j : Fin m, δsub r d j = 0 := fun r =>
        (hzero r.succ).elim fun d hd => ⟨d, fun j => hd j.succ⟩
      have hnonpos_sub : ∀ (j : Fin m) (d : Dsub j) (S : Finset (Fin m)),
          j ∈ S → ∑ r ∈ S, δsub j d r ≤ 0 := by
        intro j d S hjS
        have hmap : ∑ r ∈ S, δsub j d r = ∑ i ∈ S.image Fin.succ, δ j.succ d i := by
          rw [Finset.sum_image (fun a _ b _ h => Fin.succ_injective _ h)]
        rw [hmap]
        exact hnonpos j.succ d (S.image Fin.succ) (Finset.mem_image.mpr ⟨j, hjS, rfl⟩)
      have hsum_tail :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId ((G.addPerturb D δ).subgameHead (v, d₀)) j =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            suffixInitId (G.subgameHead v) j) +
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), δ 0 d₀ j.succ := by
        rw [hsub_eq, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        cases m with
        | zero => exact j.elim0
        | succ m' =>
          have h1 : suffixInitId (Gsub.addPerturb Dsub δsub) j = suffixInitId Gsub j := by
            simp only [suffixInitId]
            rw [suffixPrefixId_perturb_invariance Gsub Dsub δsub hzero_sub
                hnonpos_sub (j.val + 1) (by omega),
              suffixPrefixId_perturb_invariance Gsub Dsub δsub hzero_sub
                hnonpos_sub j.val (by omega)]
          rw [h1]
          exact suffixInitId_shift (G.subgameHead v) (fun r => δ 0 d₀ r.succ) j
      -- 3) Combine `∑_{i} δ 0 d₀ i - ∑_{j ≥ k} δ 0 d₀ j.succ = ∑_{b < k + 1} δ 0 d₀ b`
      have hδ_split :
          (∑ i : Fin (m + 1), δ 0 d₀ i) -
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), δ 0 d₀ j.succ) =
          ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 d₀ b := by
        rw [Fin.sum_univ_succ]
        have h1 :
            ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 d₀ b =
            δ 0 d₀ 0 + ∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), δ 0 d₀ j.succ := by
          have h0 : (0 : Fin (m + 1)) ∈
              Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1) := by simp
          rw [← Finset.add_sum_erase _ _ h0]
          congr 1
          refine Finset.sum_bij (fun (b : Fin (m + 1)) hb =>
            ⟨b.val - 1, by
              have hpos : 0 < b.val :=
                Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h))
              have hlt := b.isLt; omega⟩) ?_ ?_ ?_ ?_
          · intro b hb
            have hpos : 0 < b.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h))
            have hlt := (Finset.mem_filter.mp (Finset.mem_erase.mp hb).2).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · intro b₁ hb₁ b₂ hb₂ heq
            have hpos₁ : 0 < b₁.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb₁).1 (Fin.ext h))
            have hpos₂ : 0 < b₂.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb₂).1 (Fin.ext h))
            have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
          · intro j hj
            refine ⟨j.succ, ?_, by ext; simp⟩
            have hjlt := (Finset.mem_filter.mp hj).2
            simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
              Fin.val_succ]
            exact ⟨Fin.succ_ne_zero j, by omega⟩
          · intro b hb
            have hpos : 0 < b.val :=
              Nat.pos_of_ne_zero (fun h => (Finset.mem_erase.mp hb).1 (Fin.ext h))
            have hlt := b.isLt
            refine congrArg (δ 0 d₀) (Fin.ext ?_)
            change b.val = b.val - 1 + 1
            omega
        have h2 :
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => j.val < k), δ 0 d₀ j.succ) +
            (∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val), δ 0 d₀ j.succ) =
            ∑ j : Fin m, δ 0 d₀ j.succ := by
          rw [← Finset.sum_union]
          · congr 1; ext j; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
              true_and, iff_true]; omega
          · rw [Finset.disjoint_left]; intro j hj1 hj2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj1 hj2; omega
        linarith
      rw [hM, hsum_tail]; linarith
    change finMax (fun p : G.A 0 × D 0 =>
        headMaxSurplus (G.addPerturb D δ) p -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId ((G.addPerturb D δ).subgameHead p) j) = _
    rw [funext hpt]
    rw [finMax_prod_add
      (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
          suffixInitId (G.subgameHead v) j)
      (fun d : D 0 =>
        ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 d b)]
    rcases hzero 0 with ⟨d₀, hd₀⟩
    have hmax_d : finMax (fun d : D 0 =>
        ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 d b) = 0 := by
      apply le_antisymm
      · refine finMax_le_iff.mpr fun d => hnonpos 0 d _ (by simp)
      · have h := le_finMax (fun d : D 0 =>
          ∑ b ∈ Finset.univ.filter (fun b : Fin (m + 1) => b.val < k + 1), δ 0 d b) d₀
        simpa [hd₀] using h
    rw [hmax_d, add_zero]

theorem suffixInitId_perturb_invariance {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (b : Fin n) :
    suffixInitId (G.addPerturb D δ) b = suffixInitId G b := by
  cases n with
  | zero => exact b.elim0
  | succ m =>
    simp only [suffixInitId]
    rw [suffixPrefixId_perturb_invariance G D δ hzero hnonpos (b.val + 1) (by omega),
      suffixPrefixId_perturb_invariance G D δ hzero hnonpos b.val (by omega)]

/-- **Propositions 7 & 8 — Unified Perturbation Invariance for `suffixInitVal` and
`suffixRoseVal`** (covering BOTH Destruction / Threat-Resistance and Money-Redundancy!). -/
theorem suffixInitVal_perturb_invariance {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (σ : Equiv.Perm (Fin n)) (b : Fin n) :
    suffixInitVal (G.addPerturb D δ) σ b = suffixInitVal G σ b := by
  unfold suffixInitVal
  let D' : Fin n → Type uA := fun k => D (σ k)
  let δ' : ∀ k : Fin n, D' k → Fin n → R := fun k d j => δ (σ k) d (σ j)
  have hperm : (G.addPerturb D δ).permute σ = (G.permute σ).addPerturb D' δ' := by
    rcases G with ⟨GA, GU⟩
    dsimp [NPlayerGame.permute, NPlayerGame.addPerturb, D', δ']
    congr 1; funext x k
    have h1 : (fun i => (cast (congrArg (fun a => GA a × D a) (σ.apply_symm_apply i)) (x (σ.symm i))).1) =
        fun i => cast (congrArg GA (σ.apply_symm_apply i)) (x (σ.symm i)).1 := by
      funext i
      have hc : ∀ (m : Fin n) (hm : σ m = i) (p : GA (σ m) × D (σ m)),
          (cast (congrArg (fun a => GA a × D a) hm) p).1 = cast (congrArg GA hm) p.1 := by
        rintro m rfl p; rfl
      exact hc (σ.symm i) (σ.apply_symm_apply i) (x (σ.symm i))
    have h2 : ∑ j : Fin n, δ j (cast (congrArg (fun a => GA a × D a) (σ.apply_symm_apply j)) (x (σ.symm j))).2 (σ k) =
        ∑ m : Fin n, δ (σ m) (x m).2 (σ k) := by
      rw [← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun m _ => ?_
      have harg : (cast (congrArg (fun a => GA a × D a) (σ.apply_symm_apply (σ m))) (x (σ.symm (σ m)))).2 =
          (x m).2 := by
        have hc : ∀ (r : Fin n) (hr : σ r = σ m),
            (cast (congrArg (fun a => GA a × D a) hr) (x r)).2 = (x m).2 := by
          intro r hr
          have heq : r = m := σ.injective hr
          subst heq; rfl
        exact hc (σ.symm (σ m)) (σ.apply_symm_apply (σ m))
      rw [harg]
    rw [h1, h2]
  rw [hperm]
  refine suffixInitId_perturb_invariance (G.permute σ) D' δ' (fun k => ?_) (fun k d S hkS => ?_) b
  · rcases hzero (σ k) with ⟨d₀, hd₀⟩
    exact ⟨d₀, fun j => hd₀ (σ j)⟩
  · have hmap : ∑ j ∈ S, δ' k d j = ∑ i ∈ S.image σ, δ (σ k) d i := by
      rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
    rw [hmap]
    exact hnonpos (σ k) d (S.image σ) (Finset.mem_image.mpr ⟨k, hkS, rfl⟩)

theorem suffixRoseVal_perturb_invariance {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hnonpos : ∀ (i : Fin n) (d : D i) (S : Finset (Fin n)), i ∈ S → ∑ j ∈ S, δ i d j ≤ 0)
    (i : Fin n) :
    suffixRoseVal (G.addPerturb D δ) i = suffixRoseVal G i := by
  unfold suffixRoseVal
  simp_rw [suffixInitVal_perturb_invariance G D δ hzero hnonpos]

theorem suffixRoseVal_threat_resistant {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hburn : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    suffixRoseVal (G.addPerturb D δ) i = suffixRoseVal G i :=
  suffixRoseVal_perturb_invariance G D δ hzero
    (fun k d _ _ => Finset.sum_nonpos fun j _ => hburn k d j) i

theorem suffixRoseVal_money_redundant {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (D : Fin n → Type uA) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hbal : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hpay : ∀ i d j, j ≠ i → 0 ≤ δ i d j) (i : Fin n) :
    suffixRoseVal (G.addPerturb D δ) i = suffixRoseVal G i := by
  refine suffixRoseVal_perturb_invariance G D δ hzero (fun k d S hkS => ?_) i
  have hsplit : (∑ j ∈ S, δ k d j) + (∑ j ∈ Finset.univ \ S, δ k d j) = 0 := by
    rw [← Finset.sum_union Finset.disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
    exact hbal k d
  have hcompl : 0 ≤ ∑ j ∈ Finset.univ \ S, δ k d j :=
    Finset.sum_nonneg fun j hj => hpay k d j fun heq => (Finset.mem_sdiff.mp hj).2 (heq ▸ hkS)
  linarith

/-! #### Proposition 9: Symmetry -/

theorem suffixRoseVal_symmetric {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (τ : Equiv.Perm (Fin n))
    (e : ∀ j, G.A (τ.symm j) ≃ G.A j)
    (hU : ∀ (x : ∀ j, G.A j) (i : Fin n),
      G.U (fun j => e j (x (τ.symm j))) (τ i) = G.U x i) (i : Fin n) :
    suffixRoseVal G (τ i) = suffixRoseVal G i := by
  unfold suffixRoseVal suffixInitVal
  congr 1
  -- Reindex `σ ↦ τ * σ`!
  rw [← Equiv.sum_comp (Equiv.mulLeft τ)]
  refine Finset.sum_congr rfl fun σ _ => ?_
  change suffixInitId (G.permute (τ * σ)) ((τ * σ).symm (τ i)) =
    suffixInitId (G.permute σ) (σ.symm i)
  have hsym : (τ * σ).symm (τ i) = σ.symm i := by
    simp [Equiv.Perm.mul_def]
  rw [hsym]
  -- Show `G.permute (τ * σ)` and `G.permute σ` are related by the surjective action map `e (τ (σ k))`!
  let actMap : ∀ k : Fin n, (G.permute (τ * σ)).A k → (G.permute σ).A k :=
    fun k a => cast (congrArg G.A (τ.symm_apply_apply (σ k))) ((e (τ (σ k))).symm a)
  have hact_surj : ∀ k : Fin n, Function.Surjective (actMap k) := by
    intro k y
    refine ⟨e (τ (σ k)) (cast (congrArg G.A (τ.symm_apply_apply (σ k)).symm) y), ?_⟩
    dsimp [actMap]
    have h := Equiv.symm_apply_apply (e (τ (σ k)))
      (cast (congrArg G.A (τ.symm_apply_apply (σ k)).symm) y)
    rw [h]
    exact (cast_cast _ _ _).trans (cast_eq _ _)
  refine suffixInitId_surjective_invariance (G.permute σ) (G.permute (τ * σ))
    actMap hact_surj ?_ (σ.symm i)
  intro x k
  change G.U (pushProfile G (τ * σ) x) (τ (σ k)) =
    G.U (pushProfile G σ (fun j => actMap j (x j))) (σ k)
  rw [← hU (pushProfile G σ (fun j => actMap j (x j))) (σ k)]
  congr 1; funext j
  -- Evaluate both sides at `j = τ (σ m)` with `m = (τ * σ).symm j`.
  let m : Fin n := (τ * σ).symm j
  have hjm : τ (σ m) = j := (τ * σ).apply_symm_apply j
  have hts : τ.symm j = σ m := by rw [← hjm, Equiv.symm_apply_apply]
  have h1 : pushProfile G (τ * σ) x j = cast (congrArg G.A hjm) (x m) := rfl
  have h2 : pushProfile G σ (fun r => actMap r (x r)) (τ.symm j) =
      cast (congrArg G.A hts.symm) (actMap m (x m)) := by
    dsimp [pushProfile]
    have hc : ∀ (r : Fin n) (hr : σ r = τ.symm j),
        cast (congrArg G.A hr) (actMap r (x r)) = cast (congrArg G.A hts.symm) (actMap m (x m)) := by
      intro r hr
      have hrm : r = m := σ.injective (hr.trans hts)
      subst hrm; rfl
    exact hc (σ.symm (τ.symm j)) (σ.apply_symm_apply (τ.symm j))
  rw [h1, h2]
  dsimp [actMap]
  let xm : G.A (τ (σ m)) := x m
  change cast (congrArg G.A hjm) xm =
    e j (cast (congrArg G.A hts.symm)
      (cast (congrArg G.A (τ.symm_apply_apply (σ m))) ((e (τ (σ m))).symm xm)))
  rw [cast_cast]
  have hc : ∀ (j' : Fin n) (h1' : τ (σ m) = j') (h2' : τ.symm (τ (σ m)) = τ.symm j'),
      cast (congrArg G.A h1') xm = e j' (cast (congrArg G.A h2') ((e (τ (σ m))).symm xm)) := by
    rintro j' rfl h2'
    simp
  exact hc j hjm (congrArg τ.symm hjm)

/-! #### Proposition 10: Null Player, Proposition 11: Maximin, Proposition 12: Sub-Max,
    Proposition 13: First-Mover Monotonicity, & All-Suffix Coalitional `α`-Maximin -/

/-- **Proposition 10 — Null Player** (`U_b ≡ 0 ⟹ suffixInitId G b = 0`). -/
theorem suffixInitId_nullPlayer :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (b : Fin n),
      (∀ x, G.U x b = 0) → suffixInitId G b = 0
  | 0, _, b, _ => b.elim0
  | m + 1, G, b, hnull => by
    revert hnull
    refine Fin.cases ?_ ?_ b
    · intro hnull
      simp only [suffixInitId, Fin.val_zero, Nat.zero_add, suffixPrefixId, sub_zero]
      have hpt : ∀ v : G.A 0,
          headMaxSurplus G v -
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => 0 ≤ j.val),
            suffixInitId (G.subgameHead v) j = 0 := by
        intro v
        cases m with
        | zero =>
          have hemp : Finset.univ.filter (fun j : Fin 0 => 0 ≤ j.val) = ∅ := by
            ext j; exact j.elim0
          rw [hemp, Finset.sum_empty, sub_zero]
          unfold headMaxSurplus
          have hfn : (fun x : ∀ j : Fin 0, G.A j.succ => ∑ i : Fin 1, G.U (Fin.cons v x) i) =
              fun _ => 0 := by
            funext x; rw [Fin.sum_univ_one]; exact hnull _
          rw [hfn, finMax_const]
        | succ m' =>
          have hM_eq : headMaxSurplus G v =
              finMax (fun x : ∀ j : Fin (m' + 1), (G.subgameHead v).A j =>
                ∑ j : Fin (m' + 1), (G.subgameHead v).U x j) := by
            unfold headMaxSurplus
            congr 1; funext x
            rw [Fin.sum_univ_succ, hnull, zero_add]; rfl
          have huniv : Finset.univ.filter (fun j : Fin (m' + 1) => 0 ≤ j.val) = Finset.univ := by
            ext j; simp
          rw [huniv, suffixInitId_pareto (G.subgameHead v) (by omega), hM_eq, sub_self]
      simp_rw [hpt, finMax_const]
    · intro j₀ hnull
      simp only [suffixInitId, Fin.val_succ, suffixPrefixId]
      have hsum_eq : ∀ v : G.A 0,
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val),
            suffixInitId (G.subgameHead v) j =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val),
            suffixInitId (G.subgameHead v) j := by
        intro v
        have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val) := by simp
        rw [← Finset.add_sum_erase _ _ hmem]
        have hnull_sub : suffixInitId (G.subgameHead v) j₀ = 0 :=
          suffixInitId_nullPlayer (G.subgameHead v) j₀ (fun x => hnull (Fin.cons v x))
        have herase : (Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val)).erase j₀ =
            Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]; omega
        rw [hnull_sub, zero_add, herase]
      simp_rw [hsum_eq, sub_self]

theorem suffixRoseVal_nullPlayer {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (i : Fin n)
    (hnull : ∀ x, G.U x i = 0) : suffixRoseVal G i = 0 := by
  unfold suffixRoseVal suffixInitVal
  have hzero : ∀ σ : Equiv.Perm (Fin n), suffixInitId (G.permute σ) (σ.symm i) = 0 := fun σ =>
    suffixInitId_nullPlayer (G.permute σ) (σ.symm i) (fun x => by
      change G.U (pushProfile G σ x) (σ (σ.symm i)) = 0
      rw [Equiv.apply_symm_apply]; exact hnull _)
  simp [hzero]

/-- **Proposition 11 — Individual Maximin Dominance (`suffixInitId_ge_maximin`)**. -/
theorem suffixInitId_ge_maximin :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (b : Fin n),
      maximinVal G b ≤ suffixInitId G b
  | 0, _, b => b.elim0
  | m + 1, G, b => by
    refine Fin.cases ?_ ?_ b
    · -- `b = 0`: pick maximin action `v₀` of player `0`!
      simp only [suffixInitId, Fin.val_zero, Nat.zero_add, suffixPrefixId, sub_zero]
      unfold maximinVal
      refine finMax_le_iff.mpr fun v => ?_
      refine le_trans ?_ (le_finMax _ v)
      cases m with
      | zero =>
        have hemp : Finset.univ.filter (fun j : Fin 0 => 0 ≤ j.val) = ∅ := by ext j; exact j.elim0
        rw [hemp, Finset.sum_empty, sub_zero]
        unfold headMaxSurplus
        let y₀ : ∀ j : Fin 0, G.A j.succ := fun j => j.elim0
        refine le_trans (finMin_le _ (Fin.cons v y₀)) ?_
        have hupd : Function.update (Fin.cons v y₀) (0 : Fin 1) v = Fin.cons v y₀ := by
          funext i; refine Fin.cases ?_ ?_ i; · simp
          · intro j; exact j.elim0
        rw [hupd]
        have hle := le_finMax (fun x : ∀ j : Fin 0, G.A j.succ =>
          ∑ i : Fin 1, G.U (Fin.cons v x) i) y₀
        simpa [Fin.sum_univ_one] using hle
      | succ m' =>
        have huniv : Finset.univ.filter (fun j : Fin (m' + 1) => 0 ≤ j.val) = Finset.univ := by
          ext j; simp
        rw [huniv, suffixInitId_pareto (G.subgameHead v) (by omega)]
        rcases finMax_exists (fun x : ∀ j : Fin (m' + 1), (G.subgameHead v).A j =>
          ∑ j : Fin (m' + 1), (G.subgameHead v).U x j) with ⟨x₀, hx₀⟩
        rw [hx₀]
        have hleM := le_finMax (fun x : ∀ j : Fin (m' + 1), G.A j.succ =>
          ∑ i : Fin (m' + 2), G.U (Fin.cons v x) i) x₀
        have hsum : ∑ i : Fin (m' + 2), G.U (Fin.cons v x₀) i =
            G.U (Fin.cons v x₀) 0 + ∑ j : Fin (m' + 1), (G.subgameHead v).U x₀ j := by
          rw [Fin.sum_univ_succ]; rfl
        have hmin := finMin_le (fun y : ∀ i, G.A i => G.U (Function.update y 0 v) 0)
          (Fin.cons v x₀)
        have hupd : Function.update (Fin.cons v x₀) 0 v = Fin.cons v x₀ := by
          funext i; refine Fin.cases ?_ ?_ i
          · exact Function.update_self 0 v (Fin.cons v x₀)
          · intro r; exact Function.update_of_ne (Fin.succ_ne_zero r) v (Fin.cons v x₀)
        rw [hupd] at hmin
        unfold headMaxSurplus; linarith
    · -- `b = j₀.succ`: pick `v₀` achieving `suffixPrefixId G (j₀.val + 1)`!
      intro j₀
      simp only [suffixInitId, Fin.val_succ, suffixPrefixId]
      rcases finMax_exists (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val),
          suffixInitId (G.subgameHead v) j) with ⟨v₀, hv₀⟩
      rw [hv₀]
      have hle := le_finMax (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val),
          suffixInitId (G.subgameHead v) j) v₀
      have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val) := by simp
      have hdiff :
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val),
            suffixInitId (G.subgameHead v₀) j) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val),
            suffixInitId (G.subgameHead v₀) j) =
          suffixInitId (G.subgameHead v₀) j₀ := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : (Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val)).erase j₀ =
            Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]; omega
        rw [herase]; ring
      have hih := suffixInitId_ge_maximin (G.subgameHead v₀) j₀
      have hmax_le : maximinVal G j₀.succ ≤ maximinVal (G.subgameHead v₀) j₀ := by
        unfold maximinVal
        refine finMax_le_iff.mpr fun a => le_trans ?_ (le_finMax _ a)
        refine le_finMin_iff.mpr fun x => ?_
        have hmin := finMin_le (fun y : ∀ i, G.A i => G.U (Function.update y j₀.succ a) j₀.succ)
          (Fin.cons v₀ x)
        have hupd : Function.update (Fin.cons v₀ x) j₀.succ a =
            Fin.cons v₀ (Function.update x j₀ a) := by
          funext i; refine Fin.cases ?_ ?_ i
          · exact Function.update_of_ne (Fin.succ_ne_zero j₀).symm a (Fin.cons v₀ x)
          · intro r
            change Function.update (Fin.cons v₀ x) j₀.succ a r.succ = Function.update x j₀ a r
            by_cases hr : r = j₀
            · subst hr
              exact (Function.update_self r.succ a (Fin.cons v₀ x)).trans
                (Function.update_self r a x).symm
            · have hne : r.succ ≠ j₀.succ := fun h => hr (Fin.succ_injective _ h)
              have h1 := Function.update_of_ne hne a (Fin.cons v₀ x)
              have h2 := Function.update_of_ne hr a x
              rw [h1, h2]; rfl
        rw [hupd] at hmin
        exact hmin
      linarith

theorem maximinVal_permute {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    maximinVal (G.permute σ) k = maximinVal G (σ k) := by
  unfold maximinVal
  congr 1; funext v
  have hfn : (fun x : ∀ j, (G.permute σ).A j => (G.permute σ).U (Function.update x k v) k) =
      fun x => G.U (Function.update (pushProfile G σ x) (σ k) v) (σ k) := by
    funext x
    change G.U (pushProfile G σ (Function.update x k v)) (σ k) = _
    congr 1; funext i
    by_cases hi : i = σ k
    · subst hi
      have h1 : pushProfile G σ (Function.update x k v) (σ k) = v := by
        have h := congrFun (pullProfile_pushProfile G σ (Function.update x k v)) k
        dsimp [pullProfile] at h
        rw [Function.update_self] at h
        exact h
      exact h1.trans (Function.update_self (σ k) v (pushProfile G σ x)).symm
    · have hne : σ.symm i ≠ k := fun h => hi (by simpa using congrArg σ h)
      let v' : G.A (σ k) := v
      change cast (congrArg G.A (σ.apply_symm_apply i)) (Function.update x k v (σ.symm i)) =
        Function.update (pushProfile G σ x) (σ k) v' i
      have h1 := Function.update_of_ne hne v x
      have h2 := Function.update_of_ne hi v' (pushProfile G σ x)
      rw [h1, h2]; rfl
  rw [hfn]
  exact finMin_comp_surj (fun y : ∀ j, G.A j => G.U (Function.update y (σ k) v) (σ k))
    (pushProfile_surjective G σ)

theorem suffixRoseVal_ge_maximin {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (i : Fin n) :
    maximinVal G i ≤ suffixRoseVal G i := by
  unfold suffixRoseVal suffixInitVal
  have hfact_pos : (0 : R) < ((n.factorial : ℕ) : R) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [le_div_iff₀ hfact_pos]
  have hsum : ∑ σ : Equiv.Perm (Fin n), maximinVal G i ≤
      ∑ σ : Equiv.Perm (Fin n), suffixInitId (G.permute σ) (σ.symm i) := by
    refine Finset.sum_le_sum fun σ _ => ?_
    have h := suffixInitId_ge_maximin (G.permute σ) (σ.symm i)
    rwa [maximinVal_permute, Equiv.apply_symm_apply] at h
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm] using hsum

/-- **Proposition 12 — Sub-Max (`suffixInitId_le_max`)**: `suffixInitId G b ≤ maxPayoff G b`. -/
theorem suffixInitId_le_max :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (b : Fin n),
      suffixInitId G b ≤ maxPayoff G b
  | 0, _, b => b.elim0
  | m + 1, G, b => by
    refine Fin.cases ?_ ?_ b
    · simp only [suffixInitId, Fin.val_zero, Nat.zero_add, suffixPrefixId, sub_zero]
      refine finMax_le_iff.mpr fun v => ?_
      cases m with
      | zero =>
        have hemp : Finset.univ.filter (fun j : Fin 0 => 0 ≤ j.val) = ∅ := by ext j; exact j.elim0
        rw [hemp, Finset.sum_empty, sub_zero]
        unfold headMaxSurplus
        refine finMax_le_iff.mpr fun x => ?_
        rw [Fin.sum_univ_one]
        exact le_finMax (fun y : ∀ i, G.A i => G.U y 0) (Fin.cons v x)
      | succ m' =>
        have huniv : Finset.univ.filter (fun j : Fin (m' + 1) => 0 ≤ j.val) = Finset.univ := by
          ext j; simp
        rw [huniv, suffixInitId_pareto (G.subgameHead v) (by omega)]
        unfold headMaxSurplus
        rcases finMax_exists (fun x : ∀ j : Fin (m' + 1), G.A j.succ =>
          ∑ i : Fin (m' + 2), G.U (Fin.cons v x) i) with ⟨x₀, hx₀⟩
        rw [hx₀]
        have hleS := le_finMax (fun x : ∀ j : Fin (m' + 1), (G.subgameHead v).A j =>
          ∑ j : Fin (m' + 1), (G.subgameHead v).U x j) x₀
        have hsum : ∑ i : Fin (m' + 2), G.U (Fin.cons v x₀) i =
            G.U (Fin.cons v x₀) 0 + ∑ j : Fin (m' + 1), (G.subgameHead v).U x₀ j := by
          rw [Fin.sum_univ_succ]; rfl
        have hmax := le_finMax (fun y : ∀ i, G.A i => G.U y 0) (Fin.cons v x₀)
        unfold maxPayoff; linarith
    · intro j₀
      simp only [suffixInitId, Fin.val_succ, suffixPrefixId]
      rcases finMax_exists (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val),
          suffixInitId (G.subgameHead v) j) with ⟨v₀, hv₀⟩
      rw [hv₀]
      have hle := le_finMax (fun v : G.A 0 =>
        headMaxSurplus G v -
        ∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val),
          suffixInitId (G.subgameHead v) j) v₀
      have hmem : j₀ ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val) := by simp
      have hdiff :
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val),
            suffixInitId (G.subgameHead v₀) j) -
          (∑ j ∈ Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val),
            suffixInitId (G.subgameHead v₀) j) =
          suffixInitId (G.subgameHead v₀) j₀ := by
        rw [← Finset.add_sum_erase _ _ hmem]
        have herase : (Finset.univ.filter (fun j : Fin m => j₀.val ≤ j.val)).erase j₀ =
            Finset.univ.filter (fun j : Fin m => j₀.val + 1 ≤ j.val) := by
          ext j; simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
            ne_eq, Fin.ext_iff]; omega
        rw [herase]; ring
      have hih := suffixInitId_le_max (G.subgameHead v₀) j₀
      have hmax_le : maxPayoff (G.subgameHead v₀) j₀ ≤ maxPayoff G j₀.succ := by
        unfold maxPayoff
        refine finMax_le_iff.mpr fun x =>
          le_finMax (fun y : ∀ i, G.A i => G.U y j₀.succ) (Fin.cons v₀ x)
      linarith

theorem maxPayoff_permute {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (k : Fin n) :
    maxPayoff (G.permute σ) k = maxPayoff G (σ k) :=
  finMax_comp_surj (fun y : ∀ i, G.A i => G.U y (σ k)) (pushProfile_surjective G σ)

theorem suffixRoseVal_le_max {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (i : Fin n) :
    suffixRoseVal G i ≤ maxPayoff G i := by
  unfold suffixRoseVal suffixInitVal
  have hfact_pos : (0 : R) < ((n.factorial : ℕ) : R) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n)
  rw [div_le_iff₀ hfact_pos]
  have hsum : ∑ σ : Equiv.Perm (Fin n), suffixInitId (G.permute σ) (σ.symm i) ≤
      ∑ σ : Equiv.Perm (Fin n), maxPayoff G i := by
    refine Finset.sum_le_sum fun σ _ => ?_
    have h := suffixInitId_le_max (G.permute σ) (σ.symm i)
    rwa [maxPayoff_permute, Equiv.apply_symm_apply] at h
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_comm] using hsum

/-- **Proposition 13 — First-Mover Action Monotonicity (`suffixInitId_zero_action_mono`)**:
Embedding player `0`'s action set into a larger game `G'` (keeping all other players' actions
identical) weakly increases player `0`'s first-mover Suffix-ROSE payoff! -/
theorem suffixInitId_zero_action_mono {n : ℕ} (G G' : NPlayerGame.{uR, uA} (n + 1) R)
    (hA : ∀ j : Fin n, G.A j.succ = G'.A j.succ)
    (ι : G.A 0 → G'.A 0)
    (hU : ∀ (v : G.A 0) (x : ∀ j : Fin n, G.A j.succ) (i : Fin (n + 1)),
      G'.U (Fin.cons (ι v) (fun j => cast (hA j) (x j))) i = G.U (Fin.cons v x) i) :
    suffixInitId G 0 ≤ suffixInitId G' 0 := by
  simp only [suffixInitId, Fin.val_zero, Nat.zero_add, suffixPrefixId, sub_zero]
  refine finMax_le_iff.mpr fun v => ?_
  refine le_trans ?_ (le_finMax _ (ι v))
  have hM : headMaxSurplus G' (ι v) = headMaxSurplus G v := by
    unfold headMaxSurplus
    let toG' : (∀ j : Fin n, G.A j.succ) → (∀ j : Fin n, G'.A j.succ) :=
      fun x j => cast (hA j) (x j)
    have hsurj : Function.Surjective toG' := fun y =>
      ⟨fun j => cast (hA j).symm (y j), funext fun j => by simp [toG']⟩
    rw [← finMax_comp_surj _ hsurj]
    congr 1; funext x
    exact Finset.sum_congr rfl fun i _ => hU v x i
  have hsum :
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 ≤ j.val),
        suffixInitId (G'.subgameHead (ι v)) j =
      ∑ j ∈ Finset.univ.filter (fun j : Fin n => 0 ≤ j.val),
        suffixInitId (G.subgameHead v) j := by
    cases n with
    | zero => simp
    | succ m =>
      have huniv : Finset.univ.filter (fun j : Fin (m + 1) => 0 ≤ j.val) = Finset.univ := by
        ext j; simp
      rw [huniv, suffixInitId_pareto (G'.subgameHead (ι v)) (by omega),
        suffixInitId_pareto (G.subgameHead v) (by omega)]
      let toG' : (∀ j : Fin (m + 1), (G.subgameHead v).A j) →
          (∀ j : Fin (m + 1), (G'.subgameHead (ι v)).A j) :=
        fun x j => cast (hA j) (x j)
      have hsurj : Function.Surjective toG' := fun y =>
        ⟨fun j => cast (hA j).symm (y j), funext fun j => cast_cast _ _ _⟩
      rw [← finMax_comp_surj
        (fun y : ∀ j : Fin (m + 1), (G'.subgameHead (ι v)).A j =>
          ∑ j : Fin (m + 1), (G'.subgameHead (ι v)).U y j) hsurj]
      congr 1; funext x
      exact Finset.sum_congr rfl fun j _ => hU v x j.succ
  rw [hM, hsum]

/-! #### All-Suffix Coalitional `α`-Maximin (`suffixInitVal_suffix_ge_alphaMaximin`) -/

/-- Helper: `alphaMaximin (G.permute σ) S = alphaMaximin G (S.image σ)`. -/
theorem alphaMaximin_permute {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (σ : Equiv.Perm (Fin n))
    (S : Finset (Fin n)) :
    alphaMaximin (G.permute σ) S = alphaMaximin G (S.image σ) := by
  unfold alphaMaximin
  let mapS : (∀ k : {j : Fin n // j ∈ S}, (G.permute σ).A k.1) →
      (∀ i : {j : Fin n // j ∈ S.image σ}, G.A i.1) :=
    fun xS i => cast (congrArg G.A (σ.apply_symm_apply i.1))
      (xS ⟨σ.symm i.1, by
        rcases Finset.mem_image.mp i.2 with ⟨k, hk, hki⟩
        simpa [← hki] using hk⟩)
  have hsurjS : Function.Surjective mapS := by
    intro yS
    refine ⟨fun k => yS ⟨σ k.1, Finset.mem_image.mpr ⟨k.1, k.2, rfl⟩⟩, funext fun i => ?_⟩
    dsimp [mapS]
    have hc : ∀ (m : Fin n) (hm : m ∈ S) (hmi : σ m = i.1),
        cast (congrArg G.A hmi) (yS ⟨σ m, Finset.mem_image.mpr ⟨m, hm, rfl⟩⟩) = yS i := by
      intro m hm hmi
      cases i with | mk iv hi =>
        dsimp at hmi; subst hmi; rfl
    exact hc (σ.symm i.1) (by
      rcases Finset.mem_image.mp i.2 with ⟨k, hk, hki⟩
      simpa [← hki] using hk) (σ.apply_symm_apply i.1)
  rw [← finMax_comp_surj _ hsurjS]
  congr 1; funext xS
  let mapC : (∀ k : {j : Fin n // j ∉ S}, (G.permute σ).A k.1) →
      (∀ i : {j : Fin n // j ∉ S.image σ}, G.A i.1) :=
    fun xC i => cast (congrArg G.A (σ.apply_symm_apply i.1))
      (xC ⟨σ.symm i.1, fun hmem => i.2 (Finset.mem_image.mpr ⟨σ.symm i.1, hmem, σ.apply_symm_apply i.1⟩)⟩)
  have hsurjC : Function.Surjective mapC := by
    intro yC
    refine ⟨fun k => yC ⟨σ k.1, fun hmem => by
      rcases Finset.mem_image.mp hmem with ⟨r, hr, hrk⟩
      exact k.2 (σ.injective hrk ▸ hr)⟩, funext fun i => ?_⟩
    dsimp [mapC]
    have hc : ∀ (m : Fin n) (hm : m ∉ S) (hmi : σ m = i.1),
        cast (congrArg G.A hmi) (yC ⟨σ m, fun h => by
          rcases Finset.mem_image.mp h with ⟨r, hr, hrm⟩
          exact hm (σ.injective hrm ▸ hr)⟩) = yC i := by
      intro m hm hmi
      cases i with | mk iv hi =>
        dsimp at hmi; subst hmi; rfl
    exact hc (σ.symm i.1) (fun hmem =>
      i.2 (Finset.mem_image.mpr ⟨σ.symm i.1, hmem, σ.apply_symm_apply i.1⟩))
      (σ.apply_symm_apply i.1)
  rw [← finMin_comp_surj _ hsurjC]
  congr 1; funext xC
  rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
  refine Finset.sum_congr rfl fun k _ => ?_
  change G.U (pushProfile G σ (combineProfile (G.permute σ) S xS xC)) (σ k) =
    G.U (combineProfile G (S.image σ) (mapS xS) (mapC xC)) (σ k)
  congr 1; funext i
  by_cases hi : i ∈ S.image σ
  · have hmem : σ.symm i ∈ S := by
      rcases Finset.mem_image.mp hi with ⟨r, hr, rfl⟩
      simpa using hr
    simp [pushProfile, combineProfile, hi, hmem, mapS]
  · have hnmem : σ.symm i ∉ S := fun h =>
      hi (Finset.mem_image.mpr ⟨σ.symm i, h, σ.apply_symm_apply i⟩)
    simp [pushProfile, combineProfile, hi, hnmem, mapC]

/-- **All-Suffix Coalitional `α`-Maximin for `suffixInitId`**:
For EVERY `n`, game `G`, and suffix start `k ≤ n`, the sum of `suffixInitId G` over `{k, ..., n-1}`
is at least `alphaMaximin G {k, ..., n-1}`! -/
theorem suffixInitId_suffix_ge_alphaMaximin :
    ∀ {n : ℕ} (G : NPlayerGame.{uR, uA} n R) (k : ℕ) (hk : k ≤ n),
      alphaMaximin G (Finset.univ.filter (fun b : Fin n => k ≤ b.val)) ≤
        ∑ b ∈ Finset.univ.filter (fun b : Fin n => k ≤ b.val), suffixInitId G b
  | 0, G, k, _ => by
    have hemp : Finset.univ.filter (fun b : Fin 0 => k ≤ b.val) = ∅ := by ext b; exact b.elim0
    simp [hemp, alphaMaximin_empty]
  | m + 1, G, 0, _ => by
    have huniv : Finset.univ.filter (fun b : Fin (m + 1) => 0 ≤ b.val) = Finset.univ := by
      ext b; simp
    rw [huniv, alphaMaximin_univ, suffixInitId_pareto G (by omega)]
  | m + 1, G, k + 1, hk => by
    rw [sum_suffixInitId_ge G (k + 1) hk]
    simp only [suffixPrefixId]
    rcases finMax_exists (fun v : G.A 0 =>
      headMaxSurplus G v -
      ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
        suffixInitId (G.subgameHead v) j) with ⟨v₀, hv₀⟩
    rw [hv₀]
    -- Since `headMaxSurplus G v₀ ≤ M`, `M - (headMaxSurplus G v₀ - tail(v₀)) ≥ tail(v₀)`!
    have hleM : headMaxSurplus G v₀ ≤ finMax (fun y : ∀ i, G.A i => ∑ i : Fin (m + 1), G.U y i) := by
      unfold headMaxSurplus
      refine finMax_le_iff.mpr fun x =>
        le_finMax (fun y : ∀ i, G.A i => ∑ i : Fin (m + 1), G.U y i) (Fin.cons v₀ x)
    -- By IH on `G.subgameHead v₀`, `tail(v₀) ≥ alphaMaximin (G.subgameHead v₀) {j | k ≤ j.val}`!
    have hih := suffixInitId_suffix_ge_alphaMaximin (G.subgameHead v₀) k (by omega)
    -- And `alphaMaximin G {b | k + 1 ≤ b.val} ≤ alphaMaximin (G.subgameHead v₀) {j | k ≤ j.val}`
    -- (by max-min ≤ min-max, instantiating player `0` to `v₀`!).
    have halp :
        alphaMaximin G (Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val)) ≤
        alphaMaximin (G.subgameHead v₀) (Finset.univ.filter (fun j : Fin m => k ≤ j.val)) := by
      unfold alphaMaximin
      refine finMax_le_iff.mpr fun xS => ?_
      let xS' : ∀ j : {r : Fin m // r ∈ Finset.univ.filter (fun r : Fin m => k ≤ r.val)},
          (G.subgameHead v₀).A j.1 :=
        fun j => xS ⟨j.1.succ, by
          have hj := (Finset.mem_filter.mp j.2).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega⟩
      refine le_trans ?_ (le_finMax _ xS')
      refine le_finMin_iff.mpr fun xC' => ?_
      let xC : ∀ i : {r : Fin (m + 1) // r ∉ Finset.univ.filter (fun r : Fin (m + 1) => k + 1 ≤ r.val)},
          G.A i.1 :=
        fun i => Fin.cases (motive := fun r =>
            r ∉ Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val) → G.A r)
          (fun _ => v₀)
          (fun j hj => xC' ⟨j, fun hmem => hj (by
            have hjk := (Finset.mem_filter.mp hmem).2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega)⟩)
          i.1 i.2
      refine le_trans (finMin_le _ xC) ?_
      have hprof : combineProfile G (Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val)) xS xC =
          Fin.cons v₀ (combineProfile (G.subgameHead v₀)
            (Finset.univ.filter (fun j : Fin m => k ≤ j.val)) xS' xC') := by
        funext i
        refine Fin.cases ?_ ?_ i
        · have h0 : (0 : Fin (m + 1)) ∉
              Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val) := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_zero]; omega
          simp only [combineProfile, h0, ↓reduceDIte, Fin.cons_zero]
          rfl
        · intro j
          change combineProfile G (Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val)) xS xC j.succ =
            combineProfile (G.subgameHead v₀) (Finset.univ.filter (fun j : Fin m => k ≤ j.val)) xS' xC' j
          by_cases hj : k ≤ j.val
          · have hj1 : j.succ ∈ Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
            have hj2 : j ∈ Finset.univ.filter (fun r : Fin m => k ≤ r.val) := by simp [hj]
            simp only [combineProfile, hj1, hj2, ↓reduceDIte]
            rfl
          · have hj1 : j.succ ∉ Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val) := by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega
            have hj2 : j ∉ Finset.univ.filter (fun r : Fin m => k ≤ r.val) := by simp [hj]
            simp only [combineProfile, hj1, hj2, ↓reduceDIte]
            rfl
      rw [hprof]
      have hsum_eq :
          ∑ i ∈ Finset.univ.filter (fun b : Fin (m + 1) => k + 1 ≤ b.val),
            G.U (Fin.cons v₀ (combineProfile (G.subgameHead v₀)
              (Finset.univ.filter (fun j : Fin m => k ≤ j.val)) xS' xC')) i =
          ∑ j ∈ Finset.univ.filter (fun j : Fin m => k ≤ j.val),
            (G.subgameHead v₀).U (combineProfile (G.subgameHead v₀)
              (Finset.univ.filter (fun j : Fin m => k ≤ j.val)) xS' xC') j := by
        refine Finset.sum_bij (fun (i : Fin (m + 1)) hi =>
          ⟨i.val - 1, by
            have hge := (Finset.mem_filter.mp hi).2
            have hlt := i.isLt; omega⟩) ?_ ?_ ?_ ?_
        · intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          have hge₁ := (Finset.mem_filter.mp hi₁).2
          have hge₂ := (Finset.mem_filter.mp hi₂).2
          have hval := congrArg Fin.val heq; dsimp at hval; exact Fin.ext (by omega)
        · intro j hj
          have hge := (Finset.mem_filter.mp hj).2
          refine ⟨j.succ, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_succ]; omega,
            by ext; simp⟩
        · intro i hi
          have hge := (Finset.mem_filter.mp hi).2
          have hsucc : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m).succ = i := by
            ext; dsimp; omega
          change G.U _ i = G.U _ (⟨i.val - 1, _⟩ : Fin m).succ
          rw [hsucc]
      rw [hsum_eq]
    linarith

/-- **All-Suffix Coalitional `α`-Maximin for `suffixInitVal`**:
For EVERY `n`, game `G`, ordering `σ : Equiv.Perm (Fin n)`, and suffix start `k ≤ n`,
the suffix coalition `{σ k, ..., σ (n - 1)}` receives at least its coalitional `α`-maximin! -/
theorem suffixInitVal_suffix_ge_alphaMaximin {n : ℕ} (G : NPlayerGame.{uR, uA} n R)
    (σ : Equiv.Perm (Fin n)) (k : ℕ) (hk : k ≤ n) :
    alphaMaximin G (suffixSet σ k) ≤
      ∑ b ∈ Finset.univ.filter (fun b : Fin n => k ≤ b.val), suffixInitVal G σ b := by
  unfold suffixSet suffixInitVal
  rw [← alphaMaximin_permute G σ]
  exact suffixInitId_suffix_ge_alphaMaximin (G.permute σ) k hk

end SuffixProtectedROSE

/-! ### §4 Separation, Non-Uniqueness, & Canonical 3-Player 2-Block Partition Evaluation -/

section SeparationAndBlock2

private theorem finMax_bool_q (f : Bool → ℚ) : finMax f = max (f true) (f false) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f true) (le_finMax f false)

/-- On `chainFrictionGame` with identity ordering `σ = 1` (`0 < 1 < 2`), Suffix-Protected ROSE
gives passive player `0` payoff `0` (and suffix `{1, 2}` gets `10 = v_α({1, 2})`), directly fixing
Chain-ROSE's `6 < 10` violation! -/
theorem chainFrictionGame_suffixInit_id_zero :
    suffixInitVal chainFrictionGame 1 0 = 0 ∧
    suffixInitVal chainFrictionGame 1 1 + suffixInitVal chainFrictionGame 1 2 = 10 := by
  have h0 : suffixInitVal chainFrictionGame 1 0 = 0 := by
    unfold suffixInitVal suffixInitId suffixPrefixId headMaxSurplus
    simp only [sub_zero]
    have hfilt : Finset.univ.filter (fun j : Fin 2 => 0 ≤ j.val) = Finset.univ := by decide
    simp_rw [hfilt]
    have hpt : ∀ v : (chainFrictionGame.permute 1).A 0,
        finMax (fun x : ∀ j : Fin 2, (chainFrictionGame.permute 1).A j.succ =>
          ∑ i : Fin 3, (chainFrictionGame.permute 1).U (Fin.cons v x) i) -
        ∑ j : Fin 2, suffixInitId ((chainFrictionGame.permute 1).subgameHead v) j = 0 := by
      intro v
      rw [suffixInitId_pareto _ (by omega)]
      let toPair : (∀ j : Fin 2, (chainFrictionGame.permute 1).A j.succ) → Bool × Bool :=
        fun x => (x 0, x 1)
      have hsurj : Function.Surjective toPair := fun ⟨b₁, b₂⟩ =>
        ⟨fun j => match j with | ⟨0, _⟩ => b₁ | ⟨1, _⟩ => b₂, rfl⟩
      have hM1 : finMax (fun x : ∀ j : Fin 2, (chainFrictionGame.permute 1).A j.succ =>
          ∑ i : Fin 3, (chainFrictionGame.permute 1).U (Fin.cons v x) i) = 10 := by
        have heq : (fun x : ∀ j : Fin 2, (chainFrictionGame.permute 1).A j.succ =>
            ∑ i : Fin 3, (chainFrictionGame.permute 1).U (Fin.cons v x) i) =
            fun x => (fun p : Bool × Bool =>
              chainFrictionPayoff p.1 p.2 0 + chainFrictionPayoff p.1 p.2 1 +
              chainFrictionPayoff p.1 p.2 2) (toPair x) := by
          funext x; rw [Fin.sum_univ_three]; rfl
        rw [heq, finMax_comp_surj (fun p : Bool × Bool =>
              chainFrictionPayoff p.1 p.2 0 + chainFrictionPayoff p.1 p.2 1 +
              chainFrictionPayoff p.1 p.2 2) hsurj]
        apply le_antisymm
        · exact finMax_le_iff.mpr fun ⟨b₁, b₂⟩ => by
            cases b₁ <;> cases b₂ <;> norm_num [chainFrictionPayoff]
        · have h := le_finMax (fun p : Bool × Bool =>
            chainFrictionPayoff p.1 p.2 0 + chainFrictionPayoff p.1 p.2 1 +
            chainFrictionPayoff p.1 p.2 2) (true, true)
          norm_num [chainFrictionPayoff] at h; exact h
      have hM2 : finMax (fun x : ∀ j : Fin 2, ((chainFrictionGame.permute 1).subgameHead v).A j =>
          ∑ j : Fin 2, ((chainFrictionGame.permute 1).subgameHead v).U x j) = 10 := by
        let toPair2 : (∀ j : Fin 2, ((chainFrictionGame.permute 1).subgameHead v).A j) → Bool × Bool :=
          fun x => (x 0, x 1)
        have hsurj2 : Function.Surjective toPair2 := fun ⟨b₁, b₂⟩ =>
          ⟨fun j => match j with | ⟨0, _⟩ => b₁ | ⟨1, _⟩ => b₂, rfl⟩
        have heq : (fun x : ∀ j : Fin 2, ((chainFrictionGame.permute 1).subgameHead v).A j =>
            ∑ j : Fin 2, ((chainFrictionGame.permute 1).subgameHead v).U x j) =
            fun x => (fun p : Bool × Bool =>
              chainFrictionPayoff p.1 p.2 1 + chainFrictionPayoff p.1 p.2 2) (toPair2 x) := by
          funext x; rw [Fin.sum_univ_two]; rfl
        rw [heq, finMax_comp_surj (fun p : Bool × Bool =>
              chainFrictionPayoff p.1 p.2 1 + chainFrictionPayoff p.1 p.2 2) hsurj2]
        apply le_antisymm
        · exact finMax_le_iff.mpr fun ⟨b₁, b₂⟩ => by
            cases b₁ <;> cases b₂ <;> norm_num [chainFrictionPayoff]
        · have h := le_finMax (fun p : Bool × Bool =>
            chainFrictionPayoff p.1 p.2 1 + chainFrictionPayoff p.1 p.2 2) (true, true)
          norm_num [chainFrictionPayoff] at h; exact h
      rw [hM1, hM2, sub_self]
    simp_rw [hpt, finMax_const]
  have hpar := suffixInitVal_pareto chainFrictionGame 1 (by omega)
  rw [Fin.sum_univ_three, chainFrictionGame_maxSurplus, h0] at hpar
  exact ⟨h0, by linarith⟩

private theorem cast_symm_eq {i j : Fin 3} (h : i = j) (a : chainFrictionAct j) :
    cast (congrArg chainFrictionAct h) (cast (congrArg chainFrictionAct h.symm) a) = a := by
  subst h; rfl

/-- Helper: compute `suffixInitVal chainFrictionGame σ (σ.symm 0)` for every `σ ∈ S_3`!
Player `0` gets `0` on `(0,1,2), (0,2,1), (1,2,0), (2,1,0)` and `4` on `(1,0,2), (2,0,1)`,
so `suffixRoseVal chainFrictionGame 0 = 8 / 6 = 4 / 3`! -/
theorem chainFrictionGame_suffixRoseVal_zero :
    suffixRoseVal chainFrictionGame 0 = 4 / 3 := by
  -- Evaluate all 6 permutations cleanly via `fin_cases`? Better: compute by cases on `σ.symm 0`!
  -- * `σ.symm 0 = 0` (2 perms: `1` and `swap 1 2`): player `0` moves first → gets `0`!
  -- * `σ.symm 0 = 2` (2 perms): player `0` moves last → suffix `{0}` gets `M - v^+({1,2}) = 10 - 10 = 0`!
  -- * `σ.symm 0 = 1` (2 perms: `swap 0 1` and `(0 2 1)`): player `0` is middle → gets `4`!
  have hcase0 : ∀ σ : Equiv.Perm (Fin 3), σ 0 = 0 → suffixInitVal chainFrictionGame σ 0 = 0 := by
    intro σ hσ0
    -- Suffix `{σ 1, σ 2} = {1, 2}` has `alphaMaximin = 10 = M`, while `0 ≤ suffixInitVal σ 0`!
    have hsuf := suffixInitVal_suffix_ge_alphaMaximin chainFrictionGame σ 1 (by omega)
    have hset : suffixSet σ 1 = {1, 2} := by
      ext j
      simp only [suffixSet, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨b, hb, rfl⟩
        have hne : σ b ≠ 0 := by
          rw [← hσ0]; intro h; have := σ.injective h; subst this; simp at hb
        have h3 : σ b = 0 ∨ σ b = 1 ∨ σ b = 2 := by
          have := (σ b).isLt; omega
        rcases h3 with h0 | h1 | h2
        · exact absurd h0 hne
        · exact Or.inl h1
        · exact Or.inr h2
      · rintro (rfl | rfl)
        · refine ⟨σ.symm 1, ?_, σ.apply_symm_apply 1⟩
          have hne : σ.symm 1 ≠ 0 := fun h => by
            have := congrArg σ h; rw [σ.apply_symm_apply, hσ0] at this; exact absurd this (by decide)
          have hval := (σ.symm 1).isLt
          have hne0 : (σ.symm 1).val ≠ 0 := fun h => hne (Fin.ext h)
          omega
        · refine ⟨σ.symm 2, ?_, σ.apply_symm_apply 2⟩
          have hne : σ.symm 2 ≠ 0 := fun h => by
            have := congrArg σ h; rw [σ.apply_symm_apply, hσ0] at this; exact absurd this (by decide)
          have hval := (σ.symm 2).isLt
          have hne0 : (σ.symm 2).val ≠ 0 := fun h => hne (Fin.ext h)
          omega
    rw [hset, chainFrictionGame_alphaMaximin_12] at hsuf
    have hfilt : Finset.univ.filter (fun b : Fin 3 => 1 ≤ b.val) = {1, 2} := by decide
    rw [hfilt, Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2)] at hsuf
    have hpar := suffixInitVal_pareto chainFrictionGame σ (by omega)
    rw [Fin.sum_univ_three, chainFrictionGame_maxSurplus] at hpar
    have hnn : (0 : ℚ) ≤ suffixInitVal chainFrictionGame σ 0 := by
      have hge := suffixInitId_ge_maximin (chainFrictionGame.permute σ) 0
      rw [maximinVal_permute, hσ0] at hge
      have hmax0 : (0 : ℚ) ≤ maximinVal chainFrictionGame 0 := by
        unfold maximinVal
        refine le_trans ?_ (le_finMax _ (PUnit.unit : chainFrictionGame.A 0))
        refine le_finMin_iff.mpr fun x => ?_
        let y := Function.update x 0 (PUnit.unit : chainFrictionGame.A 0)
        change (0 : ℚ) ≤ chainFrictionPayoff (y 1) (y 2) 0
        cases (y 1 : Bool) <;> cases (y 2 : Bool) <;> norm_num [chainFrictionPayoff]
      exact le_trans hmax0 hge
    linarith
  have hcase2 : ∀ σ : Equiv.Perm (Fin 3), σ 2 = 0 → suffixInitVal chainFrictionGame σ 2 = 0 := by
    intro σ hσ2
    -- `suffixInitVal σ 2 = M - suffixPrefixId (permute σ) 2`, and `suffixPrefixId 2 ≥ 10`!
    -- Even easier: `suffixInitVal σ 0 + suffixInitVal σ 1 ≤ 10`, and `suffixInitVal σ 2 ≤ 0`!
    -- Wait: check `suffixPrefixId (permute σ) 2 = 10` by picking `v = true` (first player plays `true`)!
    have hle : suffixInitVal chainFrictionGame σ 2 ≤ 0 := by
      have hpar := suffixInitVal_pareto chainFrictionGame σ (by omega)
      rw [Fin.sum_univ_three, chainFrictionGame_maxSurplus] at hpar
      -- Show `suffixPrefixId (permute σ) 2 ≥ 10`!
      have hsum01 : suffixInitVal chainFrictionGame σ 0 + suffixInitVal chainFrictionGame σ 1 =
          suffixPrefixId (chainFrictionGame.permute σ) 2 := by
        have h := sum_suffixInitId_lt (chainFrictionGame.permute σ) 2 (by omega)
        have hf : Finset.univ.filter (fun b : Fin 3 => b.val < 2) = {0, 1} := by decide
        rw [hf, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h
        exact h
      have hge10 : (10 : ℚ) ≤ suffixPrefixId (chainFrictionGame.permute σ) 2 := by
        simp only [suffixPrefixId]
        have hf1 : Finset.univ.filter (fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
        simp_rw [hf1, Finset.sum_singleton]
        have hcases : (σ 0 = 1 ∧ σ 1 = 2) ∨ (σ 0 = 2 ∧ σ 1 = 1) := by
          have hall : ∀ π : Equiv.Perm (Fin 3), π 2 = 0 →
              (π 0 = 1 ∧ π 1 = 2) ∨ (π 0 = 2 ∧ π 1 = 1) := by decide
          exact hall σ hσ2
        rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
        · -- `σ 0 = 1, σ 1 = 2, σ 2 = 0`: pick `v = true` (in `G.A 1 = Bool`)!
          let v : (chainFrictionGame.permute σ).A 0 := cast (congrArg chainFrictionAct h0.symm) true
          refine le_trans ?_ (le_finMax _ v)
          -- At `v = true`, `headMaxSurplus = 10` and `subgameHead` has player `1` = original player `0`,
          -- whose payoff is `0` whenever player `1` plays `true`! So `suffixInitId (subgameHead v) 1 = 0`!
          have hM : headMaxSurplus (chainFrictionGame.permute σ) v = 10 := by
            unfold headMaxSurplus
            apply le_antisymm
            · refine finMax_le_iff.mpr fun x => ?_
              have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
              change ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i) ≤ 10
              rw [heq, Fin.sum_univ_three]
              change chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2 ≤ 10
              cases (pushProfile chainFrictionGame σ (Fin.cons v x) 1 : Bool) <;>
                cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;>
                norm_num [chainFrictionPayoff]
            · let x : ∀ j : Fin 2, (chainFrictionGame.permute σ).A j.succ := fun j =>
                match j with
                | ⟨0, _⟩ => cast (congrArg chainFrictionAct h1.symm) true
                | ⟨1, _⟩ => cast (congrArg chainFrictionAct hσ2.symm) PUnit.unit
              refine le_trans ?_ (le_finMax _ x)
              have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
              change (10 : ℚ) ≤ ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i)
              rw [heq, Fin.sum_univ_three]
              have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (true : chainFrictionGame.A 1) := by
                rw [pushProfile_apply_eq _ _ _ 0 1 h0]; exact cast_symm_eq h0 true
              have hp2 : pushProfile chainFrictionGame σ (Fin.cons v x) 2 = (true : chainFrictionGame.A 2) := by
                rw [pushProfile_apply_eq _ _ _ 1 2 h1]; exact cast_symm_eq h1 true
              change (10 : ℚ) ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2
              rw [hp1, hp2]; norm_num [chainFrictionPayoff]
          have hnull : suffixInitId ((chainFrictionGame.permute σ).subgameHead v) 1 = 0 := by
            refine suffixInitId_nullPlayer _ 1 fun x => ?_
            change chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ 2) = 0
            rw [hσ2]
            have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (true : chainFrictionGame.A 1) := by
              rw [pushProfile_apply_eq _ _ _ 0 1 h0]; exact cast_symm_eq h0 true
            change chainFrictionPayoff (pushProfile chainFrictionGame σ (Fin.cons v x) 1) _ 0 = 0
            rw [hp1]
            cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;> norm_num [chainFrictionPayoff]
          rw [hM, hnull]; norm_num
        · -- `σ 0 = 2, σ 1 = 1, σ 2 = 0`: pick `v = true` (in `G.A 2 = Bool`)!
          let v : (chainFrictionGame.permute σ).A 0 := cast (congrArg chainFrictionAct h0.symm) true
          refine le_trans ?_ (le_finMax _ v)
          have hM : headMaxSurplus (chainFrictionGame.permute σ) v = 10 := by
            unfold headMaxSurplus
            apply le_antisymm
            · refine finMax_le_iff.mpr fun x => ?_
              have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
              change ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i) ≤ 10
              rw [heq, Fin.sum_univ_three]
              change chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2 ≤ 10
              cases (pushProfile chainFrictionGame σ (Fin.cons v x) 1 : Bool) <;>
                cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;>
                norm_num [chainFrictionPayoff]
            · let x : ∀ j : Fin 2, (chainFrictionGame.permute σ).A j.succ := fun j =>
                match j with
                | ⟨0, _⟩ => cast (congrArg chainFrictionAct h1.symm) true
                | ⟨1, _⟩ => cast (congrArg chainFrictionAct hσ2.symm) PUnit.unit
              refine le_trans ?_ (le_finMax _ x)
              have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
              change (10 : ℚ) ≤ ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i)
              rw [heq, Fin.sum_univ_three]
              have hp2 : pushProfile chainFrictionGame σ (Fin.cons v x) 2 = (true : chainFrictionGame.A 2) := by
                rw [pushProfile_apply_eq _ _ _ 0 2 h0]; exact cast_symm_eq h0 true
              have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (true : chainFrictionGame.A 1) := by
                rw [pushProfile_apply_eq _ _ _ 1 1 h1]; exact cast_symm_eq h1 true
              change (10 : ℚ) ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2
              rw [hp1, hp2]; norm_num [chainFrictionPayoff]
          have hs0 : (10 : ℚ) ≤ suffixInitId ((chainFrictionGame.permute σ).subgameHead v) 0 := by
            have hge := suffixInitId_ge_maximin ((chainFrictionGame.permute σ).subgameHead v) 0
            refine le_trans ?_ hge
            unfold maximinVal
            let a1 : ((chainFrictionGame.permute σ).subgameHead v).A 0 :=
              cast (congrArg chainFrictionAct h1.symm) true
            refine le_trans ?_ (le_finMax _ a1)
            refine le_finMin_iff.mpr fun x => ?_
            change (10 : ℚ) ≤ chainFrictionGame.U
              (pushProfile chainFrictionGame σ (Fin.cons v (Function.update x 0 a1))) (σ 1)
            have hp2 : pushProfile chainFrictionGame σ (Fin.cons v (Function.update x 0 a1)) 2 =
                (true : chainFrictionGame.A 2) := by
              rw [pushProfile_apply_eq _ _ _ 0 2 h0]; exact cast_symm_eq h0 true
            have hp1 : pushProfile chainFrictionGame σ (Fin.cons v (Function.update x 0 a1)) 1 =
                (true : chainFrictionGame.A 1) := by
              rw [pushProfile_apply_eq _ _ _ 1 1 h1]
              change cast (congrArg chainFrictionAct h1) (Function.update x 0 a1 0) = _
              rw [Function.update_self]; exact cast_symm_eq h1 true
            rw [h1]
            change (10 : ℚ) ≤ chainFrictionPayoff _ _ 1
            rw [hp1, hp2]; norm_num [chainFrictionPayoff]
          have hsub_par := suffixInitId_pareto ((chainFrictionGame.permute σ).subgameHead v) (by omega)
          rw [Fin.sum_univ_two] at hsub_par
          have hsub_M : finMax (fun y : ∀ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).A j =>
              ∑ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).U y j) ≤ 10 := by
            refine finMax_le_iff.mpr fun y => ?_
            rw [Fin.sum_univ_two]
            change chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v y)) (σ 1) +
              chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v y)) (σ 2) ≤ 10
            rw [h1, hσ2]
            change chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 0 ≤ 10
            cases (pushProfile chainFrictionGame σ (Fin.cons v y) 1 : Bool) <;>
              cases (pushProfile chainFrictionGame σ (Fin.cons v y) 2 : Bool) <;>
              norm_num [chainFrictionPayoff]
          rw [hM]; linarith
      linarith
    have hnn : (0 : ℚ) ≤ suffixInitVal chainFrictionGame σ 2 := by
      have hge := suffixInitId_ge_maximin (chainFrictionGame.permute σ) 2
      rw [maximinVal_permute, hσ2] at hge
      have hmax0 : (0 : ℚ) ≤ maximinVal chainFrictionGame 0 := by
        unfold maximinVal
        refine le_trans ?_ (le_finMax _ (PUnit.unit : chainFrictionGame.A 0))
        refine le_finMin_iff.mpr fun x => ?_
        let y := Function.update x 0 (PUnit.unit : chainFrictionGame.A 0)
        change (0 : ℚ) ≤ chainFrictionPayoff (y 1) (y 2) 0
        cases (y 1 : Bool) <;> cases (y 2 : Bool) <;> norm_num [chainFrictionPayoff]
      exact le_trans hmax0 hge
    linarith
  have hcase1 : ∀ σ : Equiv.Perm (Fin 3), σ 1 = 0 → suffixInitVal chainFrictionGame σ 1 ≤ 4 := by
    intro σ hσ1
    have hle := suffixInitId_le_max (chainFrictionGame.permute σ) 1
    rw [maxPayoff_permute, hσ1] at hle
    have hmax4 : maxPayoff chainFrictionGame 0 ≤ 4 := by
      unfold maxPayoff
      refine finMax_le_iff.mpr fun x => ?_
      change chainFrictionPayoff (x 1) (x 2) 0 ≤ 4
      cases (x 1 : Bool) <;> cases (x 2 : Bool) <;> norm_num [chainFrictionPayoff]
    exact le_trans hle hmax4
  have hcase1_eq : ∀ σ : Equiv.Perm (Fin 3), σ 1 = 0 → suffixInitVal chainFrictionGame σ 1 = 4 := by
    intro σ hσ1
    apply le_antisymm (hcase1 σ hσ1)
    have h0_le : suffixInitVal chainFrictionGame σ 0 ≤ 0 := by
      unfold suffixInitVal suffixInitId suffixPrefixId headMaxSurplus
      simp only [Fin.val_zero, Nat.zero_add, sub_zero]
      refine finMax_le_iff.mpr fun v => ?_
      have huniv : Finset.univ.filter (fun j : Fin 2 => 0 ≤ j.val) = Finset.univ := by decide
      rw [huniv, suffixInitId_pareto _ (by omega)]
      rcases finMax_exists (fun x : ∀ j : Fin 2, (chainFrictionGame.permute σ).A j.succ =>
        ∑ i : Fin 3, (chainFrictionGame.permute σ).U (Fin.cons v x) i) with ⟨x₀, hx₀⟩
      rw [hx₀]
      have hcases : (σ 0 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 1) := by
        have hall : ∀ π : Equiv.Perm (Fin 3), π 1 = 0 →
            (π 0 = 1 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 1) := by decide
        exact hall σ hσ1
      rcases hcases with ⟨h0, h2⟩ | ⟨h0, h2⟩
      · let vb : Bool := cast (congrArg chainFrictionAct h0) v
        let xalt : ∀ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).A j := fun j =>
          match j with
          | ⟨0, _⟩ => cast (congrArg chainFrictionAct hσ1.symm) PUnit.unit
          | ⟨1, _⟩ => cast (congrArg chainFrictionAct h2.symm) false
        have hleS := le_finMax (fun x : ∀ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).A j =>
          ∑ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).U x j) xalt
        have hMN_le : ∑ i : Fin 3, (chainFrictionGame.permute σ).U (Fin.cons v x₀) i ≤
            if vb then 10 else 4 := by
          have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x₀)) i)
          change ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x₀)) (σ i) ≤ _
          rw [heq, Fin.sum_univ_three]
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x₀) 1 = (vb : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 0 1 h0]; rfl
          change chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2 ≤ _
          rw [hp1]
          cases vb <;> cases (pushProfile chainFrictionGame σ (Fin.cons v x₀) 2 : Bool) <;>
            norm_num [chainFrictionPayoff]
        have hMS_ge : (if vb then (10 : ℚ) else 4) ≤
            ∑ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).U xalt j := by
          rw [Fin.sum_univ_two]
          change _ ≤ chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v xalt)) (σ 1) +
            chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v xalt)) (σ 2)
          rw [hσ1, h2]
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v xalt) 1 = (vb : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 0 1 h0]; rfl
          have hp2 : pushProfile chainFrictionGame σ (Fin.cons v xalt) 2 = (false : chainFrictionGame.A 2) := by
            rw [pushProfile_apply_eq _ _ _ 2 2 h2]; exact cast_symm_eq h2 false
          change _ ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 2
          rw [hp1, hp2]
          cases vb <;> norm_num [chainFrictionPayoff]
        linarith
      · let vb : Bool := cast (congrArg chainFrictionAct h0) v
        let xalt : ∀ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).A j := fun j =>
          match j with
          | ⟨0, _⟩ => cast (congrArg chainFrictionAct hσ1.symm) PUnit.unit
          | ⟨1, _⟩ => cast (congrArg chainFrictionAct h2.symm) vb
        have hleS := le_finMax (fun x : ∀ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).A j =>
          ∑ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).U x j) xalt
        have hMN_le : ∑ i : Fin 3, (chainFrictionGame.permute σ).U (Fin.cons v x₀) i ≤
            if vb then 10 else 4 := by
          have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x₀)) i)
          change ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x₀)) (σ i) ≤ _
          rw [heq, Fin.sum_univ_three]
          have hp2 : pushProfile chainFrictionGame σ (Fin.cons v x₀) 2 = (vb : chainFrictionGame.A 2) := by
            rw [pushProfile_apply_eq _ _ _ 0 2 h0]; rfl
          change chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2 ≤ _
          rw [hp2]
          cases vb <;> cases (pushProfile chainFrictionGame σ (Fin.cons v x₀) 1 : Bool) <;>
            norm_num [chainFrictionPayoff]
        have hMS_ge : (if vb then (10 : ℚ) else 4) ≤
            ∑ j : Fin 2, ((chainFrictionGame.permute σ).subgameHead v).U xalt j := by
          rw [Fin.sum_univ_two]
          change _ ≤ chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v xalt)) (σ 1) +
            chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v xalt)) (σ 2)
          rw [hσ1, h2]
          have hp2 : pushProfile chainFrictionGame σ (Fin.cons v xalt) 2 = (vb : chainFrictionGame.A 2) := by
            rw [pushProfile_apply_eq _ _ _ 0 2 h0]; rfl
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v xalt) 1 = (vb : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 2 1 h2]; exact cast_symm_eq h2 vb
          change _ ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1
          rw [hp1, hp2]
          cases vb <;> norm_num [chainFrictionPayoff]
        linarith
    have hP2_ge : (4 : ℚ) ≤ suffixPrefixId (chainFrictionGame.permute σ) 2 := by
      simp only [suffixPrefixId]
      have hf1 : Finset.univ.filter (fun j : Fin 2 => 1 ≤ j.val) = {1} := by decide
      simp_rw [hf1, Finset.sum_singleton]
      have hcases : (σ 0 = 1 ∧ σ 2 = 2) ∨ (σ 0 = 2 ∧ σ 2 = 1) := by
        have hall : ∀ π : Equiv.Perm (Fin 3), π 1 = 0 →
            (π 0 = 1 ∧ π 2 = 2) ∨ (π 0 = 2 ∧ π 2 = 1) := by decide
        exact hall σ hσ1
      rcases hcases with ⟨h0, h2⟩ | ⟨h0, h2⟩
      · let v : (chainFrictionGame.permute σ).A 0 := cast (congrArg chainFrictionAct h0.symm) false
        refine le_trans ?_ (le_finMax _ v)
        have hM4 : (4 : ℚ) ≤ headMaxSurplus (chainFrictionGame.permute σ) v := by
          unfold headMaxSurplus
          let x : ∀ j : Fin 2, (chainFrictionGame.permute σ).A j.succ := fun j =>
            match j with
            | ⟨0, _⟩ => cast (congrArg chainFrictionAct hσ1.symm) PUnit.unit
            | ⟨1, _⟩ => cast (congrArg chainFrictionAct h2.symm) false
          refine le_trans ?_ (le_finMax _ x)
          have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
          change (4 : ℚ) ≤ ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i)
          rw [heq, Fin.sum_univ_three]
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (false : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 0 1 h0]; exact cast_symm_eq h0 false
          change (4 : ℚ) ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2
          rw [hp1]
          cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;> norm_num [chainFrictionPayoff]
        have hnull : suffixInitId ((chainFrictionGame.permute σ).subgameHead v) 1 = 0 := by
          refine suffixInitId_nullPlayer _ 1 fun x => ?_
          change chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ 2) = 0
          rw [h2]
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (false : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 0 1 h0]; exact cast_symm_eq h0 false
          change chainFrictionPayoff _ _ 2 = 0
          rw [hp1]
          cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;> norm_num [chainFrictionPayoff]
        rw [hnull]; linarith
      · let v : (chainFrictionGame.permute σ).A 0 := cast (congrArg chainFrictionAct h0.symm) false
        refine le_trans ?_ (le_finMax _ v)
        have hM4 : (4 : ℚ) ≤ headMaxSurplus (chainFrictionGame.permute σ) v := by
          unfold headMaxSurplus
          let x : ∀ j : Fin 2, (chainFrictionGame.permute σ).A j.succ := fun j =>
            match j with
            | ⟨0, _⟩ => cast (congrArg chainFrictionAct hσ1.symm) PUnit.unit
            | ⟨1, _⟩ => cast (congrArg chainFrictionAct h2.symm) false
          refine le_trans ?_ (le_finMax _ x)
          have heq := Equiv.sum_comp σ (fun i => chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) i)
          change (4 : ℚ) ≤ ∑ i : Fin 3, chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ i)
          rw [heq, Fin.sum_univ_three]
          have hp1 : pushProfile chainFrictionGame σ (Fin.cons v x) 1 = (false : chainFrictionGame.A 1) := by
            rw [pushProfile_apply_eq _ _ _ 2 1 h2]; exact cast_symm_eq h2 false
          change (4 : ℚ) ≤ chainFrictionPayoff _ _ 0 + chainFrictionPayoff _ _ 1 + chainFrictionPayoff _ _ 2
          rw [hp1]
          cases (pushProfile chainFrictionGame σ (Fin.cons v x) 2 : Bool) <;> norm_num [chainFrictionPayoff]
        have hle0 : suffixInitId ((chainFrictionGame.permute σ).subgameHead v) 1 ≤ 0 := by
          refine le_trans (suffixInitId_le_max _ 1) ?_
          unfold maxPayoff
          refine finMax_le_iff.mpr fun x => ?_
          change chainFrictionGame.U (pushProfile chainFrictionGame σ (Fin.cons v x)) (σ 2) ≤ 0
          rw [h2]
          have hp2 : pushProfile chainFrictionGame σ (Fin.cons v x) 2 = (false : chainFrictionGame.A 2) := by
            rw [pushProfile_apply_eq _ _ _ 0 2 h0]; exact cast_symm_eq h0 false
          change chainFrictionPayoff _ _ 1 ≤ 0
          rw [hp2]
          cases (pushProfile chainFrictionGame σ (Fin.cons v x) 1 : Bool) <;> norm_num [chainFrictionPayoff]
        linarith
    have hdef : suffixInitVal chainFrictionGame σ 1 =
        suffixPrefixId (chainFrictionGame.permute σ) 2 - suffixInitVal chainFrictionGame σ 0 := by
      simp [suffixInitVal, suffixInitId, suffixPrefixId]
    linarith
  unfold suffixRoseVal
  have hfact : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by norm_num [Nat.factorial]
  rw [hfact]
  have hterm : ∀ σ : Equiv.Perm (Fin 3),
      suffixInitVal chainFrictionGame σ (σ.symm 0) = if σ 1 = 0 then 4 else 0 := by
    intro σ
    by_cases h1 : σ 1 = 0
    · have hs : σ.symm 0 = 1 := by rw [← h1, Equiv.symm_apply_apply]
      rw [if_pos h1, hs]; exact hcase1_eq σ h1
    · rw [if_neg h1]
      have h3 : σ.symm 0 = 0 ∨ σ.symm 0 = 1 ∨ σ.symm 0 = 2 := by
        have := (σ.symm 0).isLt; omega
      rcases h3 with hk | hk | hk
      · rw [hk]; exact hcase0 σ (by simpa [hk] using Equiv.apply_symm_apply σ 0)
      · exfalso; exact h1 (by simpa [hk] using Equiv.apply_symm_apply σ 0)
      · rw [hk]; exact hcase2 σ (by simpa [hk] using Equiv.apply_symm_apply σ 0)
  simp_rw [hterm]
  have hcard : (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 1 = 0)).card = 2 := by decide
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, hcard]
  norm_num

/-- **Non-Uniqueness of `N`-Player ROSE (`roseVal_ne_suffixRoseVal`)**:
Both `roseVal` (Chain-ROSE) and `suffixRoseVal` (Suffix-Protected ROSE) satisfy ALL of Diffractor's
Propositions 3–13 and coincide with `rose2` at `n = 2`, yet they **disagree** at `n = 3`:
on `chainFrictionGame`, `suffixRoseVal 0 = 4/3 < 8/3 = roseVal 0`! -/
theorem roseVal_ne_suffixRoseVal :
    suffixRoseVal chainFrictionGame 0 < roseVal chainFrictionGame 0 ∧
    suffixRoseVal chainFrictionGame ≠ roseVal chainFrictionGame := by
  -- Note: `chainFrictionGame_roseVal_violates_alphaCore` gave `2/3 ≤ roseVal 0`, and actually
  -- `roseVal 0 = 8/3` (since `initVal 1 0 = 4`, and even `initVal (swap 1 2) 0 = 4`, etc.)!
  -- Let's prove `8/3 ≤ roseVal 0` via the 4 orderings `(0,1,2), (0,2,1), (1,0,2), (2,0,1)` OR
  -- simply use `suffixRoseVal 0 = 4/3` and prove `2 ≤ roseVal 0` (from `(0,1,2), (0,2,1), (1,0,2)`
  -- giving `4` each → `≥ 12/6 = 2 > 4/3`)!
  -- Even cleaner: by symmetry of `1` and `2`, `initVal 1 0 = 4` AND `initVal (swap 1 2) 0 = 4`
  -- AND `initVal (swap 0 1) 1 = 4`! Let's show `4 + 4 + 4 = 12`, so `roseVal 0 ≥ 2 > 4/3`!
  have h_id : initVal chainFrictionGame 1 ((1 : Equiv.Perm (Fin 3)).symm 0) = 4 :=
    chainFrictionGame_initVal_id_zero
  -- Check `initVal chainFrictionGame (Equiv.swap 1 2) 0 = 4` directly!
  let sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have h_sw12 : initVal chainFrictionGame sw12 (sw12.symm 0) = 4 := by
    have hs0 : sw12.symm 0 = 0 := by decide
    rw [hs0]
    have hsw0 : sw12 0 = 0 := by decide
    have hsw1 : sw12 1 = 2 := by decide
    have hsw2 : sw12 2 = 1 := by decide
    have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = {0, 1, 2} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx0 : ∀ (a : ℕ) (x : ∀ i, chainFrictionGame.A i),
        contextValAux chainFrictionGame sw12 a 0 (by omega) x =
          max (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
                chainFrictionGame.U (Function.update x 1 (true : chainFrictionGame.A 1)) (sw12 k))
              (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
                chainFrictionGame.U (Function.update x 1 (false : chainFrictionGame.A 1)) (sw12 k)) := by
      intro a x; unfold contextValAux
      change finMax (fun v : Bool => _) = _
      exact finMax_bool_q _
    have hU_upd : ∀ (b₂ b₁ : Bool) (x : ∀ i, chainFrictionGame.A i) (j : Fin 3),
        chainFrictionGame.U
          (Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
            (b₁ : chainFrictionGame.A 1)) j = chainFrictionPayoff b₁ b₂ j := by
      intro b₂ b₁ x j
      have h1 : Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
          (b₁ : chainFrictionGame.A 1) 1 = (b₁ : chainFrictionGame.A 1) := by
        let b₁' : chainFrictionGame.A 1 := b₁
        let b₂' : chainFrictionGame.A 2 := b₂
        exact Function.update_self 1 b₁' (Function.update x 2 b₂')
      have h2 : Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
          (b₁ : chainFrictionGame.A 1) 2 = (b₂ : chainFrictionGame.A 2) := by
        let b₁' : chainFrictionGame.A 1 := b₁
        let b₂' : chainFrictionGame.A 2 := b₂
        change Function.update (Function.update x 2 b₂') 1 b₁' 2 = b₂'
        rw [Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1)]
        exact Function.update_self 2 b₂' x
      change chainFrictionPayoff _ _ j = _
      rw [h1, h2]
    have hctx1_0 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw12 0 1 (by omega) x = 4 := by
      intro x; unfold contextValAux
      change finMax (fun v : Bool =>
        contextValAux chainFrictionGame sw12 0 0 (by omega)
          (Function.update x 2 (v : chainFrictionGame.A 2)) -
        contextValAux chainFrictionGame sw12 2 0 (by omega)
          (Function.update x 2 (v : chainFrictionGame.A 2))) = 4
      rw [finMax_bool_q]; simp_rw [hctx0, hf0, hf2]
      have hsum3 : ∀ b₂ b₁ : Bool,
          ∑ k ∈ ({0, 1, 2} : Finset (Fin 3)),
            chainFrictionGame.U
              (Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
                (b₁ : chainFrictionGame.A 1)) (sw12 k) =
          chainFrictionPayoff b₁ b₂ 0 + chainFrictionPayoff b₁ b₂ 2 +
            chainFrictionPayoff b₁ b₂ 1 := by
        intro b₂ b₁
        rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hsw0, hsw1, hsw2]
        rw [hU_upd b₂ b₁ x 0, hU_upd b₂ b₁ x 2, hU_upd b₂ b₁ x 1]; ring
      have hsum1 : ∀ b₂ b₁ : Bool,
          ∑ k ∈ ({2} : Finset (Fin 3)),
            chainFrictionGame.U
              (Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
                (b₁ : chainFrictionGame.A 1)) (sw12 k) = chainFrictionPayoff b₁ b₂ 1 := by
        intro b₂ b₁; rw [Finset.sum_singleton, hsw2, hU_upd b₂ b₁ x 1]
      rw [hsum3 true true, hsum3 true false, hsum3 false true, hsum3 false false,
        hsum1 true true, hsum1 true false, hsum1 false true, hsum1 false false]
      norm_num [chainFrictionPayoff]
    have hctx1_1 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw12 1 1 (by omega) x = 0 := by
      intro x; unfold contextValAux
      change finMax (fun v : Bool =>
        contextValAux chainFrictionGame sw12 1 0 (by omega)
          (Function.update x 2 (v : chainFrictionGame.A 2)) -
        contextValAux chainFrictionGame sw12 2 0 (by omega)
          (Function.update x 2 (v : chainFrictionGame.A 2))) = 0
      rw [finMax_bool_q]; simp_rw [hctx0, hf1, hf2]
      have hsum2 : ∀ b₂ b₁ : Bool,
          ∑ k ∈ ({1, 2} : Finset (Fin 3)),
            chainFrictionGame.U
              (Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
                (b₁ : chainFrictionGame.A 1)) (sw12 k) =
          chainFrictionPayoff b₁ b₂ 2 + chainFrictionPayoff b₁ b₂ 1 := by
        intro b₂ b₁
        rw [Finset.sum_pair (by decide), hsw1, hsw2, hU_upd b₂ b₁ x 2, hU_upd b₂ b₁ x 1]
      have hsum1 : ∀ b₂ b₁ : Bool,
          ∑ k ∈ ({2} : Finset (Fin 3)),
            chainFrictionGame.U
              (Function.update (Function.update x 2 (b₂ : chainFrictionGame.A 2)) 1
                (b₁ : chainFrictionGame.A 1)) (sw12 k) = chainFrictionPayoff b₁ b₂ 1 := by
        intro b₂ b₁; rw [Finset.sum_singleton, hsw2, hU_upd b₂ b₁ x 1]
      rw [hsum2 true true, hsum2 true false, hsum2 false true, hsum2 false false,
        hsum1 true true, hsum1 true false, hsum1 false true, hsum1 false false]
      norm_num [chainFrictionPayoff]
    have hctx2_0 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw12 0 2 (by omega) x = 4 := by
      intro x; unfold contextValAux
      change finMax (fun v : PUnit =>
        contextValAux chainFrictionGame sw12 0 1 (by omega)
          (Function.update x 0 (v : chainFrictionGame.A 0)) -
        contextValAux chainFrictionGame sw12 1 1 (by omega)
          (Function.update x 0 (v : chainFrictionGame.A 0))) = 4
      simp_rw [hctx1_0, hctx1_1]; norm_num [finMax_const]
    unfold initVal prefixMax contextVal
    simp only [Fin.val_zero, Nat.zero_add, show 0 < 1 ∧ 1 ≤ 3 by omega, and_self, ↓reduceDIte,
      show ¬ (0 < 0 ∧ 0 ≤ 3) by omega, sub_zero]
    simp_rw [hctx2_0]; exact finMax_const 4
  let sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  have h_sw01 : initVal chainFrictionGame sw01 (sw01.symm 0) = 4 := by
    have hs0 : sw01.symm 0 = 1 := by decide
    rw [hs0]
    have hsw0 : sw01 0 = 1 := by decide
    have hsw1 : sw01 1 = 0 := by decide
    have hsw2 : sw01 2 = 2 := by decide
    have hf0 : Finset.univ.filter (fun k : Fin 3 => 0 ≤ k.val) = {0, 1, 2} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 3 => 1 ≤ k.val) = {1, 2} := by decide
    have hf2 : Finset.univ.filter (fun k : Fin 3 => 2 ≤ k.val) = {2} := by decide
    have hctx0 : ∀ (a : ℕ) (x : ∀ i, chainFrictionGame.A i),
        contextValAux chainFrictionGame sw01 a 0 (by omega) x =
          max (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
                chainFrictionGame.U (Function.update x 2 (true : chainFrictionGame.A 2)) (sw01 k))
              (∑ k ∈ Finset.univ.filter (fun k : Fin 3 => a ≤ k.val),
                chainFrictionGame.U (Function.update x 2 (false : chainFrictionGame.A 2)) (sw01 k)) := by
      intro a x; unfold contextValAux
      change finMax (fun v : Bool => _) = _
      exact finMax_bool_q _
    let score1 : Bool → ℚ := fun b => match b with | true => 0 | false => 4
    have hctx1_0 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw01 0 1 (by omega) x = score1 (x 1) := by
      intro x; unfold contextValAux
      have hv_eq : ∀ v : chainFrictionGame.A 0,
          contextValAux chainFrictionGame sw01 0 0 (by omega) (Function.update x 0 v) -
          contextValAux chainFrictionGame sw01 2 0 (by omega) (Function.update x 0 v) =
          score1 (x 1) := by
        intro v
        rw [hctx0, hctx0, hf0, hf2]
        have hU : ∀ b₂ : Bool, ∀ j : Fin 3, chainFrictionGame.U
            (Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2)) j = chainFrictionPayoff (x 1) b₂ j := by
          intro b₂ j
          have h1 : Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2) 1 = x 1 := by
            let b₂' : chainFrictionGame.A 2 := b₂
            change Function.update (Function.update x 0 v) 2 b₂' 1 = x 1
            rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
          have h2 : Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2) 2 = (b₂ : chainFrictionGame.A 2) := by
            let b₂' : chainFrictionGame.A 2 := b₂
            exact Function.update_self 2 b₂' (Function.update x 0 v)
          change chainFrictionPayoff _ _ j = _; rw [h1, h2]
        have hsum3 : ∀ b₂ : Bool,
            ∑ k ∈ ({0, 1, 2} : Finset (Fin 3)),
              chainFrictionGame.U
                (Function.update (Function.update x 0 v) 2
                  (b₂ : chainFrictionGame.A 2)) (sw01 k) =
            chainFrictionPayoff (x 1) b₂ 1 + chainFrictionPayoff (x 1) b₂ 0 +
              chainFrictionPayoff (x 1) b₂ 2 := by
          intro b₂; rw [Finset.sum_insert (by decide), Finset.sum_pair (by decide), hsw0, hsw1, hsw2]
          rw [hU b₂ 1, hU b₂ 0, hU b₂ 2]; ring
        have hsum1 : ∀ b₂ : Bool,
            ∑ k ∈ ({2} : Finset (Fin 3)),
              chainFrictionGame.U
                (Function.update (Function.update x 0 v) 2
                  (b₂ : chainFrictionGame.A 2)) (sw01 k) = chainFrictionPayoff (x 1) b₂ 2 := by
          intro b₂; rw [Finset.sum_singleton, hsw2, hU b₂ 2]
        rw [hsum3 true, hsum3 false, hsum1 true, hsum1 false]
        cases (x 1 : Bool) <;> norm_num [chainFrictionPayoff, score1]
      change finMax (fun v : chainFrictionGame.A 0 =>
        contextValAux chainFrictionGame sw01 0 0 (by omega) (Function.update x 0 v) -
        contextValAux chainFrictionGame sw01 2 0 (by omega) (Function.update x 0 v)) = _
      simp_rw [hv_eq]; exact finMax_const _
    have hctx1_1 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw01 1 1 (by omega) x = score1 (x 1) := by
      intro x; unfold contextValAux
      have hv_eq : ∀ v : chainFrictionGame.A 0,
          contextValAux chainFrictionGame sw01 1 0 (by omega) (Function.update x 0 v) -
          contextValAux chainFrictionGame sw01 2 0 (by omega) (Function.update x 0 v) =
          score1 (x 1) := by
        intro v
        rw [hctx0, hctx0, hf1, hf2]
        have hU : ∀ b₂ : Bool, ∀ j : Fin 3, chainFrictionGame.U
            (Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2)) j = chainFrictionPayoff (x 1) b₂ j := by
          intro b₂ j
          have h1 : Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2) 1 = x 1 := by
            let b₂' : chainFrictionGame.A 2 := b₂
            change Function.update (Function.update x 0 v) 2 b₂' 1 = x 1
            rw [Function.update_of_ne (by decide : (1 : Fin 3) ≠ 2),
              Function.update_of_ne (by decide : (1 : Fin 3) ≠ 0)]
          have h2 : Function.update (Function.update x 0 v) 2
              (b₂ : chainFrictionGame.A 2) 2 = (b₂ : chainFrictionGame.A 2) := by
            let b₂' : chainFrictionGame.A 2 := b₂
            exact Function.update_self 2 b₂' (Function.update x 0 v)
          change chainFrictionPayoff _ _ j = _; rw [h1, h2]
        have hsum2 : ∀ b₂ : Bool,
            ∑ k ∈ ({1, 2} : Finset (Fin 3)),
              chainFrictionGame.U
                (Function.update (Function.update x 0 v) 2
                  (b₂ : chainFrictionGame.A 2)) (sw01 k) =
            chainFrictionPayoff (x 1) b₂ 0 + chainFrictionPayoff (x 1) b₂ 2 := by
          intro b₂; rw [Finset.sum_pair (by decide), hsw1, hsw2, hU b₂ 0, hU b₂ 2]
        have hsum1 : ∀ b₂ : Bool,
            ∑ k ∈ ({2} : Finset (Fin 3)),
              chainFrictionGame.U
                (Function.update (Function.update x 0 v) 2
                  (b₂ : chainFrictionGame.A 2)) (sw01 k) = chainFrictionPayoff (x 1) b₂ 2 := by
          intro b₂; rw [Finset.sum_singleton, hsw2, hU b₂ 2]
        rw [hsum2 true, hsum2 false, hsum1 true, hsum1 false]
        cases (x 1 : Bool) <;> norm_num [chainFrictionPayoff, score1]
      change finMax (fun v : chainFrictionGame.A 0 =>
        contextValAux chainFrictionGame sw01 1 0 (by omega) (Function.update x 0 v) -
        contextValAux chainFrictionGame sw01 2 0 (by omega) (Function.update x 0 v)) = _
      simp_rw [hv_eq]; exact finMax_const _
    have hctx2_0 : ∀ x : ∀ i, chainFrictionGame.A i,
        contextValAux chainFrictionGame sw01 0 2 (by omega) x = 0 := by
      intro x; unfold contextValAux
      change finMax (fun v : Bool =>
        contextValAux chainFrictionGame sw01 0 1 (by omega)
          (Function.update x 1 (v : chainFrictionGame.A 1)) -
        contextValAux chainFrictionGame sw01 1 1 (by omega)
          (Function.update x 1 (v : chainFrictionGame.A 1))) = 0
      simp_rw [hctx1_0, hctx1_1, sub_self]; exact finMax_const 0
    unfold initVal prefixMax contextVal
    simp only [show (1 : Fin 3).val = 1 from rfl, show 0 < 2 ∧ 2 ≤ 3 by omega,
      show 0 < 1 ∧ 1 ≤ 3 by omega, and_self, ↓reduceDIte]
    simp_rw [hctx1_0, hctx2_0, finMax_const, sub_zero]
    apply le_antisymm
    · exact finMax_le_iff.mpr fun x => by cases (x 1 : Bool) <;> norm_num [score1]
    · let xf : ∀ i, chainFrictionGame.A i := fun i =>
        match i with | ⟨0, _⟩ => PUnit.unit | ⟨1, _⟩ => false | ⟨2, _⟩ => false
      have h := le_finMax (fun x : ∀ i, chainFrictionGame.A i => score1 (x 1)) xf
      simpa [xf, score1] using h
  -- Sum over the 3 distinct permutations `{1, sw12, sw01}` (each giving `4`, rest `≥ 0`) → `roseVal 0 ≥ 12 / 6 = 2 > 4 / 3`!
  have hge2 : (2 : ℚ) ≤ roseVal chainFrictionGame 0 := by
    unfold roseVal
    have hfact : ((Nat.factorial 3 : ℕ) : ℚ) = 6 := by norm_num [Nat.factorial]
    rw [hfact]
    have hsub : ({1, sw12, sw01} : Finset (Equiv.Perm (Fin 3))) ⊆ Finset.univ := Finset.subset_univ _
    have hsum_le :
        ∑ σ ∈ ({1, sw12, sw01} : Finset (Equiv.Perm (Fin 3))),
          initVal chainFrictionGame σ (σ.symm 0) ≤
        ∑ σ : Equiv.Perm (Fin 3), initVal chainFrictionGame σ (σ.symm 0) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun σ _ _ => chainFrictionGame_initVal_zero_nonneg σ
    rw [Finset.sum_insert (by decide : (1 : Equiv.Perm (Fin 3)) ∉ ({sw12, sw01} : Finset _)),
      Finset.sum_pair (by decide : sw12 ≠ sw01), h_id, h_sw12, h_sw01] at hsum_le
    linarith
  have hlt : suffixRoseVal chainFrictionGame 0 < roseVal chainFrictionGame 0 := by
    rw [chainFrictionGame_suffixRoseVal_zero]; linarith
  exact ⟨hlt, fun h => ne_of_lt hlt (congrFun h 0)⟩

/-- **Prefix–Suffix Duality Witness on `kingmakerGame` (`kingmakerGame_prefix_suffix_duality`)**:
Under identity ordering `σ = 1` (`0 < 1 < 2`):
* Chain-ROSE protects Prefix `{0, 1}`: `initVal 1 = (10, 0, 0)` (violating Suffix `{1, 2}`: `0 < 10`).
* Suffix-ROSE protects Suffix `{1, 2}`: `suffixInitVal 1 = (0, 0, 10)` (violating Prefix `{0, 1}`: `0 < 10`). -/
theorem kingmakerGame_prefix_suffix_duality :
    initVal kingmakerGame 1 0 = 10 ∧ initVal kingmakerGame 1 1 = 0 ∧ initVal kingmakerGame 1 2 = 0 ∧
    suffixInitVal kingmakerGame 1 0 = 0 ∧ suffixInitVal kingmakerGame 1 1 = 0 ∧
    suffixInitVal kingmakerGame 1 2 = 10 := by
  have hc1 : initVal kingmakerGame 1 1 = 0 :=
    initVal_nullPlayer kingmakerGame 1 1 kingmakerGame_null1
  have hc_pre := initVal_prefix_ge_alphaMaximin kingmakerGame 1 2 (by omega)
  have hpset : prefixSet (1 : Equiv.Perm (Fin 3)) 2 = {0, 1} := by decide
  have hpf : Finset.univ.filter (fun b : Fin 3 => b.val < 2) = {0, 1} := by decide
  rw [hpset, kingmakerGame_alphaMaximin_01, hpf,
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1), hc1, add_zero] at hc_pre
  have hc0_le : initVal kingmakerGame 1 0 ≤ 10 := by
    have h := initVal_le_max kingmakerGame 1 0
    have hm : maxPayoff kingmakerGame 0 ≤ 10 := by
      unfold maxPayoff; refine finMax_le_iff.mpr fun x => ?_
      change kingmakerPayoff (x 1) 0 ≤ 10
      rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
    exact le_trans h hm
  have hc0 : initVal kingmakerGame 1 0 = 10 := le_antisymm hc0_le hc_pre
  have hc_par := initVal_pareto kingmakerGame 1 (by omega)
  rw [Fin.sum_univ_three, kingmakerGame_maxSurplus, hc0, hc1] at hc_par
  have hc2 : initVal kingmakerGame 1 2 = 0 := by linarith
  -- Now Suffix-ROSE on `kingmakerGame` with `σ = 1`!
  have hs1 : suffixInitVal kingmakerGame 1 1 = 0 :=
    suffixInitId_nullPlayer (kingmakerGame.permute 1) 1 (fun x => kingmakerGame_null1 _)
  have hs_suf := suffixInitVal_suffix_ge_alphaMaximin kingmakerGame 1 1 (by omega)
  have hsset : suffixSet (1 : Equiv.Perm (Fin 3)) 1 = {1, 2} := by decide
  have hsf : Finset.univ.filter (fun b : Fin 3 => 1 ≤ b.val) = {1, 2} := by decide
  rw [hsset, kingmakerGame_alphaMaximin_12, hsf,
    Finset.sum_pair (by decide : (1 : Fin 3) ≠ 2), hs1, zero_add] at hs_suf
  have hs2_le : suffixInitVal kingmakerGame 1 2 ≤ 10 := by
    have h := suffixInitId_le_max (kingmakerGame.permute 1) 2
    rw [maxPayoff_permute] at h
    have hm : maxPayoff kingmakerGame 2 ≤ 10 := by
      unfold maxPayoff; refine finMax_le_iff.mpr fun x => ?_
      change kingmakerPayoff (x 1) 2 ≤ 10
      rcases (x 1 : Option Bool) with _ | (_ | _) <;> norm_num [kingmakerPayoff]
    exact le_trans h hm
  have hs2 : suffixInitVal kingmakerGame 1 2 = 10 := le_antisymm hs2_le hs_suf
  have hs_par := suffixInitVal_pareto kingmakerGame 1 (by omega)
  rw [Fin.sum_univ_three, kingmakerGame_maxSurplus, hs1, hs2] at hs_par
  have hs0 : suffixInitVal kingmakerGame 1 0 = 0 := by linarith
  exact ⟨hc0, hc1, hc2, hs0, hs1, hs2⟩

/-! #### Canonical 3-Player Ordered-2-Block Partition Evaluation (`block2Val`) -/

universe uR' uA'
variable {R : Type uR'} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- **Canonical Ordered-2-Block Partition Evaluation (`block2Val`)** for 3-player games:
Given an early block `E ⊆ Fin 3` (with late block `W = univ \ E`):
* If `E = ∅` or `E = univ` (all tied): symmetric average `(roseVal G + suffixRoseVal G) / 2`.
* If `|E| = 2` (`E = {a, b}`, `W = {c}`): average of **Chain-ROSE** over the 2 permutations with
  prefix `E` (guarantees `E` gets `≥ v_α(E)` AND `W` gets `≥ v_α(W)`!).
* If `|E| = 1` (`E = {c}`, `W = {a, b}`): average of **Suffix-ROSE** over the 2 permutations with
  prefix `E` (guarantees `E` gets `≥ v_α(E)` AND `W` gets `≥ v_α(W)`!). -/
def block2Val (G : NPlayerGame.{uR', uA'} 3 R) (E : Finset (Fin 3)) (i : Fin 3) : R :=
  if E.card = 2 then
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ E),
      initVal G σ (σ.symm i)) / 2
  else if E.card = 1 then
    (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ E),
      suffixInitVal G σ (σ.symm i)) / 2
  else
    (roseVal G i + suffixRoseVal G i) / 2

/-- Helper: for `|E| = 2`, exactly 2 permutations in `S_3` place the non-member at rank `2`. -/
private theorem card_perms_notMem_two (E : Finset (Fin 3)) (hE : E.card = 2) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ E)).card = 2 := by
  have hall : ∀ F : Finset (Fin 3), F.card = 2 →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ F)).card = 2 := by decide
  exact hall E hE

/-- Helper: for `|E| = 1`, exactly 2 permutations in `S_3` place the member at rank `0`. -/
private theorem card_perms_mem_zero (E : Finset (Fin 3)) (hE : E.card = 1) :
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ E)).card = 2 := by
  have hall : ∀ F : Finset (Fin 3), F.card = 1 →
      (Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ F)).card = 2 := by decide
  exact hall E hE

/-- **Pareto Efficiency of `block2Val`**: every ordered 2-block partition sums to `maxSurplus G`. -/
theorem block2Val_pareto (G : NPlayerGame.{uR', uA'} 3 R) (E : Finset (Fin 3)) :
    ∑ i : Fin 3, block2Val G E i =
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin 3, G.U x i) := by
  unfold block2Val
  split_ifs with h2 h1
  · rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin 3),
        ∑ i : Fin 3, initVal G σ (σ.symm i) =
          finMax (fun x : ∀ i, G.A i => ∑ i : Fin 3, G.U x i) := fun σ => by
      rw [Equiv.sum_comp σ.symm (initVal G σ)]; exact initVal_pareto G σ (by omega)
    rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, card_perms_notMem_two E h2]
    norm_num
  · rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin 3),
        ∑ i : Fin 3, suffixInitVal G σ (σ.symm i) =
          finMax (fun x : ∀ i, G.A i => ∑ i : Fin 3, G.U x i) := fun σ => by
      rw [Equiv.sum_comp σ.symm (suffixInitVal G σ)]; exact suffixInitVal_pareto G σ (by omega)
    rw [Finset.sum_congr rfl fun σ _ => hinner σ, Finset.sum_const, card_perms_mem_zero E h1]
    norm_num
  · rw [← Finset.sum_div, Finset.sum_add_distrib, roseVal_pareto G (by omega),
      suffixRoseVal_pareto G (by omega)]
    ring

/-- **Both-Blocks Coalitional `α`-Maximin Theorem (`block2Val_both_blocks_ge_alphaMaximin`)**:
For EVERY proper 2-block partition `(E, univ \ E)` of `Fin 3` (`|E| = 1` or `|E| = 2`),
BOTH the early block `E` AND the late block `univ \ E` achieve at least their coalitional
`α`-maximin value under `block2Val G E`! -/
theorem block2Val_both_blocks_ge_alphaMaximin (G : NPlayerGame.{uR', uA'} 3 R)
    (E : Finset (Fin 3)) (hproper : E.card = 1 ∨ E.card = 2) :
    alphaMaximin G E ≤ ∑ i ∈ E, block2Val G E i ∧
    alphaMaximin G (Finset.univ \ E) ≤ ∑ i ∈ Finset.univ \ E, block2Val G E i := by
  rcases hproper with h1 | h2
  · -- `|E| = 1`: `block2Val` averages `suffixInitVal` over `{σ | σ 0 ∈ E}`.
    -- For every such `σ`, `E = {σ 0}` gets `≥ maximin (σ 0) = alphaMaximin E`,
    -- and `univ \ E = suffixSet σ 1` gets `≥ alphaMaximin (univ \ E)`!
    have hne2 : E.card ≠ 2 := by omega
    unfold block2Val
    simp only [h1, show (1 : ℕ) ≠ 2 by decide, ↓reduceIte]
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 0 ∈ E)
    have hcard : S.card = 2 := card_perms_mem_zero E h1
    constructor
    · rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ (by norm_num : (0 : R) < 2)]
      have hterm : ∀ σ ∈ S, alphaMaximin G E ≤ ∑ i ∈ E, suffixInitVal G σ (σ.symm i) := by
        intro σ hσ
        have hmem : σ 0 ∈ E := (Finset.mem_filter.mp hσ).2
        have hEsing : E = {σ 0} := (Finset.card_eq_one.mp h1).elim fun a ha => by
          rw [ha] at hmem ⊢
          rw [Finset.mem_singleton.mp hmem]
        rw [hEsing, alphaMaximin_singleton, Finset.sum_singleton, Equiv.symm_apply_apply]
        have hge := suffixInitId_ge_maximin (G.permute σ) 0
        rwa [maximinVal_permute] at hge
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hcard] at hsum
      simpa [nsmul_eq_mul, mul_comm] using hsum
    · rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ (by norm_num : (0 : R) < 2)]
      have hterm : ∀ σ ∈ S, alphaMaximin G (Finset.univ \ E) ≤
          ∑ i ∈ Finset.univ \ E, suffixInitVal G σ (σ.symm i) := by
        intro σ hσ
        have hmem : σ 0 ∈ E := (Finset.mem_filter.mp hσ).2
        have hEsing : E = {σ 0} := (Finset.card_eq_one.mp h1).elim fun a ha => by
          rw [ha] at hmem ⊢; rw [Finset.mem_singleton.mp hmem]
        have hsuf_eq : Finset.univ \ E = suffixSet σ 1 := by
          rw [hEsing]; ext j
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_singleton,
            suffixSet, Finset.mem_image, Finset.mem_filter]
          constructor
          · intro hj
            refine ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
            have hne : σ.symm j ≠ 0 := fun h => hj (by rw [← h, Equiv.apply_symm_apply])
            have hne0 : (σ.symm j).val ≠ 0 := fun h => hne (Fin.ext h)
            omega
          · rintro ⟨b, hb, rfl⟩ heq
            have : b = 0 := σ.injective heq
            subst this; omega
        rw [hsuf_eq]
        have hsum_eq : ∑ i ∈ suffixSet σ 1, suffixInitVal G σ (σ.symm i) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin 3 => 1 ≤ b.val), suffixInitVal G σ b := by
          unfold suffixSet
          rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
          refine Finset.sum_congr rfl fun b _ => by rw [Equiv.symm_apply_apply]
        rw [hsum_eq]
        exact suffixInitVal_suffix_ge_alphaMaximin G σ 1 (by omega)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hcard] at hsum
      simpa [nsmul_eq_mul, mul_comm] using hsum
  · -- `|E| = 2`: `block2Val` averages `initVal` over `{σ | σ 2 ∉ E}`.
    -- For every such `σ`, `E = prefixSet σ 2` gets `≥ alphaMaximin E` (by `initVal_prefix_ge_alphaMaximin`!),
    -- and `univ \ E = {σ 2}` gets `≥ maximin (σ 2) = alphaMaximin (univ \ E)`!
    unfold block2Val
    simp only [h2, ↓reduceIte]
    let S := Finset.univ.filter (fun σ : Equiv.Perm (Fin 3) => σ 2 ∉ E)
    have hcard : S.card = 2 := card_perms_notMem_two E h2
    constructor
    · rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ (by norm_num : (0 : R) < 2)]
      have hterm : ∀ σ ∈ S, alphaMaximin G E ≤ ∑ i ∈ E, initVal G σ (σ.symm i) := by
        intro σ hσ
        have hnmem : σ 2 ∉ E := (Finset.mem_filter.mp hσ).2
        have hpre_eq : E = prefixSet σ 2 := by
          have hsub : E ⊆ prefixSet σ 2 := by
            intro j hj
            refine Finset.mem_image.mpr ⟨σ.symm j, ?_, σ.apply_symm_apply j⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have hne : σ.symm j ≠ 2 := fun h => hnmem (by rw [← h, Equiv.apply_symm_apply]; exact hj)
            have hlt := (σ.symm j).isLt
            have hne2 : (σ.symm j).val ≠ 2 := fun h => hne (Fin.ext h)
            omega
          have hcard_pre : (prefixSet σ 2).card = 2 := by
            unfold prefixSet
            rw [Finset.card_image_of_injective _ σ.injective]
            decide
          exact Finset.eq_of_subset_of_card_le hsub (by omega)
        rw [hpre_eq]
        have hsum_eq : ∑ i ∈ prefixSet σ 2, initVal G σ (σ.symm i) =
            ∑ b ∈ Finset.univ.filter (fun b : Fin 3 => b.val < 2), initVal G σ b := by
          unfold prefixSet
          rw [Finset.sum_image (fun a _ b _ h => σ.injective h)]
          refine Finset.sum_congr rfl fun b _ => by rw [Equiv.symm_apply_apply]
        rw [hsum_eq]
        exact initVal_prefix_ge_alphaMaximin G σ 2 (by omega)
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hcard] at hsum
      simpa [nsmul_eq_mul, mul_comm] using hsum
    · rw [← Finset.sum_div, Finset.sum_comm, le_div_iff₀ (by norm_num : (0 : R) < 2)]
      have hterm : ∀ σ ∈ S, alphaMaximin G (Finset.univ \ E) ≤
          ∑ i ∈ Finset.univ \ E, initVal G σ (σ.symm i) := by
        intro σ hσ
        have hnmem : σ 2 ∉ E := (Finset.mem_filter.mp hσ).2
        have hcsing : Finset.univ \ E = {σ 2} := by
          have hcard_c : (Finset.univ \ E).card = 1 := by
            rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin, h2]
          rcases Finset.card_eq_one.mp hcard_c with ⟨a, ha⟩
          have hmem : σ 2 ∈ Finset.univ \ E := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hnmem⟩
          rw [ha] at hmem ⊢
          rw [Finset.mem_singleton.mp hmem]
        rw [hcsing, alphaMaximin_singleton, Finset.sum_singleton, Equiv.symm_apply_apply]
        exact initVal_ge_maximin G σ 2
      have hsum := Finset.sum_le_sum hterm
      rw [Finset.sum_const, hcard] at hsum
      simpa [nsmul_eq_mul, mul_comm] using hsum

end SeparationAndBlock2

end Rati.Bargaining
