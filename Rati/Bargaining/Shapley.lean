/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Cooperative TU Games, Shapley Value, Harsanyi Dividends, and Coalition-Perfect Harsanyi ⇔ CoCo

This module formalizes the cooperative-game and algebraic-combinatorial foundations of
Diffractor's *Unifying Bargaining Notions* (Posts 1 & 2, `hCt6GL4SXX6ezkcJn`), completely
`ℝ`-free over any characteristic-0 field `R` (such as `ℚ` or `ℝ`):

## Main Definitions & Results

1. **§1 Subset Möbius Inversion & Harsanyi Dividends**:
   * `harsanyiDividend v S`: `∑_{T ⊆ S} (-1)^{|S| - |T|} v T`.
   * `sum_powerset_harsanyiDividend`: Möbius inversion `∑_{R ⊆ S} harsanyiDividend v R = v S`.
   * `harsanyiDividend_sum_powerset`: Inverse identity recovering `f S` from its prefix sums.
   * `harsanyiDividend_member_inversion`: Member-restricted Möbius inversion on `{R ⊆ S | i ∈ R}`
     (proving Lemma 1 of Diffractor's Post 2 cleanly).
2. **§2 Shapley Value & Axiomatic Characterization (Post 1)**:
   * `shapleyVal v S i`: Marginal-contribution Shapley value of player `i` in grand coalition `S`.
   * All four classical axioms: `shapleyVal_linear`, `shapleyVal_nullPlayer`,
     `shapleyVal_symmetric`, and `shapleyVal_efficiency` (`∑_{i ∈ S} shapleyVal v S i = v S - v ∅`).
   * `shapleyVal_unanimity` & **`shapleyVal_eq_sum_dividends`**: Harsanyi's (1959) dividend
     representation `shapleyVal v S i = ∑_{R ⊆ S, i ∈ R} harsanyiDividend v R / |R|`
     (for `v ∅ = 0`).
   * **`shapleyVal_unique`**: Axiomatic uniqueness of the Shapley value.
   * **`shapleyVal_eq_coalition_diff`** (Post 1, Coalition-Difference Form):
     `shapleyVal v S i = ∑_{R ⊆ S, i ∈ R} ((|S|-|R|)! (|R|-1)! / |S|!) (v R - v (S \ R))`.
3. **§3 Coalition-Perfect Harsanyi Equilibrium ⇔ Coalition-Perfect CoCo Equilibrium (Post 2,
   Theorem 1)**:
   * `harsanyiThreat u S i`: Harsanyi's fallback utility `∑_{R ⊂ S, i ∈ R} (-1)^{|S|-|R|+1} u R i`.
   * `IsHarsanyiSplit` (Condition 4 of Coalition-Perfect Harsanyi Equilibrium) and
     `IsCoCoSplit` (Condition 4 of Coalition-Perfect CoCo Equilibrium).
   * **`harsanyiSplit_iff_cocoSplit`** (Post 2, Theorem 1): Purely constructive proof via
     Harsanyi dividends and Möbius inversion—eliminating all Wolfram Alpha steps!
-/

namespace Rati.Bargaining

variable {N R : Type*} [Field R]

/-! ### §1 Subset Möbius Inversion & Harsanyi Dividends -/

section Mobius

/-- Alternating sum over the powerset of a finite set `A`: `1` if `A = ∅`, else `0`. -/
theorem sum_powerset_neg_one_pow_card [DecidableEq N] (A : Finset N) :
    ∑ T ∈ A.powerset, ((-1 : R) ^ T.card) = if A = ∅ then 1 else 0 := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hne : insert a s ≠ ∅ := Finset.insert_ne_empty a s
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), Finset.powerset_insert, Finset.sum_union]
    · have hmap : ∑ T ∈ s.powerset.image (insert a), ((-1 : R) ^ T.card) =
          -∑ T ∈ s.powerset, ((-1 : R) ^ T.card) := by
        rw [Finset.sum_image]
        · rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun T hT => ?_
          have haT : a ∉ T := fun h => ha (Finset.mem_powerset.mp hT h)
          rw [Finset.card_insert_of_notMem haT, pow_succ]
          ring
        · intro T₁ hT₁ T₂ hT₂ heq
          have ha₁ : a ∉ T₁ := fun h => ha (Finset.mem_powerset.mp hT₁ h)
          have ha₂ : a ∉ T₂ := fun h => ha (Finset.mem_powerset.mp hT₂ h)
          have := congrArg (fun X => X.erase a) heq
          simpa [Finset.erase_insert ha₁, Finset.erase_insert ha₂] using this
      rw [hmap, add_neg_cancel]
    · rw [Finset.disjoint_left]
      intro T hT1 hT2
      rcases Finset.mem_image.mp hT2 with ⟨U, _, rfl⟩
      exact ha (Finset.mem_powerset.mp hT1 (Finset.mem_insert_self a U))

/-- Alternating sum over intermediate subsets `T ⊆ U ⊆ S`: `1` if `T = S`, else `0`. -/
theorem sum_intermediate_neg_one_pow [DecidableEq N] {T S : Finset N} (hTS : T ⊆ S) :
    ∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (U.card - T.card)) =
      if T = S then 1 else 0 := by
  have hbij :
      ∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (U.card - T.card)) =
      ∑ D ∈ (S \ T).powerset, ((-1 : R) ^ D.card) := by
    refine Finset.sum_bij (fun U _ => U \ T) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_powerset]
      exact Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1)
        Finset.Subset.rfl
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1 : T ⊆ U₁ := (Finset.mem_filter.mp hU₁).2
      have h2 : T ⊆ U₂ := (Finset.mem_filter.mp hU₂).2
      rw [← Finset.sdiff_union_of_subset h1, ← Finset.sdiff_union_of_subset h2, heq]
    · intro D hD
      have hDST : D ⊆ S \ T := Finset.mem_powerset.mp hD
      have hdisj : Disjoint D T := Finset.disjoint_of_subset_left hDST disjoint_sdiff_self_left
      refine ⟨D ∪ T, ?_, Finset.union_sdiff_cancel_right hdisj⟩
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset (hDST.trans Finset.sdiff_subset) hTS, Finset.subset_union_right⟩
    · intro U hU
      have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
      rw [Finset.card_sdiff_of_subset hTU]
  rw [hbij, sum_powerset_neg_one_pow_card]
  have hiff : S \ T = ∅ ↔ T = S := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ⟨fun h => Finset.Subset.antisymm hTS h, fun h => h ▸ Finset.Subset.rfl⟩
  by_cases h : T = S
  · simp [h]
  · simp [h, mt hiff.mp h]

/-- Alternating sum with upper index `(-1)^{|S| - |U|}` over `T ⊆ U ⊆ S`:
`1` if `T = S`, else `0`. -/
theorem sum_intermediate_neg_one_pow_top [DecidableEq N] {T S : Finset N} (hTS : T ⊆ S) :
    ∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (S.card - U.card)) =
      if T = S then 1 else 0 := by
  have hbij :
      ∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (S.card - U.card)) =
      ∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (U.card - T.card)) := by
    refine Finset.sum_bij (fun U _ => (S \ U) ∪ T) ?_ ?_ ?_ ?_
    · intro U hU
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.union_subset Finset.sdiff_subset hTS, Finset.subset_union_right⟩
    · intro U₁ hU₁ U₂ hU₂ heq
      have h1S : U₁ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₁).1
      have h1T : T ⊆ U₁ := (Finset.mem_filter.mp hU₁).2
      have h2S : U₂ ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU₂).1
      have h2T : T ⊆ U₂ := (Finset.mem_filter.mp hU₂).2
      ext x
      have hx := Finset.ext_iff.mp heq x
      simp only [Finset.mem_union, Finset.mem_sdiff] at hx
      by_cases hxT : x ∈ T
      · exact ⟨fun _ => h2T hxT, fun _ => h1T hxT⟩
      · by_cases hxS : x ∈ S
        · simp [hxT, hxS] at hx; tauto
        · exact ⟨fun h => absurd (h1S h) hxS, fun h => absurd (h2S h) hxS⟩
    · intro V hV
      have hVS : V ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hV).1
      have hTV : T ⊆ V := (Finset.mem_filter.mp hV).2
      refine ⟨(S \ V) ∪ T, ?_, ?_⟩
      · rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.union_subset Finset.sdiff_subset hTS, Finset.subset_union_right⟩
      · ext x
        simp only [Finset.mem_union, Finset.mem_sdiff]
        by_cases hxT : x ∈ T
        · simp [hxT, hTV hxT]
        · by_cases hxS : x ∈ S
          · simp [hxT, hxS]
          · simp [hxT, hxS, mt (fun h => hVS h) hxS]
    · intro U hU
      have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
      have hTU : T ⊆ U := (Finset.mem_filter.mp hU).2
      have hdisj : Disjoint (S \ U) T :=
        Finset.disjoint_of_subset_right hTU disjoint_sdiff_self_left
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_sdiff_of_subset hUS]
      have : (S.card - U.card + T.card) - T.card = S.card - U.card := by omega
      rw [this]
  rw [hbij, sum_intermediate_neg_one_pow hTS]

/-- **Harsanyi Dividend (Möbius Inverse)** of a coalition value function `v : Finset N → R`:
`d_v(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} v(T)`. -/
def harsanyiDividend (v : Finset N → R) (S : Finset N) : R :=
  ∑ T ∈ S.powerset, ((-1 : R) ^ (S.card - T.card)) * v T

@[simp]
theorem harsanyiDividend_empty (v : Finset N → R) :
    harsanyiDividend v ∅ = v ∅ := by
  simp [harsanyiDividend]

/-- **Subset Möbius Inversion (Forward)**: `∑_{R ⊆ S} harsanyiDividend v R = v S`. -/
theorem sum_powerset_harsanyiDividend (v : Finset N → R) (S : Finset N) :
    ∑ U ∈ S.powerset, harsanyiDividend v U = v S := by
  classical
  unfold harsanyiDividend
  have hswap :
      ∑ U ∈ S.powerset, ∑ T ∈ U.powerset, ((-1 : R) ^ (U.card - T.card)) * v T =
      ∑ T ∈ S.powerset, (∑ U ∈ S.powerset.filter (fun U => T ⊆ U),
        ((-1 : R) ^ (U.card - T.card))) * v T := by
    have h1 : ∀ U ∈ S.powerset,
        ∑ T ∈ U.powerset, ((-1 : R) ^ (U.card - T.card)) * v T =
        ∑ T ∈ S.powerset, if T ⊆ U then ((-1 : R) ^ (U.card - T.card)) * v T else 0 := by
      intro U hU
      rw [← Finset.sum_filter]
      have hset : S.powerset.filter (fun T => T ⊆ U) = U.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩⟩
      rw [hset]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ T ∈ S.powerset,
      (∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (U.card - T.card))) * v T =
      if T = S then v S else 0 := by
    intro T hT
    rw [sum_intermediate_neg_one_pow (Finset.mem_powerset.mp hT)]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- **Subset Möbius Inversion (Backward)**:
If `v S = ∑_{U ⊆ S} f U` for all `S`, then `harsanyiDividend v S = f S`! -/
theorem harsanyiDividend_of_sum_powerset (f : Finset N → R) (S : Finset N) :
    harsanyiDividend (fun U => ∑ T ∈ U.powerset, f T) S = f S := by
  classical
  unfold harsanyiDividend
  have hswap :
      ∑ U ∈ S.powerset, ((-1 : R) ^ (S.card - U.card)) * ∑ T ∈ U.powerset, f T =
      ∑ T ∈ S.powerset, (∑ U ∈ S.powerset.filter (fun U => T ⊆ U),
        ((-1 : R) ^ (S.card - U.card))) * f T := by
    have h1 : ∀ U ∈ S.powerset,
        ((-1 : R) ^ (S.card - U.card)) * ∑ T ∈ U.powerset, f T =
        ∑ T ∈ S.powerset, if T ⊆ U then ((-1 : R) ^ (S.card - U.card)) * f T else 0 := by
      intro U hU
      rw [Finset.mul_sum, ← Finset.sum_filter]
      have hset : S.powerset.filter (fun T => T ⊆ U) = U.powerset := by
        ext T
        simp only [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨fun h => h.2, fun h => ⟨h.trans (Finset.mem_powerset.mp hU), h⟩⟩
      rw [hset]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [Finset.sum_mul, Finset.sum_filter]
  rw [hswap]
  have hterm : ∀ T ∈ S.powerset,
      (∑ U ∈ S.powerset.filter (fun U => T ⊆ U), ((-1 : R) ^ (S.card - U.card))) * f T =
      if T = S then f S else 0 := by
    intro T hT
    rw [sum_intermediate_neg_one_pow_top (Finset.mem_powerset.mp hT)]
    split_ifs with h
    · subst h; simp
    · simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp

/-- **Member-Restricted Möbius Inversion (Forward — Diffractor Post 2, Lemma 1)**:
For `i ∈ S`, if `w U = ∑_{i ∈ T ⊆ U} (-1)^{|U| - |T|} g T`, then `∑_{i ∈ U ⊆ S} w U = g S`! -/
theorem sum_member_mobius_forward [DecidableEq N] (g : Finset N → R) {S : Finset N} {i : N}
    (hi : i ∈ S) :
    ∑ U ∈ S.powerset.filter (fun U => i ∈ U),
      (∑ T ∈ U.powerset.filter (fun T => i ∈ T), ((-1 : R) ^ (U.card - T.card)) * g T) = g S := by
  let g' : Finset N → R := fun T => if i ∈ T then g T else 0
  have heq : ∀ U ∈ S.powerset.filter (fun U => i ∈ U),
      ∑ T ∈ U.powerset.filter (fun T => i ∈ T), ((-1 : R) ^ (U.card - T.card)) * g T =
        harsanyiDividend g' U := by
    intro U _
    unfold harsanyiDividend
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp [g']; split_ifs <;> simp
  have hzero : ∀ U ∈ S.powerset, i ∉ U → harsanyiDividend g' U = 0 := by
    intro U _ hiU
    unfold harsanyiDividend
    refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => hiU (Finset.mem_powerset.mp hT h)
    simp [g', hiT]
  rw [Finset.sum_congr rfl heq]
  have hfull : ∑ U ∈ S.powerset.filter (fun U => i ∈ U), harsanyiDividend g' U =
      ∑ U ∈ S.powerset, harsanyiDividend g' U := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U hU => ?_
    split_ifs with h
    · rfl
    · exact (hzero U hU h).symm
  rw [hfull, sum_powerset_harsanyiDividend]
  simp [g', hi]

/-- **Member-Restricted Möbius Inversion (Backward)**:
For `i ∈ S`, if `g U = ∑_{i ∈ T ⊆ U} w T` for all `U ⊆ S` containing `i`, then
`∑_{i ∈ U ⊆ S} (-1)^{|S| - |U|} g U = w S`! -/
theorem sum_member_mobius_backward [DecidableEq N] (w : Finset N → R) {S : Finset N} {i : N}
    (hi : i ∈ S) :
    ∑ U ∈ S.powerset.filter (fun U => i ∈ U),
      ((-1 : R) ^ (S.card - U.card)) *
        (∑ T ∈ U.powerset.filter (fun T => i ∈ T), w T) = w S := by
  let w' : Finset N → R := fun T => if i ∈ T then w T else 0
  have hinner : ∀ U : Finset N,
      ∑ T ∈ U.powerset.filter (fun T => i ∈ T), w T = ∑ T ∈ U.powerset, w' T := by
    intro U
    rw [Finset.sum_filter]
  have hzero : ∀ U ∈ S.powerset, i ∉ U → ∑ T ∈ U.powerset, w' T = 0 := by
    intro U _ hiU
    refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => hiU (Finset.mem_powerset.mp hT h)
    simp [w', hiT]
  have hfull :
      ∑ U ∈ S.powerset.filter (fun U => i ∈ U),
        ((-1 : R) ^ (S.card - U.card)) * (∑ T ∈ U.powerset.filter (fun T => i ∈ T), w T) =
      harsanyiDividend (fun U => ∑ T ∈ U.powerset, w' T) S := by
    unfold harsanyiDividend
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U hU => ?_
    dsimp only
    split_ifs with h
    · rw [hinner U]
    · rw [hzero U hU h, mul_zero]
  rw [hfull, harsanyiDividend_of_sum_powerset]
  simp [w', hi]

end Mobius

/-! ### §2 Shapley Value, Axioms, Uniqueness, & Coalition-Difference Form (Post 1) -/

section ShapleyValue

variable [DecidableEq N]

/-- Combinatorial Shapley weight `(n - k - 1)! * k! / n!` over a characteristic-0 field `R`. -/
def shapleyWeight (n k : ℕ) : R :=
  (((n - k - 1).factorial * k.factorial : ℕ) : R) / ((n.factorial : ℕ) : R)

/-- **Shapley Value** of player `i` in grand coalition `S` for TU coalition value function
`v : Finset N → R`:
`φ_S(v, i) = ∑_{T ⊆ S \ {i}} ((|S| - |T| - 1)! |T|! / |S|!) * (v(T ∪ {i}) - v(T))`. -/
def shapleyVal (v : Finset N → R) (S : Finset N) (i : N) : R :=
  ∑ T ∈ (S.erase i).powerset,
    shapleyWeight (R := R) S.card T.card * (v (insert i T) - v T)

/-- **Axiom 1 — Linearity** of the Shapley value (`φ(a·v + b·w) = a·φ(v) + b·φ(w)`). -/
theorem shapleyVal_linear (a b : R) (v w : Finset N → R) (S : Finset N) (i : N) :
    shapleyVal (fun T => a * v T + b * w T) S i =
      a * shapleyVal v S i + b * shapleyVal w S i := by
  unfold shapleyVal
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun T _ => by ring

/-- **Axiom 2 — Null Player**: If player `i` adds `0` marginal value to every coalition
`T ⊆ S \ {i}`, then `shapleyVal v S i = 0`. -/
theorem shapleyVal_nullPlayer (v : Finset N → R) (S : Finset N) (i : N)
    (hnull : ∀ T ⊆ S.erase i, v (insert i T) = v T) :
    shapleyVal v S i = 0 := by
  unfold shapleyVal
  refine Finset.sum_eq_zero fun T hT => ?_
  rw [hnull T (Finset.mem_powerset.mp hT), sub_self, mul_zero]

/-- **Axiom 3 — Symmetry**: If two players `i, j ∈ S` have identical marginal contributions to
every coalition `T ⊆ S \ {i, j}`, then `shapleyVal v S i = shapleyVal v S j`. -/
theorem shapleyVal_symmetric (v : Finset N → R) (S : Finset N) {i j : N}
    (hi : i ∈ S) (hj : j ∈ S)
    (hsym : ∀ T ⊆ (S.erase i).erase j, v (insert i T) = v (insert j T)) :
    shapleyVal v S i = shapleyVal v S j := by
  by_cases hij : i = j
  · subst hij; rfl
  unfold shapleyVal
  -- Swap `i` and `j` inside subsets `T ⊆ S \ {i}` via `Equiv.swap i j`
  let swap : Finset N → Finset N := fun T => T.map (Equiv.swap i j).toEmbedding
  have hswap_card : ∀ T, (swap T).card = T.card := fun T => Finset.card_map _
  refine Finset.sum_bij (fun T _ => swap T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [Finset.mem_powerset]
    intro x hx
    rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
    have hyS : y ∈ S.erase i := Finset.mem_powerset.mp hT hy
    have hy_ne_i : y ≠ i := (Finset.mem_erase.mp hyS).1
    have hy_in_S : y ∈ S := (Finset.mem_erase.mp hyS).2
    rw [Finset.mem_erase]
    constructor
    · intro h
      have hy : y = i := by
        have := congrArg (Equiv.swap i j) h
        simpa [Equiv.swap_apply_right] using this
      exact hy_ne_i hy
    · by_cases hyj : y = j
      · subst hyj; simp [Equiv.swap_apply_right, hi]
      · simp [Equiv.swap_apply_of_ne_of_ne hy_ne_i hyj, hy_in_S]
  · intro T₁ _ T₂ _ heq
    ext x
    have h1 := Finset.ext_iff.mp heq (Equiv.swap i j x)
    simp only [swap, Finset.mem_map, Equiv.coe_toEmbedding] at h1
    constructor
    · intro hx
      obtain ⟨y, hy, hyx⟩ := h1.mp ⟨x, hx, rfl⟩
      have : y = x := (Equiv.swap i j).injective hyx
      exact this ▸ hy
    · intro hx
      obtain ⟨y, hy, hyx⟩ := h1.mpr ⟨x, hx, rfl⟩
      have : y = x := (Equiv.swap i j).injective hyx
      exact this ▸ hy
  · intro U hU
    refine ⟨swap U, ?_, ?_⟩
    · rw [Finset.mem_powerset]
      intro x hx
      rcases Finset.mem_map.mp hx with ⟨y, hy, rfl⟩
      have hyS : y ∈ S.erase j := Finset.mem_powerset.mp hU hy
      have hy_ne_j : y ≠ j := (Finset.mem_erase.mp hyS).1
      have hy_in_S : y ∈ S := (Finset.mem_erase.mp hyS).2
      rw [Finset.mem_erase]
      constructor
      · intro h
        have hy : y = j := by
          have := congrArg (Equiv.swap i j) h
          simpa [Equiv.swap_apply_left] using this
        exact hy_ne_j hy
      · by_cases hyi : y = i
        · subst hyi; simp [Equiv.swap_apply_left, hj]
        · simp [Equiv.swap_apply_of_ne_of_ne hyi hy_ne_j, hy_in_S]
    · ext x
      simp only [swap, Finset.mem_map, Equiv.coe_toEmbedding]
      constructor
      · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
        simpa using hz
      · intro hx
        exact ⟨Equiv.swap i j x, ⟨x, hx, rfl⟩, by simp⟩
  · intro T hT
    rw [hswap_card T]
    congr 1
    have hTS : T ⊆ S.erase i := Finset.mem_powerset.mp hT
    have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTS h)).1 rfl
    by_cases hjT : j ∈ T
    · -- `j ∈ T`: `swap T = insert i (T.erase j)`, and `insert i T = insert j (swap T)`!
      have hU_sub : T.erase j ⊆ (S.erase i).erase j := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨(Finset.mem_erase.mp hx).1, hTS (Finset.mem_of_mem_erase hx)⟩
      have hswap_eq : swap T = insert i (T.erase j) := by
        ext x
        simp only [swap, Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_insert,
          Finset.mem_erase]
        constructor
        · rintro ⟨y, hy, rfl⟩
          by_cases hyj : y = j
          · left; subst hyj; simp
          · right
            have hyi : y ≠ i := fun h => hiT (h ▸ hy)
            rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]
            exact ⟨hyj, hy⟩
        · rintro (rfl | ⟨hxj, hxT⟩)
          · exact ⟨j, hjT, by simp⟩
          · have hxi : x ≠ i := fun h => hiT (h ▸ hxT)
            exact ⟨x, hxT, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
      have hins_eq : insert i T = insert j (swap T) := by
        rw [hswap_eq, Finset.insert_comm, Finset.insert_erase hjT]
      have hT_eq : T = insert j (T.erase j) := (Finset.insert_erase hjT).symm
      rw [hins_eq, hswap_eq, hsym (T.erase j) hU_sub, ← hT_eq]
    · -- `j ∉ T`: `swap T = T`!
      have hswap_eq : swap T = T := by
        ext x
        simp only [swap, Finset.mem_map, Equiv.coe_toEmbedding]
        constructor
        · rintro ⟨y, hy, rfl⟩
          have hyi : y ≠ i := fun h => hiT (h ▸ hy)
          have hyj : y ≠ j := fun h => hjT (h ▸ hy)
          rwa [Equiv.swap_apply_of_ne_of_ne hyi hyj]
        · intro hx
          have hxi : x ≠ i := fun h => hiT (h ▸ hx)
          have hxj : x ≠ j := fun h => hjT (h ▸ hx)
          exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
      have hT_sub : T ⊆ (S.erase i).erase j := by
        intro x hx
        rw [Finset.mem_erase]
        exact ⟨fun h => hjT (h ▸ hx), hTS hx⟩
      rw [hswap_eq, hsym T hT_sub]

/-- **Axiom 4 — Efficiency**: For any nonempty coalition `S`, the Shapley values sum to
`v S - v ∅`! (Proved directly by grouping `v U` coefficients: for every proper nonempty `U ⊂ S`,
the `+` and `-` weights cancel identically!) -/
theorem shapleyVal_efficiency [CharZero R] (v : Finset N → R) {S : Finset N} (hS : S.Nonempty) :
    ∑ i ∈ S, shapleyVal v S i = v S - v ∅ := by
  have hn_pos : 0 < S.card := Finset.card_pos.mpr hS
  have hn_fac_ne : ((S.card.factorial : ℕ) : R) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero S.card
  -- Split into the `+ v(insert i T)` double sum and the `- v(T)` double sum
  have hsplit :
      ∑ i ∈ S, shapleyVal v S i =
        (∑ i ∈ S, ∑ T ∈ (S.erase i).powerset,
          shapleyWeight (R := R) S.card T.card * v (insert i T)) -
        (∑ i ∈ S, ∑ T ∈ (S.erase i).powerset,
          shapleyWeight (R := R) S.card T.card * v T) := by
    unfold shapleyVal
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun T _ => by ring
  -- Reindex the `+` sum by `U = insert i T` (so `i ∈ U ⊆ S`, `|T| = |U| - 1`)
  have hpos_sum :
      ∑ i ∈ S, ∑ T ∈ (S.erase i).powerset,
        shapleyWeight (R := R) S.card T.card * v (insert i T) =
      ∑ U ∈ S.powerset,
        ((U.card : R) * shapleyWeight (R := R) S.card (U.card - 1)) * v U := by
    have hinner : ∀ i ∈ S,
        ∑ T ∈ (S.erase i).powerset,
          shapleyWeight (R := R) S.card T.card * v (insert i T) =
        ∑ U ∈ S.powerset,
          if i ∈ U then shapleyWeight (R := R) S.card (U.card - 1) * v U else 0 := by
      intro i hi
      rw [← Finset.sum_filter]
      refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
      · intro T hT
        rw [Finset.mem_filter, Finset.mem_powerset]
        exact ⟨Finset.insert_subset hi
          ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset i S)),
          Finset.mem_insert_self i T⟩
      · intro T₁ hT₁ T₂ hT₂ heq
        have hi₁ : i ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
        have hi₂ : i ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
        have := congrArg (fun X => X.erase i) heq
        simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using this
      · intro U hU
        have hUS : U ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hU).1
        have hiU : i ∈ U := (Finset.mem_filter.mp hU).2
        refine ⟨U.erase i, ?_, Finset.insert_erase hiU⟩
        rw [Finset.mem_powerset]
        exact Finset.erase_subset_erase i hUS
      · intro T hT
        have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
        rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_cancel]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [← Finset.sum_filter]
    have hfilt : S.filter (fun i => i ∈ U) = U := by
      ext i
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hU h, h⟩⟩
    rw [hfilt, Finset.sum_const, nsmul_eq_mul, mul_assoc]
  -- Reindex the `-` sum by `U = T` (so `i ∈ S \ U`)
  have hneg_sum :
      ∑ i ∈ S, ∑ T ∈ (S.erase i).powerset,
        shapleyWeight (R := R) S.card T.card * v T =
      ∑ U ∈ S.powerset,
        (((S.card - U.card : ℕ) : R) * shapleyWeight (R := R) S.card U.card) * v U := by
    have hinner : ∀ i ∈ S,
        ∑ T ∈ (S.erase i).powerset, shapleyWeight (R := R) S.card T.card * v T =
        ∑ U ∈ S.powerset,
          if i ∉ U then shapleyWeight (R := R) S.card U.card * v U else 0 := by
      intro i _
      rw [← Finset.sum_filter]
      have hset : S.powerset.filter (fun U => i ∉ U) = (S.erase i).powerset := by
        ext U
        simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_erase]
      rw [hset]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun U hU => ?_
    rw [← Finset.sum_filter]
    have hfilt : S.filter (fun i => i ∉ U) = S \ U := by
      ext i; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hU),
      nsmul_eq_mul, mul_assoc]
  rw [hsplit, hpos_sum, hneg_sum, ← Finset.sum_sub_distrib]
  -- Evaluate the net coefficient of `v U` for every `U ⊆ S`!
  have hcoeff : ∀ U ∈ S.powerset,
      ((U.card : R) * shapleyWeight (R := R) S.card (U.card - 1)) * v U -
        (((S.card - U.card : ℕ) : R) * shapleyWeight (R := R) S.card U.card) * v U =
      (if U = S then v S else 0) - (if U = ∅ then v ∅ else 0) := by
    intro U hU
    have hUS : U ⊆ S := Finset.mem_powerset.mp hU
    have hle : U.card ≤ S.card := Finset.card_le_card hUS
    by_cases hU0 : U = ∅
    · subst hU0
      have hneS : (∅ : Finset N) ≠ S := hS.ne_empty.symm
      simp only [Finset.card_empty, Nat.cast_zero, zero_mul, Nat.sub_zero, hneS, ↓reduceIte,
        zero_sub]
      unfold shapleyWeight
      have hfac : S.card * (S.card - 1).factorial = S.card.factorial :=
        Nat.mul_factorial_pred hn_pos.ne'
      have hnum : ((S.card : R) * (((S.card - 1).factorial * 1 : ℕ) : R)) /
          ((S.card.factorial : ℕ) : R) = 1 := by
        rw [div_eq_iff hn_fac_ne, one_mul]
        norm_cast
        simpa using hfac
      simp only [Nat.sub_zero, Nat.factorial_zero]
      rw [← mul_div_assoc, hnum, one_mul]
    · by_cases hUS_eq : U = S
      · subst U
        simp only [Nat.sub_self, Nat.cast_zero, zero_mul, sub_zero, hU0, ↓reduceIte]
        unfold shapleyWeight
        have h1 : S.card - (S.card - 1) - 1 = 0 := by omega
        rw [h1, Nat.factorial_zero, one_mul]
        have hfac : S.card * (S.card - 1).factorial = S.card.factorial :=
          Nat.mul_factorial_pred hn_pos.ne'
        have hnum : ((S.card : R) * (((S.card - 1).factorial : ℕ) : R)) /
            ((S.card.factorial : ℕ) : R) = 1 := by
          rw [div_eq_iff hn_fac_ne, one_mul]
          exact_mod_cast hfac
        rw [← mul_div_assoc, hnum, one_mul]
      · have hU_pos : 0 < U.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hU0)
        have hU_lt : U.card < S.card := lt_of_le_of_ne hle fun hcard =>
          hUS_eq (Finset.eq_of_subset_of_card_le hUS hcard.ge)
        simp only [hUS_eq, hU0, ↓reduceIte, sub_zero]
        unfold shapleyWeight
        have hsub1 : S.card - (U.card - 1) - 1 = S.card - U.card := by omega
        rw [hsub1]
        have hfac1 : U.card * (U.card - 1).factorial = U.card.factorial :=
          Nat.mul_factorial_pred hU_pos.ne'
        have hfac2 : (S.card - U.card) * (S.card - U.card - 1).factorial =
            (S.card - U.card).factorial := Nat.mul_factorial_pred (by omega)
        have hEq : (U.card : R) *
            ((((S.card - U.card).factorial * (U.card - 1).factorial : ℕ) : R) /
              ((S.card.factorial : ℕ) : R)) =
          (((S.card - U.card : ℕ) : R)) *
            ((((S.card - U.card - 1).factorial * U.card.factorial : ℕ) : R) /
              ((S.card.factorial : ℕ) : R)) := by
          rw [← mul_div_assoc, ← mul_div_assoc]
          congr 1
          norm_cast
          calc U.card * ((S.card - U.card).factorial * (U.card - 1).factorial)
              = (S.card - U.card).factorial * (U.card * (U.card - 1).factorial) := by ring
            _ = (S.card - U.card).factorial * U.card.factorial := by rw [hfac1]
            _ = ((S.card - U.card) * (S.card - U.card - 1).factorial) * U.card.factorial := by
                rw [hfac2]
            _ = (S.card - U.card) * ((S.card - U.card - 1).factorial * U.card.factorial) := by ring
        rw [hEq, sub_self]
  rw [Finset.sum_congr rfl hcoeff, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
  simp

/-- Unanimity game `u_R(T) = 1` if `R ⊆ T`, else `0`. -/
def unanimityGame (A : Finset N) (T : Finset N) : R :=
  if A ⊆ T then 1 else 0

/-- Any functional satisfying Null Player, Symmetry, and Efficiency evaluates the unanimity game
`u_A` (`A ⊆ S`, `A.Nonempty`) to `1 / |A|` on `i ∈ A` and `0` on `i ∉ A`! -/
theorem value_on_unanimity [CharZero R] (ψ : (Finset N → R) → Finset N → N → R)
    (hnull : ∀ v S i, (∀ T ⊆ S.erase i, v (insert i T) = v T) → ψ v S i = 0)
    (hsym : ∀ v S i j, i ∈ S → j ∈ S →
      (∀ T ⊆ (S.erase i).erase j, v (insert i T) = v (insert j T)) → ψ v S i = ψ v S j)
    (heff : ∀ v S, S.Nonempty → ∑ i ∈ S, ψ v S i = v S - v ∅)
    {S A : Finset N} (hAS : A ⊆ S) (hA : A.Nonempty) (i : N) (hiS : i ∈ S) :
    ψ (unanimityGame A) S i = if i ∈ A then 1 / (A.card : R) else 0 := by
  have hzero_out : ∀ k ∈ S, k ∉ A → ψ (unanimityGame A) S k = 0 := by
    intro k _ hkA
    refine hnull (unanimityGame A) S k fun T _ => ?_
    unfold unanimityGame
    have hiff : A ⊆ insert k T ↔ A ⊆ T := by
      constructor
      · intro h x hx
        rcases Finset.mem_insert.mp (h hx) with rfl | hxT
        · exact absurd hx hkA
        · exact hxT
      · exact fun h => h.trans (Finset.subset_insert k T)
    by_cases h : A ⊆ T
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  by_cases hiA : i ∈ A
  · rw [ite_eq_left_iff.mpr (fun h => absurd hiA h)]
    have hsym_in : ∀ j ∈ A, ψ (unanimityGame A) S j = ψ (unanimityGame A) S i := by
      intro j hjA
      refine hsym (unanimityGame A) S j i (hAS hjA) hiS fun T hT => ?_
      unfold unanimityGame
      have hnot_i : i ∉ T := fun h => (Finset.mem_erase.mp (hT h)).1 rfl
      have hnot_j : j ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hT h))).1 rfl
      by_cases hji : j = i
      · subst hji; rfl
      · have h1 : ¬ A ⊆ insert j T := fun h => by
          rcases Finset.mem_insert.mp (h hiA) with heq | hxT
          · exact hji heq.symm
          · exact hnot_i hxT
        have h2 : ¬ A ⊆ insert i T := fun h => by
          rcases Finset.mem_insert.mp (h hjA) with heq | hxT
          · exact hji heq
          · exact hnot_j hxT
        simp [h1, h2]
    have hS_ne : S.Nonempty := hA.mono hAS
    have hsum := heff (unanimityGame A) S hS_ne
    have hvS : unanimityGame (R := R) A S = 1 :=
      ite_eq_left_iff.mpr (fun h => absurd hAS h)
    have hv0 : unanimityGame (R := R) A ∅ = 0 :=
      ite_eq_right_iff.mpr (fun h => absurd (Finset.subset_empty.mp h) hA.ne_empty)
    rw [hvS, hv0, sub_zero] at hsum
    have hsum_A : ∑ k ∈ S, ψ (unanimityGame A) S k = ∑ k ∈ A, ψ (unanimityGame A) S k := by
      symm
      exact Finset.sum_subset hAS fun k hkS hkA => hzero_out k hkS hkA
    rw [hsum_A, Finset.sum_congr rfl hsym_in, Finset.sum_const, nsmul_eq_mul] at hsum
    have hAne : (A.card : R) ≠ 0 := by exact_mod_cast (Finset.card_pos.mpr hA).ne'
    rw [eq_div_iff hAne, mul_comm]
    exact hsum
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hiA)]
    exact hzero_out i hiS hiA

/-- **Harsanyi Dividend Representation of the Shapley Value (Harsanyi 1959)**:
For any TU game `v` with `v ∅ = 0` and any `i ∈ S`, the Shapley value equals the sum of equal
shares of Harsanyi dividends across all coalitions `R ⊆ S` containing `i`:
`shapleyVal v S i = ∑_{R ⊆ S, i ∈ R} harsanyiDividend v R / |R|`! -/
theorem shapleyVal_eq_sum_dividends [CharZero R] (v : Finset N → R) (hv0 : v ∅ = 0)
    {S : Finset N} {i : N} (hiS : i ∈ S) :
    shapleyVal v S i =
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A), harsanyiDividend v A / (A.card : R) := by
  -- Express `v` on subsets of `S` in the unanimity basis `∑_{A ⊆ S} d_v(A) * u_A`
  have hdecomp : ∀ T ⊆ S,
      v T = ∑ A ∈ S.powerset, harsanyiDividend v A * unanimityGame A T := by
    intro T hTS
    rw [← sum_powerset_harsanyiDividend v T]
    have hfilt : S.powerset.filter (fun A => A ⊆ T) = T.powerset := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hTS, h⟩⟩
    symm
    calc ∑ A ∈ S.powerset, harsanyiDividend v A * unanimityGame A T
        = ∑ A ∈ S.powerset, if A ⊆ T then harsanyiDividend v A else 0 := by
          refine Finset.sum_congr rfl fun A _ => by unfold unanimityGame; split_ifs <;> simp
      _ = ∑ A ∈ S.powerset.filter (fun A => A ⊆ T), harsanyiDividend v A :=
          (Finset.sum_filter _ _).symm
      _ = ∑ A ∈ T.powerset, harsanyiDividend v A := by rw [hfilt]
  -- `shapleyVal` depends only on `v` restricted to subsets of `S`
  have hcongr : shapleyVal v S i =
      shapleyVal (fun T => ∑ A ∈ S.powerset, harsanyiDividend v A * unanimityGame A T) S i := by
    unfold shapleyVal
    refine Finset.sum_congr rfl fun T hT => ?_
    have hTS : T ⊆ S := (Finset.mem_powerset.mp hT).trans (Finset.erase_subset i S)
    rw [hdecomp (insert i T) (Finset.insert_subset hiS hTS), hdecomp T hTS]
  -- Linearity over `Finset` sums
  have hlin_finset : ∀ (ℱ : Finset (Finset N)),
      shapleyVal (fun T => ∑ A ∈ ℱ, harsanyiDividend v A * unanimityGame A T) S i =
        ∑ A ∈ ℱ, harsanyiDividend v A * shapleyVal (unanimityGame A) S i := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact shapleyVal_nullPlayer (fun _ => 0) S i (fun _ _ => rfl)
    | insert A ℱ hA ih =>
      simp only [Finset.sum_insert hA]
      have hstep := shapleyVal_linear (harsanyiDividend v A) 1 (unanimityGame A)
        (fun T => ∑ B ∈ ℱ, harsanyiDividend v B * unanimityGame B T) S i
      simpa [one_mul, ih] using hstep
  rw [hcongr, hlin_finset S.powerset]
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  by_cases hA0 : A = ∅
  · subst hA0
    simp [hv0]
  · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
    have hun := value_on_unanimity (R := R) shapleyVal
      shapleyVal_nullPlayer (fun v S i j hi hj h => shapleyVal_symmetric v S hi hj h)
      (fun v S hS => shapleyVal_efficiency v hS)
      (Finset.mem_powerset.mp hA) hA_ne i hiS
    rw [hun]
    split_ifs
    · rw [mul_one_div]
    · simp

/-- **Axiomatic Uniqueness of the Shapley Value**:
Any player-valuation functional `ψ` satisfying Linearity, Null Player, Symmetry, and Efficiency
coincides with `shapleyVal` on every TU game `v` with `v ∅ = 0`! -/
theorem shapleyVal_unique [CharZero R] (ψ : (Finset N → R) → Finset N → N → R)
    (hlin : ∀ a b v w S i, ψ (fun T => a * v T + b * w T) S i = a * ψ v S i + b * ψ w S i)
    (hlocal : ∀ v w S i, (∀ T ⊆ S, v T = w T) → ψ v S i = ψ w S i)
    (hnull : ∀ v S i, (∀ T ⊆ S.erase i, v (insert i T) = v T) → ψ v S i = 0)
    (hsym : ∀ v S i j, i ∈ S → j ∈ S →
      (∀ T ⊆ (S.erase i).erase j, v (insert i T) = v (insert j T)) → ψ v S i = ψ v S j)
    (heff : ∀ v S, S.Nonempty → ∑ i ∈ S, ψ v S i = v S - v ∅)
    (v : Finset N → R) (hv0 : v ∅ = 0) {S : Finset N} {i : N} (hiS : i ∈ S) :
    ψ v S i = shapleyVal v S i := by
  rw [shapleyVal_eq_sum_dividends v hv0 hiS]
  have hdecomp : ∀ T ⊆ S,
      v T = ∑ A ∈ S.powerset, harsanyiDividend v A * unanimityGame A T := by
    intro T hTS
    rw [← sum_powerset_harsanyiDividend v T]
    have hfilt : S.powerset.filter (fun A => A ⊆ T) = T.powerset := by
      ext A; simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h => h.2, fun h => ⟨h.trans hTS, h⟩⟩
    symm
    calc ∑ A ∈ S.powerset, harsanyiDividend v A * unanimityGame A T
        = ∑ A ∈ S.powerset, if A ⊆ T then harsanyiDividend v A else 0 := by
          refine Finset.sum_congr rfl fun A _ => by unfold unanimityGame; split_ifs <;> simp
      _ = ∑ A ∈ S.powerset.filter (fun A => A ⊆ T), harsanyiDividend v A :=
          (Finset.sum_filter _ _).symm
      _ = ∑ A ∈ T.powerset, harsanyiDividend v A := by rw [hfilt]
  have hlin_finset : ∀ (ℱ : Finset (Finset N)),
      ψ (fun T => ∑ A ∈ ℱ, harsanyiDividend v A * unanimityGame A T) S i =
        ∑ A ∈ ℱ, harsanyiDividend v A * ψ (unanimityGame A) S i := by
    intro ℱ
    induction ℱ using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact hnull (fun _ => 0) S i (fun _ _ => rfl)
    | insert A ℱ hA ih =>
      simp only [Finset.sum_insert hA]
      have hstep := hlin (harsanyiDividend v A) 1 (unanimityGame A)
        (fun T => ∑ B ∈ ℱ, harsanyiDividend v B * unanimityGame B T) S i
      simpa [one_mul, ih] using hstep
  rw [hlocal v _ S i hdecomp, hlin_finset S.powerset, Finset.sum_filter]
  refine Finset.sum_congr rfl fun A hA => ?_
  by_cases hA0 : A = ∅
  · subst hA0; simp [hv0]
  · have hA_ne : A.Nonempty := Finset.nonempty_iff_ne_empty.mpr hA0
    rw [value_on_unanimity ψ hnull hsym heff (Finset.mem_powerset.mp hA) hA_ne i hiS]
    split_ifs
    · rw [mul_one_div]
    · simp

/-- **Diffractor's Coalition-Difference Form of the Shapley Value (Post 1)**:
`shapleyVal v S i = ∑_{R ⊆ S, i ∈ R} ((|S| - |R|)! (|R| - 1)! / |S|!) * (v R - v (S \ R))`! -/
theorem shapleyVal_eq_coalition_diff (v : Finset N → R) {S : Finset N} {i : N} (hiS : i ∈ S) :
    shapleyVal v S i =
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A),
        ((((S.card - A.card).factorial * (A.card - 1).factorial : ℕ) : R) /
          ((S.card.factorial : ℕ) : R)) * (v A - v (S \ A)) := by
  unfold shapleyVal
  rw [Finset.sum_congr rfl fun T _ => mul_sub _ _ _, Finset.sum_sub_distrib]
  have h1 :
      ∑ T ∈ (S.erase i).powerset, shapleyWeight (R := R) S.card T.card * v (insert i T) =
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A),
        ((((S.card - A.card).factorial * (A.card - 1).factorial : ℕ) : R) /
          ((S.card.factorial : ℕ) : R)) * v A := by
    refine Finset.sum_bij (fun T _ => insert i T) ?_ ?_ ?_ ?_
    · intro T hT
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.insert_subset hiS ((Finset.mem_powerset.mp hT).trans (Finset.erase_subset i S)),
        Finset.mem_insert_self i T⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have hi₁ : i ∉ T₁ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₁ h)).1 rfl
      have hi₂ : i ∉ T₂ := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT₂ h)).1 rfl
      have := congrArg (fun X => X.erase i) heq
      simpa [Finset.erase_insert hi₁, Finset.erase_insert hi₂] using this
    · intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
      refine ⟨A.erase i, ?_, Finset.insert_erase hiA⟩
      rw [Finset.mem_powerset]
      exact Finset.erase_subset_erase i hAS
    · intro T hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (Finset.mem_powerset.mp hT h)).1 rfl
      rw [Finset.card_insert_of_notMem hiT, Nat.add_sub_cancel]
      unfold shapleyWeight
      have hsub : S.card - T.card - 1 = S.card - (T.card + 1) := by omega
      rw [hsub]
  have h2 :
      ∑ T ∈ (S.erase i).powerset, shapleyWeight (R := R) S.card T.card * v T =
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A),
        ((((S.card - A.card).factorial * (A.card - 1).factorial : ℕ) : R) /
          ((S.card.factorial : ℕ) : R)) * v (S \ A) := by
    refine Finset.sum_bij (fun T _ => S \ T) ?_ ?_ ?_ ?_
    · intro T hT
      have hTS : T ⊆ S.erase i := Finset.mem_powerset.mp hT
      have hiT : i ∉ T := fun h => (Finset.mem_erase.mp (hTS h)).1 rfl
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.sdiff_subset, Finset.mem_sdiff.mpr ⟨hiS, hiT⟩⟩
    · intro T₁ hT₁ T₂ hT₂ heq
      have h1S : T₁ ⊆ S := (Finset.mem_powerset.mp hT₁).trans (Finset.erase_subset i S)
      have h2S : T₂ ⊆ S := (Finset.mem_powerset.mp hT₂).trans (Finset.erase_subset i S)
      rw [← Finset.sdiff_sdiff_eq_self h1S, ← Finset.sdiff_sdiff_eq_self h2S, heq]
    · intro A hA
      have hAS : A ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
      have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
      refine ⟨S \ A, ?_, Finset.sdiff_sdiff_eq_self hAS⟩
      rw [Finset.mem_powerset, Finset.subset_erase]
      exact ⟨Finset.sdiff_subset, fun h => (Finset.mem_sdiff.mp h).2 hiA⟩
    · intro T hT
      have hTS : T ⊆ S := (Finset.mem_powerset.mp hT).trans (Finset.erase_subset i S)
      have hle : T.card ≤ S.card := Finset.card_le_card hTS
      rw [Finset.sdiff_sdiff_eq_self hTS, Finset.card_sdiff_of_subset hTS]
      unfold shapleyWeight
      have hs1 : S.card - (S.card - T.card) = T.card := by omega
      rw [hs1, mul_comm (T.card.factorial)]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun A _ => by ring

end ShapleyValue

/-! ### §3 Coalition-Perfect Harsanyi ⇔ Coalition-Perfect CoCo (Post 2, Theorem 1) -/

section HarsanyiCoCoEquivalence

variable [DecidableEq N]

/-- Harsanyi's fallback / threat utility `t^S_i` for player `i` in coalition `S`
(Post 2, line 143):
`t^S_i = ∑_{i ∈ R ⊂ S} (-1)^{|S| - |R| + 1} u^R_i`. -/
def harsanyiThreat (u : Finset N → N → R) (S : Finset N) (i : N) : R :=
  ∑ A ∈ (S.powerset.filter (fun A => i ∈ A)).erase S,
    ((-1 : R) ^ (S.card - A.card + 1)) * u A i

/-- **Condition 4 of Coalition-Perfect Harsanyi Equilibrium (Post 2, line 152)**:
Within every coalition `S`, all members `i, j ∈ S` receive equal virtual-currency surplus
above their Harsanyi threat point: `a i * (u S i - t S i) = a j * (u S j - t S j)`. -/
def IsHarsanyiSplit (a : N → R) (u : Finset N → N → R) : Prop :=
  ∀ S : Finset N, ∀ i ∈ S, ∀ j ∈ S,
    a i * (u S i - harsanyiThreat u S i) = a j * (u S j - harsanyiThreat u S j)

/-- **Condition 4 of Coalition-Perfect CoCo Equilibrium (Post 2, line 107)**:
Within every coalition `S`, every member `i ∈ S` receives their coalition-difference CoCo /
Shapley value denominated in virtual prices `a`:
`a i * u S i = ∑_{i ∈ A ⊆ S} ((|S| - |A|)! (|A| - 1)! / |S|!) * (Z A - Z (S \ A))`,
where `Z A := ∑_{j ∈ A} a j * u A j`. -/
def IsCoCoSplit (a : N → R) (u : Finset N → N → R) : Prop :=
  let Z : Finset N → R := fun A => ∑ j ∈ A, a j * u A j
  ∀ S : Finset N, ∀ i ∈ S,
    a i * u S i =
      ∑ A ∈ S.powerset.filter (fun A => i ∈ A),
        ((((S.card - A.card).factorial * (A.card - 1).factorial : ℕ) : R) /
          ((S.card.factorial : ℕ) : R)) * (Z A - Z (S \ A))

/-- **Post 2, Theorem 1 — Coalition-Perfect Harsanyi Equilibrium ⇔ Coalition-Perfect CoCo
Equilibrium**:
Proved completely algebraically (zero Wolfram Alpha!) via Harsanyi Dividends and Möbius
inversion: both conditions are equivalent to `a i * (u S i - t S i) = harsanyiDividend Z S / |S|`
for every `S` and `i ∈ S`! -/
theorem harsanyiSplit_iff_cocoSplit [CharZero R] (a : N → R) (u : Finset N → N → R) :
    IsHarsanyiSplit a u ↔ IsCoCoSplit a u := by
  let x : Finset N → N → R := fun S i => a i * u S i
  let Z : Finset N → R := fun A => ∑ j ∈ A, x A j
  have hZ0 : Z ∅ = 0 := by simp [Z]
  -- Define player `i`'s virtual-currency dividend `w S i := ∑_{i ∈ A ⊆ S} (-1)^{|S| - |A|} x A i`
  let w : Finset N → N → R := fun S i =>
    ∑ A ∈ S.powerset.filter (fun A => i ∈ A), ((-1 : R) ^ (S.card - A.card)) * x A i
  -- Key identity 1: `a i * (u S i - harsanyiThreat u S i) = w S i` for all `i ∈ S`!
  have hw_eq : ∀ S : Finset N, ∀ i ∈ S,
      a i * (u S i - harsanyiThreat u S i) = w S i := by
    intro S i hiS
    have hS_mem : S ∈ S.powerset.filter (fun A => i ∈ A) := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨Finset.Subset.rfl, hiS⟩
    dsimp [w]
    rw [← Finset.add_sum_erase _ _ hS_mem, Nat.sub_self, pow_zero, one_mul]
    unfold harsanyiThreat
    rw [mul_sub, Finset.mul_sum, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [pow_succ]
    dsimp [x]
    ring
  -- Key identity 2: `x S i = ∑_{i ∈ A ⊆ S} w A i` (by member-restricted Möbius inversion!)
  have hx_eq : ∀ S : Finset N, ∀ i ∈ S,
      x S i = ∑ A ∈ S.powerset.filter (fun A => i ∈ A), w A i := fun S i hiS =>
    (sum_member_mobius_forward (fun A => x A i) hiS).symm
  -- Key identity 3: `∑_{i ∈ A} w A i = harsanyiDividend Z A` for every `A`!
  have hsum_w : ∀ A : Finset N, ∑ i ∈ A, w A i = harsanyiDividend Z A := by
    intro A
    -- First show `Z S = ∑_{B ⊆ S} (∑_{i ∈ B} w B i)` for every `S`
    have hZ_sum : ∀ S : Finset N, Z S = ∑ B ∈ S.powerset, ∑ i ∈ B, w B i := by
      intro S
      dsimp [Z]
      have h1 : ∀ i ∈ S, x S i = ∑ B ∈ S.powerset, if i ∈ B then w B i else 0 := by
        intro i hiS
        rw [hx_eq S i hiS, Finset.sum_filter]
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun B hB => ?_
      rw [← Finset.sum_filter]
      have hfilt : S.filter (fun i => i ∈ B) = B := by
        ext i; simp only [Finset.mem_filter]
        exact ⟨fun h => h.2, fun h => ⟨Finset.mem_powerset.mp hB h, h⟩⟩
      rw [hfilt]
    have hZ_fun : Z = fun S => ∑ B ∈ S.powerset, ∑ i ∈ B, w B i := funext hZ_sum
    rw [hZ_fun, harsanyiDividend_of_sum_powerset]
  -- Now prove both directions in ~10 lines each!
  constructor
  · -- `Harsanyi → CoCo`
    intro hHar S i hiS
    rw [← shapleyVal_eq_coalition_diff Z hiS, shapleyVal_eq_sum_dividends Z hZ0 hiS]
    change x S i = _
    rw [hx_eq S i hiS]
    refine Finset.sum_congr rfl fun A hA => ?_
    have hiA : i ∈ A := (Finset.mem_filter.mp hA).2
    have hA_ne : (A.card : R) ≠ 0 := by
      exact_mod_cast (Finset.card_pos.mpr ⟨i, hiA⟩).ne'
    have hconst : ∑ j ∈ A, w A j = (A.card : R) * w A i := by
      have hsame : ∀ j ∈ A, w A j = w A i := fun j hjA => by
        rw [← hw_eq A j hjA, ← hw_eq A i hiA]
        exact hHar A j hjA i hiA
      rw [Finset.sum_congr rfl hsame, Finset.sum_const, nsmul_eq_mul]
    rw [← hsum_w A, hconst, mul_div_cancel_left₀ _ hA_ne]
  · -- `CoCo → Harsanyi`
    intro hCo S i hiS j hjS
    rw [hw_eq S i hiS, hw_eq S j hjS]
    have hw_div : ∀ k ∈ S, w S k = harsanyiDividend Z S / (S.card : R) := by
      intro k hkS
      have hx_div : ∀ A ∈ S.powerset.filter (fun A => k ∈ A),
          x A k = ∑ B ∈ A.powerset.filter (fun B => k ∈ B),
            harsanyiDividend Z B / (B.card : R) := by
        intro A hA
        have hkA : k ∈ A := (Finset.mem_filter.mp hA).2
        change a k * u A k = _
        rw [hCo A k hkA, ← shapleyVal_eq_coalition_diff Z hkA,
          shapleyVal_eq_sum_dividends Z hZ0 hkA]
      dsimp [w]
      rw [Finset.sum_congr rfl fun A hA => by rw [hx_div A hA]]
      exact sum_member_mobius_backward (fun B => harsanyiDividend Z B / (B.card : R)) hkS
    rw [hw_div i hiS, hw_div j hjS]

end HarsanyiCoCoEquivalence

end Rati.Bargaining
