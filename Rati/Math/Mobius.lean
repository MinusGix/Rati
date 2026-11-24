/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Ring

/-!
# Subset Möbius Inversion on Finite Sets

Pure combinatorial Möbius inversion on the Boolean lattice of finite subsets `Finset N` over any
commutative ring `R`. Used in cooperative game theory (Harsanyi dividends, Shapley value,
Coalition-Perfect Harsanyi ⇔ CoCo equivalence) and belief-function / capacity theory.

## Main definitions & results

* `sum_powerset_neg_one_pow_card`, `sum_intermediate_neg_one_pow`,
  `sum_intermediate_neg_one_pow_top`: Alternating subset-cardinality sums.
* `subsetMobius`: The Möbius inverse `μ_v(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} v(T)`.
* `sum_powerset_subsetMobius` & `subsetMobius_of_sum_powerset`: Forward and backward subset
  Möbius inversion.
* `sum_member_mobius_forward` & `sum_member_mobius_backward`: Member-restricted Möbius inversion
  over `{U ⊆ S | i ∈ U}`.
-/

namespace Rati.Math

section Mobius

variable {N R : Type*} [CommRing R]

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

/-- **Boolean-Lattice Möbius Inverse** of a set function `v : Finset N → R`:
`μ_v(S) = ∑_{T ⊆ S} (-1)^{|S| - |T|} v(T)`. -/
def subsetMobius (v : Finset N → R) (S : Finset N) : R :=
  ∑ T ∈ S.powerset, ((-1 : R) ^ (S.card - T.card)) * v T

@[simp]
theorem subsetMobius_empty (v : Finset N → R) :
    subsetMobius v ∅ = v ∅ := by
  simp [subsetMobius]

/-- **Subset Möbius Inversion (Forward)**: `∑_{U ⊆ S} subsetMobius v U = v S`. -/
theorem sum_powerset_subsetMobius (v : Finset N → R) (S : Finset N) :
    ∑ U ∈ S.powerset, subsetMobius v U = v S := by
  classical
  unfold subsetMobius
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
If `v S = ∑_{T ⊆ S} f T` for all `S`, then `subsetMobius v S = f S`. -/
theorem subsetMobius_of_sum_powerset (f : Finset N → R) (S : Finset N) :
    subsetMobius (fun U => ∑ T ∈ U.powerset, f T) S = f S := by
  classical
  unfold subsetMobius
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

/-- **Member-Restricted Möbius Inversion (Forward)**:
For `i ∈ S`, if `w U = ∑_{i ∈ T ⊆ U} (-1)^{|U| - |T|} g T`, then `∑_{i ∈ U ⊆ S} w U = g S`. -/
theorem sum_member_mobius_forward [DecidableEq N] (g : Finset N → R) {S : Finset N} {i : N}
    (hi : i ∈ S) :
    ∑ U ∈ S.powerset.filter (fun U => i ∈ U),
      (∑ T ∈ U.powerset.filter (fun T => i ∈ T), ((-1 : R) ^ (U.card - T.card)) * g T) = g S := by
  let g' : Finset N → R := fun T => if i ∈ T then g T else 0
  have heq : ∀ U ∈ S.powerset.filter (fun U => i ∈ U),
      ∑ T ∈ U.powerset.filter (fun T => i ∈ T), ((-1 : R) ^ (U.card - T.card)) * g T =
        subsetMobius g' U := by
    intro U _
    unfold subsetMobius
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ => ?_
    dsimp [g']; split_ifs <;> simp
  have hzero : ∀ U ∈ S.powerset, i ∉ U → subsetMobius g' U = 0 := by
    intro U _ hiU
    unfold subsetMobius
    refine Finset.sum_eq_zero fun T hT => ?_
    have hiT : i ∉ T := fun h => hiU (Finset.mem_powerset.mp hT h)
    simp [g', hiT]
  rw [Finset.sum_congr rfl heq]
  have hfull : ∑ U ∈ S.powerset.filter (fun U => i ∈ U), subsetMobius g' U =
      ∑ U ∈ S.powerset, subsetMobius g' U := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U hU => ?_
    split_ifs with h
    · rfl
    · exact (hzero U hU h).symm
  rw [hfull, sum_powerset_subsetMobius]
  simp [g', hi]

/-- **Member-Restricted Möbius Inversion (Backward)**:
For `i ∈ S`, if `g U = ∑_{i ∈ T ⊆ U} w T` for all `U ⊆ S` containing `i`, then
`∑_{i ∈ U ⊆ S} (-1)^{|S| - |U|} g U = w S`. -/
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
      subsetMobius (fun U => ∑ T ∈ U.powerset, w' T) S := by
    unfold subsetMobius
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun U hU => ?_
    dsimp only
    split_ifs with h
    · rw [hinner U]
    · rw [hzero U hU h, mul_zero]
  rw [hfull, subsetMobius_of_sum_powerset]
  simp [w', hi]

end Mobius

end Rati.Math
