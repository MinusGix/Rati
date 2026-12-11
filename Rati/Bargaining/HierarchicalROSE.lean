/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.CarvingInvariance
import Rati.Bargaining.ImpreciseROSE

/-!
# Hierarchical / Lineage-Contiguous ROSE (`hierarchicalRoseVal`)

`CarvingInvariance.lean` proved that uniform `1 / n!` ROSE breaks carving invariance on passive
utility splits (`bosPassiveSplit3Game`: `5 → 25/6` for Alice's lineage, `5 → 35/6` for Bob)
because an outside player (`Bob`) can interleave *between* an active core and its passive
stakeholder.

This module constructs the general **Hierarchical / Lineage-Contiguous ROSE Value** for arbitrary
player counts `n`, arbitrary lineage counts `m`, and arbitrary lineage assignments
`lin : Fin n → Fin m` — completely `ℝ`-free over any ordered field `R`:

## Main Results

1. **§1 Block-Contiguous Permutations & Lineage-Conserving Weights**:
   * `IsBlockContiguous lin σ`: every lineage occupies a single contiguous interval in the
     commitment ordering `σ` (no outsider interleaves between members of the same lineage).
   * `blockPermsOf lin τ`: permutations `σ ∈ S_n` respecting lineage ordering `τ ∈ S_m`, proved
     nonempty (`blockPermsOf_nonempty`) and strictly contained in `IsBlockContiguous lin`
     (`mem_blockPermsOf_isBlockContiguous`).
   * `hierarchicalWeight lin σ`: uniform `1 / m!` over lineage orderings `τ ∈ S_m`, and uniform
     within each `blockPermsOf lin τ`. Proved to be a valid probability distribution on `S_n`
     (`hierarchicalWeight_nonneg`, `sum_hierarchicalWeight_eq_one`) assigning weight `0` to every
     interleaved permutation (`hierarchicalWeight_eq_zero_of_not_contiguous`), and collapsing
     identically to uniform `1 / n!` when `lin = id` (`hierarchicalWeight_id`).

2. **§2 Automatic Inheritance of All ROSE Axioms (`hierarchicalRoseVal`)**:
   * `hierarchicalRoseVal G lin i := weightedRoseVal G (hierarchicalWeight lin) i`.
   * Inherits **every** ROSE axiom directly from `WeightedROSE.lean`:
     - Pareto Efficiency (`hierarchicalRoseVal_pareto`),
     - Linearity, Scaling, & Shift-Invariance (`hierarchicalRoseVal_scale`, `_shift`, `_linear`),
     - Threat-Resistance & Money-Redundancy (`hierarchicalRoseVal_threat_resistant`,
       `hierarchicalRoseVal_money_redundant`),
     - Null Player (`hierarchicalRoseVal_nullPlayer`),
     - Individual Maximin Dominance (`hierarchicalRoseVal_ge_maximin`),
     - Sub-Max (`hierarchicalRoseVal_le_max`),
     - Exact recovery of `roseVal` when every player is an independent lineage
       (`hierarchicalRoseVal_id_eq_roseVal`).

3. **§3 Exact Carving Invariance & Clone-Proofness**:
   * **`hierarchicalRoseVal_unanimity_cloneProof`**: on `unanimitySplitGame k v`, Alice's
     `k`-clone lineage stays identically at `v / 2` and Bob at `v / 2` for ALL `k ≥ 1` and ANY
     lineage assignment `lin`.
   * **`hierarchicalRoseVal_bosPassiveSplit3_exact`** &
     **`hierarchicalRoseVal_bosSplit3_exact`**: with `aliceBobLineage := ![0, 0, 1]`,
     `hierarchicalWeight` assigns `0` to interleaved permutations `perm021`, `perm120` and `1/4`
     each to `perm012`, `perm102`, `perm201`, `perm210` — restoring exact `(5, 5)` carving
     invariance on BOTH `bosPassiveSplit3Game` and `bosSplit3Game`!

4. **§4 Overlapping / Shared-Ancestry DAG Lineages (`sharedChildPrec`)**:
   * `sharedChildPrec`: 3-player fork-join ancestry DAG where Alice (`0`) and Bob (`1`) jointly
     spawn child `2` (`0 ≺ 2` and `1 ≺ 2`), whose linear extensions are `{perm012, perm102}`.
   * **`no_partition_matches_sharedChild_dag`**: no partition `lin : Fin 3 → Fin m` can yield
     the support `{perm012, perm102}` via `hierarchicalWeight lin` (every partition puts
     positive weight on at least one permutation where `2` precedes `0` or `1`!). Thus
     overlapping ancestry DAGs are **strictly more expressive** than disjoint partitions.
   * **`sharedChild_dagPolytope_exact`**: on `jointChildBoSGame` (Alice & Bob play `(10, 0)` vs
     `(0, 10)`, joint child `2` gains `+4` whenever parents coordinate), `dagPolytopeLower` and
     `dagPolytopeUpper` give the joint child a **sharp** `[4, 4]` (zero ambiguity!) while
     faithfully reporting `[0, 10]` for unordered parents `0, 1`.

5. **§5 Unverified / Credal Lineage Envelopes (`unverifiedLineage_credal_bounds`)**:
   * **`unverifiedLineage_credal_bounds`**: when lineage provenance is unverified — Bob cannot
     tell whether `bosPassiveSplit3Game` is `aliceBobLineage` (split Alice → `(5, 5)`) or `id`
     (independent bystander Carol → `(25/6, 35/6)`) — evaluating `impreciseRoseLower` and
     `impreciseRoseUpper` over `unverifiedLineageWeights` yields Bob's exact Walley interval
     **`[5, 35/6]`** (ambiguity spread `5/6`, collapsing to `0` once lineage is verified).
-/

namespace Rati.Bargaining

open Rati.Math

section HierarchicalCore

variable {n m : ℕ} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 Block-Contiguous Permutations & Lineage-Conserving Weights -/

/-- A player commitment ordering `σ : Equiv.Perm (Fin n)` is **lineage-contiguous** with respect
to lineage assignment `lin : Fin n → Fin m` iff no outsider interleaves between two members of
the same lineage: whenever `a < b < c` and `lin (σ a) = lin (σ c)`, then `lin (σ b) = lin (σ a)`. -/
def IsBlockContiguous (lin : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) : Prop :=
  ∀ a b c : Fin n, a < b → b < c → lin (σ a) = lin (σ c) → lin (σ b) = lin (σ a)

/-- The set of player permutations `σ ∈ S_n` compatible with a given lineage ordering
`τ : Equiv.Perm (Fin m)`: every player in an earlier lineage appears before every player in a
later lineage. -/
def blockPermsOf (lin : Fin n → Fin m) (τ : Equiv.Perm (Fin m)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun σ =>
    ∀ a b : Fin n, a < b → (τ.symm (lin (σ a))).val ≤ (τ.symm (lin (σ b))).val

/-- Every permutation compatible with some lineage ordering `τ` is automatically
lineage-contiguous (`IsBlockContiguous`). -/
theorem mem_blockPermsOf_isBlockContiguous (lin : Fin n → Fin m) (τ : Equiv.Perm (Fin m))
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ blockPermsOf lin τ) :
    IsBlockContiguous lin σ := by
  rw [blockPermsOf, Finset.mem_filter] at hσ
  intro a b c hab hbc heq
  have h1 := hσ.2 a b hab
  have h2 := hσ.2 b c hbc
  have hle : (τ.symm (lin (σ b))).val = (τ.symm (lin (σ a))).val := by
    rw [← heq] at h2
    omega
  have hsymm : τ.symm (lin (σ b)) = τ.symm (lin (σ a)) := Fin.ext hle
  exact τ.symm.injective hsymm

/-- Existence of a monotonic sorting permutation for any key function `key : Fin n → ℕ`:
proved elementarily by bubble/adjacent-swap minimization of inversion count, requiring zero
extra Mathlib sorting imports. -/
private theorem exists_sorted_perm (key : Fin n → ℕ) :
    ∃ σ : Equiv.Perm (Fin n), ∀ a b : Fin n, a < b → key (σ a) ≤ key (σ b) := by
  let invCount : Equiv.Perm (Fin n) → ℕ := fun σ =>
    ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ key (σ p.2) < key (σ p.1))).card
  have hne : (Finset.univ : Finset (Equiv.Perm (Fin n))).Nonempty := ⟨1, Finset.mem_univ 1⟩
  obtain ⟨σ, _, hmin⟩ := Finset.exists_min_image Finset.univ invCount hne
  refine ⟨σ, fun a b hab => ?_⟩
  by_contra hgt
  push Not at hgt
  -- Pick a minimum-distance inverted pair `(u, v)` so `u` and `v` are adjacent.
  have hinv_ne : ((Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ key (σ p.2) < key (σ p.1))).Nonempty :=
    ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hgt⟩⟩
  obtain ⟨⟨u, v⟩, huv_mem, huv_min⟩ :=
    Finset.exists_min_image _ (fun p : Fin n × Fin n => p.2.val - p.1.val) hinv_ne
  rw [Finset.mem_filter] at huv_mem
  rcases huv_mem with ⟨_, huv_lt, huv_gt⟩
  dsimp only at huv_lt huv_gt
  have hno_mid : ∀ w : Fin n, u < w → w < v → False := by
    intro w huw hwv
    have h1 : ¬ (key (σ w) < key (σ u)) := by
      intro hlt
      have hwmem : (u, w) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ key (σ p.2) < key (σ p.1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, huw, hlt⟩
      have hle := huv_min (u, w) hwmem
      dsimp only at hle
      have : w.val < v.val := hwv
      have : u.val < w.val := huw
      omega
    have h2 : ¬ (key (σ v) < key (σ w)) := by
      intro hlt
      have hwmem : (w, v) ∈ (Finset.univ : Finset (Fin n × Fin n)).filter
          (fun p => p.1 < p.2 ∧ key (σ p.2) < key (σ p.1)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwv, hlt⟩
      have hle := huv_min (w, v) hwmem
      dsimp only at hle
      have : w.val < v.val := hwv
      have : u.val < w.val := huw
      omega
    omega
  -- Now `u` and `v` are adjacent (`∀ w, ¬ (u < w ∧ w < v)`), so swapping `(u, v)` strictly
  -- decreases `invCount` by 1!
  let τ : Equiv.Perm (Fin n) := σ * Equiv.swap u v
  let S := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ key (σ p.2) < key (σ p.1))
  let S' := (Finset.univ : Finset (Fin n × Fin n)).filter
      (fun p => p.1 < p.2 ∧ key (τ p.2) < key (τ p.1))
  let sw : Fin n × Fin n → Fin n × Fin n := fun p => (Equiv.swap u v p.1, Equiv.swap u v p.2)
  have hsw_inj : Function.Injective sw := fun p q hpq => by
    rcases p with ⟨p1, p2⟩; rcases q with ⟨q1, q2⟩
    rcases Prod.mk.inj hpq with ⟨h1, h2⟩
    exact Prod.ext ((Equiv.swap u v).injective h1) ((Equiv.swap u v).injective h2)
  have hsub : S'.image sw ⊆ S.erase (u, v) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨⟨p1, p2⟩, hp, rfl⟩
    rw [Finset.mem_filter] at hp
    rcases hp with ⟨_, hp_lt, hp_gt⟩
    dsimp only at hp_lt hp_gt
    rw [Finset.mem_erase, Finset.mem_filter]
    have hne_uv : (p1, p2) ≠ (u, v) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2] at hp_gt
      simp [τ] at hp_gt
      omega
    have hne_vu : (p1, p2) ≠ (v, u) := by
      intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      rw [h1, h2] at hp_lt
      exact lt_asymm huv_lt hp_lt
    have hsw_lt : Equiv.swap u v p1 < Equiv.swap u v p2 := by
      by_cases h1u : p1 = u
      · rw [h1u]
        have h2v : p2 ≠ v := fun h => hne_uv (Prod.ext h1u h)
        have h2u : p2 ≠ u := fun h => ne_of_gt hp_lt (h.trans h1u.symm)
        rw [Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne h2u h2v]
        by_contra hle
        push Not at hle
        exact hno_mid p2 (by rw [← h1u]; exact hp_lt) (lt_of_le_of_ne hle h2v)
      · by_cases h1v : p1 = v
        · rw [h1v]
          have h2u : p2 ≠ u := fun h => hne_vu (Prod.ext h1v h)
          have h2v : p2 ≠ v := fun h => ne_of_gt hp_lt (h.trans h1v.symm)
          rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne h2u h2v]
          exact lt_trans huv_lt (by rw [← h1v]; exact hp_lt)
        · rw [Equiv.swap_apply_of_ne_of_ne h1u h1v]
          by_cases h2u : p2 = u
          · rw [h2u, Equiv.swap_apply_left]
            exact lt_trans (by rw [← h2u]; exact hp_lt) huv_lt
          · by_cases h2v : p2 = v
            · rw [h2v, Equiv.swap_apply_right]
              by_contra hle
              push Not at hle
              exact hno_mid p1 (lt_of_le_of_ne hle (Ne.symm h1u)) (by rw [← h2v]; exact hp_lt)
            · rw [Equiv.swap_apply_of_ne_of_ne h2u h2v]
              exact hp_lt
    refine ⟨?_, Finset.mem_univ _, hsw_lt, ?_⟩
    · intro heq
      rcases Prod.mk.inj heq with ⟨h1, h2⟩
      have hp1 : p1 = v := by
        have := congrArg (Equiv.swap u v) h1
        simpa using this
      have hp2 : p2 = u := by
        have := congrArg (Equiv.swap u v) h2
        simpa using this
      exact hne_vu (Prod.ext hp1 hp2)
    · simpa [τ, sw] using hp_gt
  have hcard_lt : invCount τ < invCount σ := by
    change S'.card < S.card
    have h1 : S'.card = (S'.image sw).card := (Finset.card_image_of_injective S' hsw_inj).symm
    have h2 : (S'.image sw).card ≤ (S.erase (u, v)).card := Finset.card_le_card hsub
    have h3 : (u, v) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv_lt, huv_gt⟩
    have h4 : (S.erase (u, v)).card < S.card := Finset.card_erase_lt_of_mem h3
    omega
  exact absurd (hmin τ (Finset.mem_univ τ)) (not_le_of_gt hcard_lt)

/-- For every lineage assignment `lin : Fin n → Fin m` and every lineage ordering
`τ : Equiv.Perm (Fin m)`, `blockPermsOf lin τ` is nonempty. -/
theorem blockPermsOf_nonempty (lin : Fin n → Fin m) (τ : Equiv.Perm (Fin m)) :
    (blockPermsOf lin τ).Nonempty := by
  obtain ⟨σ, hσ⟩ := exists_sorted_perm (fun i : Fin n => (τ.symm (lin i)).val)
  exact ⟨σ, Finset.mem_filter.mpr ⟨Finset.mem_univ σ, hσ⟩⟩

/-- **Hierarchical / Lineage-Conserving Ordering Weight** on `S_n`:
Uniform `1 / m!` over lineage orderings `τ ∈ S_m`, and uniform within `blockPermsOf lin τ`. -/
def hierarchicalWeight (lin : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) : R :=
  (∑ τ : Equiv.Perm (Fin m),
    if σ ∈ blockPermsOf lin τ then (1 : R) / ((blockPermsOf lin τ).card : R) else 0) /
    ((m.factorial : ℕ) : R)

theorem hierarchicalWeight_nonneg (lin : Fin n → Fin m) (σ : Equiv.Perm (Fin n)) :
    0 ≤ hierarchicalWeight (R := R) lin σ := by
  unfold hierarchicalWeight
  refine div_nonneg (Finset.sum_nonneg fun τ _ => ?_) (by positivity)
  split_ifs
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

theorem sum_hierarchicalWeight_eq_one (lin : Fin n → Fin m) :
    ∑ σ : Equiv.Perm (Fin n), hierarchicalWeight (R := R) lin σ = 1 := by
  unfold hierarchicalWeight
  rw [← Finset.sum_div, Finset.sum_comm]
  have hinner : ∀ τ : Equiv.Perm (Fin m),
      (∑ σ : Equiv.Perm (Fin n),
        if σ ∈ blockPermsOf lin τ then (1 : R) / ((blockPermsOf lin τ).card : R) else 0) = 1 := by
    intro τ
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have hpos : 0 < (blockPermsOf lin τ).card :=
      Finset.card_pos.mpr (blockPermsOf_nonempty lin τ)
    have hne : ((blockPermsOf lin τ).card : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hpos)
    exact mul_one_div_cancel hne
  simp_rw [hinner]
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin m))).card = m.factorial := by
    rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  rw [Finset.sum_const, hcard, nsmul_eq_mul, mul_one]
  have hfac : ((m.factorial : ℕ) : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  exact div_self hfac

omit [LinearOrder R] [IsStrictOrderedRing R] in
/-- Interleaved permutations (`¬ IsBlockContiguous lin σ`) receive **exact weight `0`**. -/
theorem hierarchicalWeight_eq_zero_of_not_contiguous (lin : Fin n → Fin m)
    {σ : Equiv.Perm (Fin n)} (hnot : ¬ IsBlockContiguous lin σ) :
    hierarchicalWeight (R := R) lin σ = 0 := by
  unfold hierarchicalWeight
  have hsum : (∑ τ : Equiv.Perm (Fin m),
      if σ ∈ blockPermsOf lin τ then (1 : R) / ((blockPermsOf lin τ).card : R) else 0) = 0 := by
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hnotmem : σ ∉ blockPermsOf lin τ := fun h =>
      hnot (mem_blockPermsOf_isBlockContiguous lin τ h)
    simp [hnotmem]
  rw [hsum, zero_div]

/-- When every player is its own independent lineage (`lin = id`), `blockPermsOf id τ = {τ}`
and `hierarchicalWeight id σ = 1 / n!`. -/
theorem blockPermsOf_id (τ : Equiv.Perm (Fin n)) :
    blockPermsOf (id : Fin n → Fin n) τ = {τ} := by
  ext σ
  rw [blockPermsOf, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨_, hmono⟩
    -- `τ.symm ∘ σ` is a monotone bijection `Fin n → Fin n`, hence `id`!
    have hstrict : StrictMono (fun a : Fin n => τ.symm (σ a)) := by
      intro a b hab
      have hle : τ.symm (σ a) ≤ τ.symm (σ b) := hmono a b hab
      have hne : τ.symm (σ a) ≠ τ.symm (σ b) := fun h =>
        ne_of_lt hab (σ.injective (τ.symm.injective h))
      exact lt_of_le_of_ne hle hne
    have h_id : ∀ a : Fin n, τ.symm (σ a) = a := by
      cases n with
      | zero => intro a; exact Fin.elim0 a
      | succ k =>
        have hge : ∀ a : Fin (k + 1), a.val ≤ (τ.symm (σ a)).val := by
          intro a
          induction a using Fin.induction with
          | zero => exact Nat.zero_le _
          | succ i ih =>
            have hlt : (τ.symm (σ i.castSucc)).val < (τ.symm (σ i.succ)).val :=
              hstrict Fin.castSucc_lt_succ
            exact Nat.succ_le_of_lt (lt_of_le_of_lt ih hlt)
        intro a
        by_contra hne
        have hgt : a.val < (τ.symm (σ a)).val :=
          lt_of_le_of_ne (hge a) (fun h => hne (Fin.ext h.symm))
        have hsum_eq : ∑ x : Fin (k + 1), (τ.symm (σ x)).val = ∑ x : Fin (k + 1), x.val :=
          Equiv.sum_comp (σ.trans τ.symm) (fun x : Fin (k + 1) => x.val)
        have hsum_lt : ∑ x : Fin (k + 1), x.val < ∑ x : Fin (k + 1), (τ.symm (σ x)).val :=
          Finset.sum_lt_sum (fun x _ => hge x) ⟨a, Finset.mem_univ a, hgt⟩
        omega
    exact Equiv.ext fun a => by simpa using congrArg τ (h_id a)
  · rintro rfl
    refine ⟨Finset.mem_univ _, fun a b hab => ?_⟩
    simpa using le_of_lt hab

theorem hierarchicalWeight_id (σ : Equiv.Perm (Fin n)) :
    hierarchicalWeight (R := R) (id : Fin n → Fin n) σ = 1 / ((n.factorial : ℕ) : R) := by
  unfold hierarchicalWeight
  have hsum : (∑ τ : Equiv.Perm (Fin n),
      if σ ∈ blockPermsOf (id : Fin n → Fin n) τ then
        (1 : R) / ((blockPermsOf (id : Fin n → Fin n) τ).card : R)
      else 0) = 1 := by
    rw [Finset.sum_eq_single σ]
    · simp [blockPermsOf_id]
    · intro τ _ hne
      simp [blockPermsOf_id, Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ σ) h
  rw [hsum]

/-! ### §2 Hierarchical ROSE Value & Automatic Axiom Inheritance -/

/-- **Hierarchical / Lineage-Contiguous ROSE Value**:
Evaluates `weightedRoseVal G (hierarchicalWeight lin)` — uniform `1 / m!` across lineages and
contiguous within each lineage. -/
def hierarchicalRoseVal (G : NPlayerGame n R) (lin : Fin n → Fin m) (i : Fin n) : R :=
  weightedRoseVal G (hierarchicalWeight lin) i

theorem hierarchicalRoseVal_id_eq_roseVal (G : NPlayerGame n R) (i : Fin n) :
    hierarchicalRoseVal G (id : Fin n → Fin n) i = roseVal G i := by
  unfold hierarchicalRoseVal
  have hw : hierarchicalWeight (R := R) (id : Fin n → Fin n) =
      fun _ => (1 : R) / ((n.factorial : ℕ) : R) := by
    funext σ; exact hierarchicalWeight_id σ
  rw [hw]
  exact weightedRoseVal_uniform G i

theorem hierarchicalRoseVal_pareto (G : NPlayerGame n R) (lin : Fin n → Fin m) (hn : 0 < n) :
    ∑ i : Fin n, hierarchicalRoseVal G lin i =
      finMax (fun x : ∀ i, G.A i => ∑ i : Fin n, G.U x i) :=
  weightedRoseVal_pareto G (hierarchicalWeight lin) (sum_hierarchicalWeight_eq_one lin) hn

theorem hierarchicalRoseVal_scale (G : NPlayerGame n R) (lin : Fin n → Fin m)
    (i : Fin n) {d : R} (hd : 0 ≤ d) :
    hierarchicalRoseVal (G.scale d) lin i = d * hierarchicalRoseVal G lin i :=
  weightedRoseVal_scale G (hierarchicalWeight lin) i hd

theorem hierarchicalRoseVal_shift (G : NPlayerGame n R) (lin : Fin n → Fin m)
    (c : Fin n → R) (i : Fin n) :
    hierarchicalRoseVal (G.shift c) lin i = hierarchicalRoseVal G lin i + c i :=
  weightedRoseVal_shift G c (hierarchicalWeight lin) (sum_hierarchicalWeight_eq_one lin) i

theorem hierarchicalRoseVal_linear (G H : NPlayerGame n R) (lin : Fin n → Fin m)
    (i : Fin n) {d₁ d₂ : R} (hd₁ : 0 ≤ d₁) (hd₂ : 0 ≤ d₂) :
    hierarchicalRoseVal ((G.scale d₁).parallelAdd (H.scale d₂)) lin i =
      d₁ * hierarchicalRoseVal G lin i + d₂ * hierarchicalRoseVal H lin i :=
  weightedRoseVal_linear G H (hierarchicalWeight lin) i hd₁ hd₂

theorem hierarchicalRoseVal_threat_resistant (G : NPlayerGame n R) (lin : Fin n → Fin m)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hdestr : ∀ i d j, δ i d j ≤ 0) (i : Fin n) :
    hierarchicalRoseVal (G.addPerturb D δ) lin i = hierarchicalRoseVal G lin i :=
  weightedRoseVal_threat_resistant G D δ hzero hdestr (hierarchicalWeight lin) i

theorem hierarchicalRoseVal_money_redundant (G : NPlayerGame n R) (lin : Fin n → Fin m)
    (D : Fin n → Type*) [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)]
    (δ : ∀ i, D i → Fin n → R)
    (hzero : ∀ i, ∃ d₀ : D i, ∀ j, δ i d₀ j = 0)
    (hzerosum : ∀ i d, ∑ j : Fin n, δ i d j = 0)
    (hother : ∀ i d j, j ≠ i → 0 ≤ δ i d j) (i : Fin n) :
    hierarchicalRoseVal (G.addPerturb D δ) lin i = hierarchicalRoseVal G lin i :=
  weightedRoseVal_money_redundant G D δ hzero hzerosum hother (hierarchicalWeight lin) i

theorem hierarchicalRoseVal_nullPlayer (G : NPlayerGame n R) (lin : Fin n → Fin m)
    (c : Fin n) (hnull : ∀ x, G.U x c = 0) :
    hierarchicalRoseVal G lin c = 0 :=
  weightedRoseVal_nullPlayer G (hierarchicalWeight lin) c hnull

theorem hierarchicalRoseVal_ge_maximin (G : NPlayerGame n R) (lin : Fin n → Fin m) (i : Fin n) :
    maximinVal G i ≤ hierarchicalRoseVal G lin i :=
  weightedRoseVal_ge_maximin G (hierarchicalWeight lin)
    (hierarchicalWeight_nonneg lin) (sum_hierarchicalWeight_eq_one lin) i

theorem hierarchicalRoseVal_le_max (G : NPlayerGame n R) (lin : Fin n → Fin m) (i : Fin n) :
    hierarchicalRoseVal G lin i ≤ maxPayoff G i :=
  weightedRoseVal_le_max G (hierarchicalWeight lin)
    (hierarchicalWeight_nonneg lin) (sum_hierarchicalWeight_eq_one lin) i

/-! ### §3 Exact Carving Invariance & Clone-Proofness Theorems -/

/-- **Hierarchical ROSE Is Clone-Proof on Cooperative Unanimity for ALL `k ≥ 1`**:
Under any lineage assignment `lin`, `hierarchicalRoseVal` locks Alice's `k`-clone lineage at
`v / 2` and Bob at `v / 2` identically. -/
theorem hierarchicalRoseVal_unanimity_cloneProof {k m : ℕ} (hk : 1 ≤ k) {v : R} (hv : 0 < v)
    (lin : Fin (k + 1) → Fin m) :
    let G := unanimitySplitGame k v
    hierarchicalRoseVal G lin ⟨k, Nat.lt_succ_self k⟩ = v / 2 ∧
    (∑ i : Fin k, hierarchicalRoseVal G lin ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
      v / 2 := by
  intro G
  have hk_pos : (0 : R) < (k : R) := by exact_mod_cast hk
  have hk_ne : (k : R) ≠ 0 := ne_of_gt hk_pos
  have hmax_i : ∀ i : Fin (k + 1),
      maxPayoff G i ≤ if i.1 < k then v / (2 * (k : R)) else v / 2 := by
    intro i
    unfold maxPayoff
    rw [finMax_le_iff]
    intro x
    dsimp only [G, unanimitySplitGame]
    split_ifs with hall hlt
    · exact le_rfl
    · exact le_rfl
    · exact div_nonneg (le_of_lt hv) (by linarith)
    · exact div_nonneg (le_of_lt hv) (by norm_num)
  have hle_i : ∀ i : Fin (k + 1),
      hierarchicalRoseVal G lin i ≤ if i.1 < k then v / (2 * (k : R)) else v / 2 := fun i =>
    le_trans (hierarchicalRoseVal_le_max G lin i) (hmax_i i)
  have hsum_caps :
      (∑ i : Fin (k + 1), (if i.1 < k then v / (2 * (k : R)) else v / 2)) = v := by
    rw [Fin.sum_univ_castSucc]
    have h1 :
        (∑ i : Fin k, (if (i.castSucc : Fin (k + 1)).1 < k then v / (2 * (k : R)) else v / 2)) =
          v / 2 := by
      calc
        _ = ∑ _ : Fin k, v / (2 * (k : R)) := Finset.sum_congr rfl fun i _ => by simp
        _ = (k : R) * (v / (2 * (k : R))) := by simp [Finset.sum_const, nsmul_eq_mul]
        _ = v / 2 := by field_simp [hk_ne]
    rw [h1]
    simp only [Fin.val_last, lt_self_iff_false, ↓reduceIte]
    ring
  have hpareto : ∑ i : Fin (k + 1), hierarchicalRoseVal G lin i = v := by
    rw [hierarchicalRoseVal_pareto G lin (Nat.succ_pos k)]
    apply le_antisymm
    · rw [finMax_le_iff]
      intro x
      by_cases hall : ∀ j, x j = true
      · have heq : (∑ i : Fin (k + 1), G.U x i) =
            ∑ i : Fin (k + 1), (if i.1 < k then v / (2 * (k : R)) else v / 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [G, unanimitySplitGame, hall]
        rw [heq, hsum_caps]
      · have heq : (∑ i : Fin (k + 1), G.U x i) = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          dsimp only [G, unanimitySplitGame]
          split_ifs with h _
          · exact absurd h hall
          · exact absurd h hall
          · rfl
        rw [heq]; exact le_of_lt hv
    · have h := le_finMax (fun x : ∀ i : Fin (k + 1), G.A i => ∑ i : Fin (k + 1), G.U x i)
        (fun _ => true)
      have heq : (∑ i : Fin (k + 1), G.U (fun _ => true) i) = v := by
        have h1 : (∑ i : Fin (k + 1), G.U (fun _ => true) i) =
            ∑ i : Fin (k + 1), (if i.1 < k then v / (2 * (k : R)) else v / 2) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          simp [G, unanimitySplitGame]
        rw [h1, hsum_caps]
      linarith
  have heq_all : ∀ i : Fin (k + 1),
      hierarchicalRoseVal G lin i = if i.1 < k then v / (2 * (k : R)) else v / 2 := by
    intro i
    by_contra hne
    have hlt : hierarchicalRoseVal G lin i < if i.1 < k then v / (2 * (k : R)) else v / 2 :=
      lt_of_le_of_ne (hle_i i) hne
    have hsum_lt :
        ∑ j : Fin (k + 1), hierarchicalRoseVal G lin j <
          ∑ j : Fin (k + 1), (if j.1 < k then v / (2 * (k : R)) else v / 2) :=
      Finset.sum_lt_sum (fun j _ => hle_i j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hpareto, hsum_caps] at hsum_lt
    exact lt_irrefl v hsum_lt
  constructor
  · simpa using heq_all ⟨k, Nat.lt_succ_self k⟩
  · calc
      (∑ i : Fin k, hierarchicalRoseVal G lin ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩)
        = ∑ _ : Fin k, v / (2 * (k : R)) :=
          Finset.sum_congr rfl fun i _ => by rw [heq_all]; simp [i.2]
      _ = (k : R) * (v / (2 * (k : R))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = v / 2 := by field_simp [hk_ne]

end HierarchicalCore

/-! ### §3B Exact Carving Invariance on Battle of the Sexes -/

section HierarchicalBoS

/-- Lineage assignment putting players `0, 1` in Alice's lineage (`0`) and player `2` in Bob's
lineage (`1`). -/
def aliceBobLineage : Fin 3 → Fin 2 := ![0, 0, 1]

private theorem hierarchicalWeight_aliceBob_eval :
    hierarchicalWeight (R := ℚ) aliceBobLineage perm012 = 1 / 4 ∧
    hierarchicalWeight (R := ℚ) aliceBobLineage perm021 = 0 ∧
    hierarchicalWeight (R := ℚ) aliceBobLineage perm102 = 1 / 4 ∧
    hierarchicalWeight (R := ℚ) aliceBobLineage perm120 = 0 ∧
    hierarchicalWeight (R := ℚ) aliceBobLineage perm201 = 1 / 4 ∧
    hierarchicalWeight (R := ℚ) aliceBobLineage perm210 = 1 / 4 := by
  have huniv2 : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hb1 : blockPermsOf aliceBobLineage (1 : Equiv.Perm (Fin 2)) = {perm012, perm102} := by
    decide
  have hb2 : blockPermsOf aliceBobLineage (Equiv.swap (0 : Fin 2) 1) = {perm201, perm210} := by
    decide
  have hcard1 : (blockPermsOf aliceBobLineage (1 : Equiv.Perm (Fin 2))).card = 2 := by
    rw [hb1]; decide
  have hcard2 : (blockPermsOf aliceBobLineage (Equiv.swap (0 : Fin 2) 1)).card = 2 := by
    rw [hb2]; decide
  have heval : ∀ σ : Equiv.Perm (Fin 3),
      hierarchicalWeight (R := ℚ) aliceBobLineage σ =
        ((if σ ∈ ({perm012, perm102} : Finset (Equiv.Perm (Fin 3))) then (1 : ℚ) / 2 else 0) +
         (if σ ∈ ({perm201, perm210} : Finset (Equiv.Perm (Fin 3))) then (1 : ℚ) / 2 else 0)) /
        2 := by
    intro σ
    unfold hierarchicalWeight
    rw [huniv2, Finset.sum_pair (by decide : (1 : Equiv.Perm (Fin 2)) ≠ Equiv.swap 0 1)]
    rw [hcard1, hcard2, hb1, hb2]
    norm_num [Nat.factorial]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [heval]; simp only [show perm012 ∈ ({perm012, perm102} : Finset _) by decide,
      show perm012 ∉ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num
  · rw [heval]; simp only [show perm021 ∉ ({perm012, perm102} : Finset _) by decide,
      show perm021 ∉ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num
  · rw [heval]; simp only [show perm102 ∈ ({perm012, perm102} : Finset _) by decide,
      show perm102 ∉ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num
  · rw [heval]; simp only [show perm120 ∉ ({perm012, perm102} : Finset _) by decide,
      show perm120 ∉ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num
  · rw [heval]; simp only [show perm201 ∉ ({perm012, perm102} : Finset _) by decide,
      show perm201 ∈ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num
  · rw [heval]; simp only [show perm210 ∉ ({perm012, perm102} : Finset _) by decide,
      show perm210 ∈ ({perm201, perm210} : Finset _) by decide, ↓reduceIte]; norm_num

/-- **Hierarchical ROSE Restores Exact Carving Invariance on `bosPassiveSplit3Game`**:
Unlike uniform `roseVal` (which gives Bob `35/6` and Alice's lineage `25/6`),
`hierarchicalRoseVal bosPassiveSplit3Game aliceBobLineage` assigns weight `0` to the interleaved
permutations `perm021`, `perm120` and restores **exact `(5, 5)`**! -/
theorem hierarchicalRoseVal_bosPassiveSplit3_exact :
    hierarchicalRoseVal bosPassiveSplit3Game aliceBobLineage 2 = 5 ∧
    hierarchicalRoseVal bosPassiveSplit3Game aliceBobLineage 0 +
      hierarchicalRoseVal bosPassiveSplit3Game aliceBobLineage 1 = 5 := by
  have hw := hierarchicalWeight_aliceBob_eval
  have hinit :
      (initVal bosPassiveSplit3Game perm012 0 = 5 ∧ initVal bosPassiveSplit3Game perm012 1 = 5 ∧
        initVal bosPassiveSplit3Game perm012 2 = 0) ∧
      (initVal bosPassiveSplit3Game perm021 0 = 5 ∧ initVal bosPassiveSplit3Game perm021 1 = 5 ∧
        initVal bosPassiveSplit3Game perm021 2 = 0) ∧
      (initVal bosPassiveSplit3Game perm102 0 = 5 ∧ initVal bosPassiveSplit3Game perm102 1 = 5 ∧
        initVal bosPassiveSplit3Game perm102 2 = 0) ∧
      (initVal bosPassiveSplit3Game perm120 0 = 0 ∧ initVal bosPassiveSplit3Game perm120 1 = 10 ∧
        initVal bosPassiveSplit3Game perm120 2 = 0) ∧
      (initVal bosPassiveSplit3Game perm201 0 = 10 ∧ initVal bosPassiveSplit3Game perm201 1 = 0 ∧
        initVal bosPassiveSplit3Game perm201 2 = 0) ∧
      (initVal bosPassiveSplit3Game perm210 0 = 10 ∧ initVal bosPassiveSplit3Game perm210 1 = 0 ∧
        initVal bosPassiveSplit3Game perm210 2 = 0) := by
    have hcov : ∀ b : Bool, b = false ∨ b = true := by intro b; cases b <;> simp
    have h012 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm012
    have h021 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm021
    have h102 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm102
    have h120 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm120
    have h201 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm201
    have h210 := initVal_fin3_twoAct false true hcov bosPassiveSplit3U perm210
    simp only [permProf_012, permProf_021, permProf_102, permProf_120, permProf_201, permProf_210,
      perm012_ev, perm021_ev, perm102_ev, perm120_ev, perm201_ev, perm210_ev, bosPassiveSplit3U]
      at h012 h021 h102 h120 h201 h210
    norm_num at h012 h021 h102 h120 h201 h210
    exact ⟨h012, h021, h102, h120, h201, h210⟩
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm021.symm 0 = 0 ∧ perm021.symm 1 = 2 ∧ perm021.symm 2 = 1) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) ∧
      (perm120.symm 0 = 2 ∧ perm120.symm 1 = 0 ∧ perm120.symm 2 = 1) ∧
      (perm201.symm 0 = 1 ∧ perm201.symm 1 = 2 ∧ perm201.symm 2 = 0) ∧
      (perm210.symm 0 = 2 ∧ perm210.symm 1 = 1 ∧ perm210.symm 2 = 0) := by decide
  constructor
  · unfold hierarchicalRoseVal weightedRoseVal
    rw [sum_perm_fin3]
    simp only [hw, hsymm, hinit]
    norm_num
  · unfold hierarchicalRoseVal weightedRoseVal
    rw [sum_perm_fin3, sum_perm_fin3]
    simp only [hw, hsymm, hinit]
    norm_num

/-- **Hierarchical ROSE Also Preserves Active Split Battle of the Sexes (`(5/2, 5/2, 5)`)**. -/
theorem hierarchicalRoseVal_bosSplit3_exact :
    hierarchicalRoseVal bosSplit3Game aliceBobLineage 0 = 5 / 2 ∧
    hierarchicalRoseVal bosSplit3Game aliceBobLineage 1 = 5 / 2 ∧
    hierarchicalRoseVal bosSplit3Game aliceBobLineage 2 = 5 := by
  have hw := hierarchicalWeight_aliceBob_eval
  have hinit :
      (initVal bosSplit3Game perm012 0 = 5 ∧ initVal bosSplit3Game perm012 1 = 5 ∧
        initVal bosSplit3Game perm012 2 = 0) ∧
      (initVal bosSplit3Game perm021 0 = 5 ∧ initVal bosSplit3Game perm021 1 = 5 ∧
        initVal bosSplit3Game perm021 2 = 0) ∧
      (initVal bosSplit3Game perm102 0 = 5 ∧ initVal bosSplit3Game perm102 1 = 5 ∧
        initVal bosSplit3Game perm102 2 = 0) ∧
      (initVal bosSplit3Game perm120 0 = 5 ∧ initVal bosSplit3Game perm120 1 = 5 ∧
        initVal bosSplit3Game perm120 2 = 0) ∧
      (initVal bosSplit3Game perm201 0 = 10 ∧ initVal bosSplit3Game perm201 1 = 0 ∧
        initVal bosSplit3Game perm201 2 = 0) ∧
      (initVal bosSplit3Game perm210 0 = 10 ∧ initVal bosSplit3Game perm210 1 = 0 ∧
        initVal bosSplit3Game perm210 2 = 0) := by
    have hcov : ∀ b : Bool, b = false ∨ b = true := by intro b; cases b <;> simp
    have h012 := initVal_fin3_twoAct false true hcov bosSplit3U perm012
    have h021 := initVal_fin3_twoAct false true hcov bosSplit3U perm021
    have h102 := initVal_fin3_twoAct false true hcov bosSplit3U perm102
    have h120 := initVal_fin3_twoAct false true hcov bosSplit3U perm120
    have h201 := initVal_fin3_twoAct false true hcov bosSplit3U perm201
    have h210 := initVal_fin3_twoAct false true hcov bosSplit3U perm210
    simp only [permProf_012, permProf_021, permProf_102, permProf_120, permProf_201, permProf_210,
      perm012_ev, perm021_ev, perm102_ev, perm120_ev, perm201_ev, perm210_ev, bosSplit3U]
      at h012 h021 h102 h120 h201 h210
    norm_num at h012 h021 h102 h120 h201 h210
    exact ⟨h012, h021, h102, h120, h201, h210⟩
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm021.symm 0 = 0 ∧ perm021.symm 1 = 2 ∧ perm021.symm 2 = 1) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) ∧
      (perm120.symm 0 = 2 ∧ perm120.symm 1 = 0 ∧ perm120.symm 2 = 1) ∧
      (perm201.symm 0 = 1 ∧ perm201.symm 1 = 2 ∧ perm201.symm 2 = 0) ∧
      (perm210.symm 0 = 2 ∧ perm210.symm 1 = 1 ∧ perm210.symm 2 = 0) := by decide
  refine ⟨?_, ?_, ?_⟩
  · unfold hierarchicalRoseVal weightedRoseVal
    rw [sum_perm_fin3]; simp only [hw, hsymm, hinit]; norm_num
  · unfold hierarchicalRoseVal weightedRoseVal
    rw [sum_perm_fin3]; simp only [hw, hsymm, hinit]; norm_num
  · unfold hierarchicalRoseVal weightedRoseVal
    rw [sum_perm_fin3]; simp only [hw, hsymm, hinit]; norm_num

end HierarchicalBoS

/-! ### §4 Overlapping / Shared-Ancestry DAG Lineages (Strictly Beyond Partitions) -/

section SharedAncestryDAG

/-- **Shared-Ancestry (Fork–Join) DAG** on `Fin 3`:
Alice (`0`) and Bob (`1`) jointly spawn child `2` (`0 ≺ 2` and `1 ≺ 2`), while Alice and Bob
themselves have no causal precedence between each other. -/
def sharedChildPrec (i j : Fin 3) : Prop :=
  (i = 0 ∨ i = 1) ∧ j = 2

instance : DecidableRel sharedChildPrec := fun i j => by
  unfold sharedChildPrec; infer_instance

/-- **No Disjoint Partition Can Represent an Overlapping Shared-Ancestry DAG**:
For **every** `m : ℕ` and **every** flat lineage partition `lin : Fin 3 → Fin m`, there exists
some permutation `σ ∈ S_3` with strictly positive `hierarchicalWeight lin σ > 0` where child `2`
precedes at least one of its parents (`(σ.symm 2).val < (σ.symm 0).val ∨ (σ.symm 2).val <
(σ.symm 1).val`).
Hence overlapping/shared-ancestry DAGs are **strictly more expressive** than `HierarchicalROSE`
partitions! -/
theorem no_partition_matches_sharedChild_dag {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (m : ℕ) (lin : Fin 3 → Fin m) :
    ∃ σ : Equiv.Perm (Fin 3),
      0 < hierarchicalWeight (R := R) lin σ ∧
      ((σ.symm 2).val < (σ.symm 0).val ∨ (σ.symm 2).val < (σ.symm 1).val) := by
  -- Pick a lineage ordering `τ ∈ S_m` placing `lin 2` FIRST (`τ 0 = lin 2`).
  have hm : 0 < m := Fin.pos (lin 2)
  let τ : Equiv.Perm (Fin m) := Equiv.swap ⟨0, hm⟩ (lin 2)
  have hτ0 : τ.symm (lin 2) = ⟨0, hm⟩ := by simp [τ]
  -- Pick any `σ ∈ blockPermsOf lin τ`, then swap `σ.symm 2` to index `0`!
  -- Because `τ.symm (lin 2) = 0` is minimal, swapping `2` to position `0` stays in `blockPermsOf`!
  obtain ⟨σ₀, hσ₀⟩ := blockPermsOf_nonempty lin τ
  let k2 : Fin 3 := σ₀.symm 2
  let σ : Equiv.Perm (Fin 3) := σ₀ * Equiv.swap 0 k2
  have hσ_0 : σ 0 = 2 := by simp [σ, k2]
  have hσ_mem : σ ∈ blockPermsOf lin τ := by
    rw [blockPermsOf, Finset.mem_filter] at hσ₀ ⊢
    refine ⟨Finset.mem_univ σ, fun a b hab => ?_⟩
    by_cases ha0 : a = 0
    · rw [ha0, hσ_0, hτ0]
      exact Nat.zero_le _
    · have hb0 : b ≠ 0 := by
        intro hb; rw [hb] at hab; exact absurd hab (not_lt_of_ge (Fin.zero_le a))
      -- For `0 < a < b`: if neither is `k2`, `σ` agrees with `σ₀`; if `a = k2`, `σ a = σ₀ 0`
      -- and `0 < b` gives `τ.symm (lin (σ₀ 0)) ≤ τ.symm (lin (σ₀ b))`; if `b = k2`,
      -- `a < k2` gives `τ.symm (lin (σ₀ a)) ≤ τ.symm (lin (σ₀ k2)) = 0`, forcing equality `0`!
      by_cases hak : a = k2
      · have hbk : b ≠ k2 := fun h => ne_of_lt hab (hak.trans h.symm)
        have hσa : σ a = σ₀ 0 := by rw [hak]; simp [σ]
        have hσb : σ b = σ₀ b := by simp [σ, Equiv.swap_apply_of_ne_of_ne hb0 hbk]
        rw [hσa, hσb]
        exact hσ₀.2 0 b (lt_of_le_of_ne (Fin.zero_le b) (Ne.symm hb0))
      · by_cases hbk : b = k2
        · have hσa : σ a = σ₀ a := by simp [σ, Equiv.swap_apply_of_ne_of_ne ha0 hak]
          have hσb : σ b = σ₀ 0 := by rw [hbk]; simp [σ]
          have hle_zero : (τ.symm (lin (σ₀ a))).val ≤ 0 := by
            have h := hσ₀.2 a k2 (by rw [← hbk]; exact hab)
            have hk2_eq : σ₀ k2 = 2 := by simp [k2]
            rw [hk2_eq, hτ0] at h
            exact h
          rw [hσa, hσb]
          have ha_zero : (τ.symm (lin (σ₀ a))).val = 0 := Nat.le_zero.mp hle_zero
          rw [ha_zero]
          exact Nat.zero_le _
        · have hσa : σ a = σ₀ a := by simp [σ, Equiv.swap_apply_of_ne_of_ne ha0 hak]
          have hσb : σ b = σ₀ b := by simp [σ, Equiv.swap_apply_of_ne_of_ne hb0 hbk]
          rw [hσa, hσb]
          exact hσ₀.2 a b hab
  have hpos : 0 < hierarchicalWeight (R := R) lin σ := by
    unfold hierarchicalWeight
    refine div_pos ?_ (by exact_mod_cast Nat.factorial_pos m)
    have hterm_pos :
        0 < (if σ ∈ blockPermsOf lin τ then (1 : R) / ((blockPermsOf lin τ).card : R) else 0) := by
      simp only [hσ_mem, ↓reduceIte]
      have hc : (0 : R) < ((blockPermsOf lin τ).card : R) :=
        Nat.cast_pos.mpr (Finset.card_pos.mpr ⟨σ, hσ_mem⟩)
      exact div_pos zero_lt_one hc
    have hnonneg : ∀ τ' ∈ (Finset.univ : Finset (Equiv.Perm (Fin m))),
        0 ≤ (if σ ∈ blockPermsOf lin τ' then
          (1 : R) / ((blockPermsOf lin τ').card : R) else 0) := fun τ' _ => by
      split_ifs
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact le_rfl
    have hle := Finset.single_le_sum hnonneg (Finset.mem_univ τ)
    linarith
  refine ⟨σ, hpos, Or.inl ?_⟩
  have h2 : σ.symm 2 = 0 := by rw [← hσ_0, Equiv.symm_apply_apply]
  have h0_ne : σ.symm 0 ≠ 0 := fun h => by
    have := congrArg σ h
    rw [Equiv.apply_symm_apply, hσ_0] at this
    exact absurd this (by decide)
  rw [h2]
  exact Fin.pos_of_ne_zero h0_ne

/-- **Joint-Child Battle of the Sexes** (`jointChildBoSGame`):
Parents Alice (`0`) and Bob (`1`) play Battle of the Sexes (`(10, 0)` vs `(0, 10)`), and their
shared passive child (`2`) gains `+4` whenever the parents coordinate (`(T, T)` or `(F, F)`). -/
def jointChildBoSU (x : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  if x 0 = true ∧ x 1 = true then
    if i = 0 then 10 else if i = 1 then 0 else 4
  else if x 0 = false ∧ x 1 = false then
    if i = 0 then 0 else if i = 1 then 10 else 4
  else 0

def jointChildBoSGame : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => Bool, jointChildBoSU⟩

private theorem sharedChildPrec_linearExts (σ : LinearExt sharedChildPrec) :
    σ.1 = perm012 ∨ σ.1 = perm102 := by
  have h02 := σ.2 0 2 ⟨Or.inl rfl, rfl⟩
  have h12 := σ.2 1 2 ⟨Or.inr rfl, rfl⟩
  have hmem : σ.1 ∈ ({perm012, perm021, perm102, perm120, perm201, perm210} :
      Finset (Equiv.Perm (Fin 3))) := by
    have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 3))) =
        {perm012, perm021, perm102, perm120, perm201, perm210} := by decide
    rw [← huniv]; exact Finset.mem_univ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
  rcases hmem with h | h | h | h | h | h
  · exact Or.inl h
  · rw [h] at h12; exact absurd h12 (by decide)
  · exact Or.inr h
  · rw [h] at h02; exact absurd h02 (by decide)
  · rw [h] at h02; exact absurd h02 (by decide)
  · rw [h] at h02; exact absurd h02 (by decide)

private theorem perm012_mem_sharedChild :
    ∀ i j, sharedChildPrec i j → (perm012.symm i).val < (perm012.symm j).val := by
  intro i j ⟨hi, hj⟩; rcases hi with rfl | rfl <;> subst hj <;> decide

private theorem perm102_mem_sharedChild :
    ∀ i j, sharedChildPrec i j → (perm102.symm i).val < (perm102.symm j).val := by
  intro i j ⟨hi, hj⟩; rcases hi with rfl | rfl <;> subst hj <;> decide

instance : Nonempty (LinearExt sharedChildPrec) := ⟨⟨perm012, perm012_mem_sharedChild⟩⟩

/-- **Exact Shared-Ancestry DAG-ROSE Polytope on `jointChildBoSGame`**:
Over all linear extensions of `sharedChildPrec` (`0 ≺ 2`, `1 ≺ 2`):
* Shared child `2` gets a **sharp, ambiguity-free `[4, 4]`** (`dagPolytopeLower = 4 =
  dagPolytopeUpper`).
* Unordered parents Alice (`0`) and Bob (`1`) get exact symmetric intervals **`[0, 10]`** —
  faithfully reporting their commitment-order ambiguity while protecting their shared child! -/
theorem sharedChild_dagPolytope_exact :
    dagPolytopeLower jointChildBoSGame sharedChildPrec 2 = 4 ∧
    dagPolytopeUpper jointChildBoSGame sharedChildPrec 2 = 4 ∧
    dagPolytopeLower jointChildBoSGame sharedChildPrec 0 = 0 ∧
    dagPolytopeUpper jointChildBoSGame sharedChildPrec 0 = 10 ∧
    dagPolytopeLower jointChildBoSGame sharedChildPrec 1 = 0 ∧
    dagPolytopeUpper jointChildBoSGame sharedChildPrec 1 = 10 := by
  have hcov : ∀ b : Bool, b = false ∨ b = true := by intro b; cases b <;> simp
  have h012 := initVal_fin3_twoAct false true hcov jointChildBoSU perm012
  have h102 := initVal_fin3_twoAct false true hcov jointChildBoSU perm102
  simp only [permProf_012, permProf_102, perm012_ev, perm102_ev, jointChildBoSU] at h012 h102
  norm_num at h012 h102
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) := by decide
  let σ012 : LinearExt sharedChildPrec := ⟨perm012, perm012_mem_sharedChild⟩
  let σ102 : LinearExt sharedChildPrec := ⟨perm102, perm102_mem_sharedChild⟩
  have hval : ∀ (σ : LinearExt sharedChildPrec) (i : Fin 3),
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ) i =
        initVal jointChildBoSGame σ.1 (σ.1.symm i) := fun σ i => by
    unfold dagWeights
    exact weightedRoseVal_diracOrder jointChildBoSGame σ.1 i
  have heval012 :
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ012) 0 = 10 ∧
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ012) 1 = 0 ∧
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ012) 2 = 4 := by
    rw [hval σ012 0, hval σ012 1, hval σ012 2]
    change initVal jointChildBoSGame perm012 (perm012.symm 0) = 10 ∧
      initVal jointChildBoSGame perm012 (perm012.symm 1) = 0 ∧
      initVal jointChildBoSGame perm012 (perm012.symm 2) = 4
    rw [hsymm.1.1, hsymm.1.2.1, hsymm.1.2.2]
    exact h012
  have heval102 :
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ102) 0 = 0 ∧
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ102) 1 = 10 ∧
      weightedRoseVal jointChildBoSGame (dagWeights sharedChildPrec σ102) 2 = 4 := by
    rw [hval σ102 0, hval σ102 1, hval σ102 2]
    change initVal jointChildBoSGame perm102 (perm102.symm 0) = 0 ∧
      initVal jointChildBoSGame perm102 (perm102.symm 1) = 10 ∧
      initVal jointChildBoSGame perm102 (perm102.symm 2) = 4
    rw [hsymm.2.1, hsymm.2.2.1, hsymm.2.2.2]
    exact ⟨h102.2.1, h102.1, h102.2.2⟩
  have htwo : ∀ (σ : LinearExt sharedChildPrec), σ = σ012 ∨ σ = σ102 := fun σ => by
    rcases sharedChildPrec_linearExts σ with h | h
    · exact Or.inl (Subtype.ext h)
    · exact Or.inr (Subtype.ext h)
  have hmin_eq : ∀ (f : LinearExt sharedChildPrec → ℚ),
      finMin f = min (f σ012) (f σ102) := fun f => by
    apply le_antisymm
    · exact le_min (finMin_le f σ012) (finMin_le f σ102)
    · refine le_finMin_iff.mpr fun σ => ?_
      rcases htwo σ with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
  have hmax_eq : ∀ (f : LinearExt sharedChildPrec → ℚ),
      finMax f = max (f σ012) (f σ102) := fun f => by
    apply le_antisymm
    · refine finMax_le_iff.mpr fun σ => ?_
      rcases htwo σ with rfl | rfl
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (le_finMax f σ012) (le_finMax f σ102)
  unfold dagPolytopeLower dagPolytopeUpper impreciseRoseLower impreciseRoseUpper
  simp only [hmin_eq, hmax_eq, heval012, heval102]
  norm_num

end SharedAncestryDAG

/-! ### §5 Unverified / Credal Lineage Envelopes -/

section UnverifiedLineageCredal

/-- Credal family over two unverified lineage hypotheses for `bosPassiveSplit3Game`:
* `true`: `aliceBobLineage` (`0, 1` are split Alice; `2` is Bob → Bob gets `5`).
* `false`: `id` (`1` is an independent passive bystander Carol → Bob gets `35 / 6`). -/
def unverifiedLineageWeights : Bool → Equiv.Perm (Fin 3) → ℚ
  | true => hierarchicalWeight aliceBobLineage
  | false => hierarchicalWeight (id : Fin 3 → Fin 3)

/-- **Unverified Lineage Claims Produce Exact Walley Bid–Ask Bounds**:
When Bob cannot verify whether player `1` is Alice's passive half (`true`) or an independent
bystander (`false`), `impreciseRoseLower` / `impreciseRoseUpper` over `unverifiedLineageWeights`
gives Bob the exact interval **`[5, 35 / 6]`** (ambiguity spread `5 / 6`), faithfully quantifying
the exact value of verifying lineage provenance! -/
theorem unverifiedLineage_credal_bounds :
    impreciseRoseLower bosPassiveSplit3Game unverifiedLineageWeights 2 = 5 ∧
    impreciseRoseUpper bosPassiveSplit3Game unverifiedLineageWeights 2 = 35 / 6 ∧
    impreciseRoseSpread bosPassiveSplit3Game unverifiedLineageWeights 2 = 5 / 6 := by
  have htrue : weightedRoseVal bosPassiveSplit3Game (unverifiedLineageWeights true) 2 = 5 :=
    hierarchicalRoseVal_bosPassiveSplit3_exact.1
  have hfalse :
      weightedRoseVal bosPassiveSplit3Game (unverifiedLineageWeights false) 2 = 35 / 6 := by
    change hierarchicalRoseVal bosPassiveSplit3Game (id : Fin 3 → Fin 3) 2 = 35 / 6
    rw [hierarchicalRoseVal_id_eq_roseVal]
    exact roseVal_passive_split_breaks_carving.1
  have hmin : impreciseRoseLower bosPassiveSplit3Game unverifiedLineageWeights 2 = 5 := by
    unfold impreciseRoseLower
    apply le_antisymm
    · have h := finMin_le (fun b : Bool => weightedRoseVal bosPassiveSplit3Game
        (unverifiedLineageWeights b) 2) true
      linarith
    · refine le_finMin_iff.mpr fun b => ?_
      cases b
      · rw [hfalse]; norm_num
      · rw [htrue]
  have hmax : impreciseRoseUpper bosPassiveSplit3Game unverifiedLineageWeights 2 = 35 / 6 := by
    unfold impreciseRoseUpper
    apply le_antisymm
    · refine finMax_le_iff.mpr fun b => ?_
      cases b
      · rw [hfalse]
      · rw [htrue]; norm_num
    · have h := le_finMax (fun b : Bool => weightedRoseVal bosPassiveSplit3Game
        (unverifiedLineageWeights b) 2) false
      linarith
  refine ⟨hmin, hmax, ?_⟩
  unfold impreciseRoseSpread
  rw [hmax, hmin]
  norm_num

end UnverifiedLineageCredal

end Rati.Bargaining
