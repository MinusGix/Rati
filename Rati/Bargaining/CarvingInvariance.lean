/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bargaining.Timing3
import Rati.Bargaining.Shapley

/-!
# Forking, Cloning, & Carving-Invariant Bargaining

Classical bargaining solutions (`Nash`, `Shapley`, `CoCo`, `ROSE`) freeze the player set `Fin n`
by fiat. Moving up a level to ask what happens when agents **split/clone** into multiple
sub-agents (`Fin 2 → Fin (k + 1)`) uncovers sharp impossibility, partial-immunity, and
conservation theorems — completely `ℝ`-free:

## Main Results

1. **§1 Moral-Weight Cloning Hijacks Unweighted TU Pareto (`clone_hijacks_tu_pareto`)**:
   * If Alice splits into `k` unweighted copies each carrying full utility `a > 0` against Bob's
     `b > a`, any `k > b / a` flips social surplus (`b < k * a`), hijacking every unweighted
     TU-Pareto rule onto `aliceWins` and wiping out Bob (`b → 0`).

2. **§2 Arrow-Grade Impossibility: No Anonymous Pareto Rule Is Veto-Split Clone-Proof**:
   * **`no_anonymous_pareto_cloneProof`**: Over characteristic functions on varying populations,
     **no** rule satisfying Pareto Efficiency and Anonymity/Symmetry on unanimity games can be
     clone-proof: splitting one player into `k ≥ 2` identical veto sub-agents *necessarily*
     raises their lineage's share from `v / 2` to `(k / (k + 1)) * v → v`, driving Bob to `0`.
   * **`shapley_unanimity_clone_hijack`**: Explicit Shapley verification (`shapleyVal = v / n`).

3. **§3 ROSE's Surprising Clone-Immunity Under Conservative Utility-Splitting**:
   * **Cooperative Unanimity (`roseVal_conserved_unanimity_cloneProof`)**: When Alice splits
     conservatively into `k` clones each holding `v / (2 k)` (`(v/2, v/2) ↦
     (v/(2k), ..., v/(2k), v/2)`), ROSE's `Sub-Max` cap (`roseVal_le_max`) + Pareto efficiency
     (`roseVal_pareto`) **lock Alice's lineage identically at `v / 2`** for ALL `k ≥ 1` —
     completely defeating Shapley's veto-clone hijack!
   * **Active-Clone Battle of the Sexes (`roseVal_conserved_bos_cloneProof`)**: Even on a
     commitment-race game (`bos2Game`: `(10, 0)` vs `(0, 10)` → `(5, 5)`), splitting Alice
     conservatively into two active clones (`bosSplit3Game`: `(5, 5, 0)` vs `(0, 0, 10)`) STILL
     leaves `roseVal` **100% clone-proof** (`roseVal = (5/2, 5/2, 5)`, Alice's lineage `= 5`,
     Bob `= 5`!) because `Sub-Max` caps each clone's extraction at `5` when Bob sits in the middle
     of `(0, 2, 1)` and `(1, 2, 0)`!

4. **§4 Where Uniform ROSE Breaks Carving Invariance & The Contiguous-Lineage Fix**:
   * **Passive-Copy Carving Breaks Uniform ROSE (`roseVal_passive_split_breaks_carving`)**:
     Splitting Alice into an active core `0` (`U_A / 2`) + a passive utility-holder `1` (`U_A / 2`)
     on Battle of the Sexes (`bosPassiveSplit3Game`) breaks uniform `1/n!` ROSE: Bob jumps from
     **`5` to `35 / 6`**, while Alice's lineage drops from **`5` to `25 / 6`** (because in
     `(1, 2, 0)`, Bob sits between Alice's passive half and active half, creating internal
     principal-agent friction!).
   * **Contiguous-Lineage Weighted ROSE (`lineageContiguous_bos_carvingInvariant`)**:
     Keeping split lineages contiguous in the initiative ordering (`lineageContiguousWeights`:
     `1/2` on `(0, 1, 2)` and `1/2` on `(2, 0, 1)`) restores **exact carving invariance**
     (`Alice lineage = 5`, `Bob = 5`).
   * **Takeaway**: True carving invariance requires **two conservation laws** simultaneously:
     (1) conservation of moral/utility weight across splits, AND (2) contiguous lineage-conserving
     priority weights (no interleaving an adversary between a split agent's sub-parts).

5. **§5 Mutual Cloning Arms Race (Tullock Rent-Seeking Contest)**:
   * **`tullock_cloning_nash_equilibrium`**: exact `ℝ`-free Nash equilibrium of mutual cloning
     `u_A(k_A, k_B) = (k_A / (k_A + k_B)) v - c_A k_A` at `k_A* = c_B v / (c_A + c_B)²`,
     `k_B* = c_A v / (c_A + c_B)²` (proved purely via `u_A(k_A*, k_B*) - u_A(k_A, k_B*) =
     c_A (k_A - k_A*)² / (k_A + k_B*) ≥ 0`).
   * **`tullock_symmetric_burns_half_surplus`**: at equal cloning cost `c`, both sides clone to
     `v / (4 c)` and still split 50/50 while **burning `v / 2` (50% of total surplus)**!
   * **`tullock_faster_cloner_wins_share`**: when `c_A < c_B`, Alice captures share
     `c_B / (c_A + c_B) > 1/2` purely from cheaper cloning.

6. **§6 Bigmind Thresholds & the Core+Swarm Hybrid Loophole**:
   * **`bigmind_vs_fragmentation_iff`**: staying a unified bigmind (`V_big / 2`) beats
     fragmenting into `k` small minds (`(k / (k + 1)) * V_small`) **iff**
     `2 * k * V_small ≤ (k + 1) * V_big` (requiring `V_big ≥ 2 * V_small` against arbitrary `k`).
   * **`core_plus_swarm_beats_unified`**: with surplus compute `W > W_min`, keeping 1 bigmind
     core (`W_min`, unlocking `V_big`) plus `m ≥ 1` tiny veto clones captures
     `((m + 1) / (m + 2)) * V_big > V_big / 2`, bypassing bigmind thresholds completely unless
     the bargaining rule itself enforces lineage conservation.
-/

namespace Rati.Bargaining

open Rati.Math

section CarvingCore

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-! ### §1 Moral-Weight Cloning Hijacks Unweighted TU Pareto -/

/-- **Unweighted Utility-Copy Cloning Hijacks TU Pareto**:
Suppose outcome `aliceWins` gives `(a, 0)` and `bobWins` gives `(0, b)` with `0 < a < b`.
* With 1 Alice and 1 Bob, `bobWins` strictly maximizes social surplus (`a < b`).
* If Alice clones into `k` unweighted copies each carrying full utility `a` with `b < k * a`,
  social surplus flips (`b < k * a`), forcing every unweighted TU-Pareto rule onto `aliceWins`
  and wiping out Bob (`b → 0`). -/
theorem clone_hijacks_tu_pareto {a b : R} {k : ℕ}
    (hab : a < b) (hclone : b < (k : R) * a) :
    let aliceSum₁ := a + 0
    let bobSum₁ := 0 + b
    let aliceSumK := (∑ _ : Fin k, a) + 0
    let bobSumK := (∑ _ : Fin k, (0 : R)) + b
    aliceSum₁ < bobSum₁ ∧ bobSumK < aliceSumK := by
  intro aliceSum₁ bobSum₁ aliceSumK bobSumK
  have h1 : aliceSumK = (k : R) * a := by
    dsimp only [aliceSumK]
    simp [Finset.sum_const, nsmul_eq_mul]
  have h2 : bobSumK = b := by
    dsimp only [bobSumK]
    simp
  refine ⟨by dsimp only [aliceSum₁, bobSum₁]; linarith, by rw [h1, h2]; exact hclone⟩

/-! ### §2 Arrow-Grade Impossibility: No Anonymous Pareto Rule Is Veto-Split Clone-Proof -/

/-- The `n`-player characteristic-function unanimity (veto) game with grand-coalition surplus `v`:
`unanimityCharFun n v S = v` if `S = Finset.univ`, else `0`. -/
def unanimityCharFun (n : ℕ) (v : R) : Finset (Fin n) → R :=
  fun S => if S = Finset.univ then v else 0

/-- **Impossibility Theorem: No Anonymous Pareto Rule Is Veto-Split Clone-Proof**:
Let `V` be *any* bargaining rule defined across varying player counts `n` that is:
1. **Efficient** on unanimity games (`∑ i : Fin n, V n (unanimityCharFun n v) i = v`), and
2. **Anonymous / Symmetric** on unanimity games (`∀ i j, V n (unanimityCharFun n v) i = V n ... j`).

Then for every `v > 0` and every clone count `k ≥ 2`:
* In the 2-player game (`n = 2`), Alice and Bob each receive `v / 2`.
* When Alice splits into `k` identical veto sub-agents (`n = k + 1`), Bob drops to
  `v / (k + 1) < v / 2`, while Alice's `k`-clone lineage captures
  `k * (v / (k + 1)) > v / 2`! -/
theorem no_anonymous_pareto_cloneProof
    (V : ∀ n : ℕ, (Finset (Fin n) → R) → Fin n → R)
    (heff : ∀ n v, 0 < n → ∑ i : Fin n, V n (unanimityCharFun n v) i = v)
    (hsym : ∀ n v (i j : Fin n), V n (unanimityCharFun n v) i = V n (unanimityCharFun n v) j)
    {v : R} (hv : 0 < v) {k : ℕ} (hk : 2 ≤ k) :
    let val2 := V 2 (unanimityCharFun 2 v)
    let valK := V (k + 1) (unanimityCharFun (k + 1) v)
    val2 0 = v / 2 ∧
    val2 1 = v / 2 ∧
    valK ⟨k, Nat.lt_succ_self k⟩ = v / ((k : R) + 1) ∧
    (∑ i : Fin k, valK ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
      (k : R) * v / ((k : R) + 1) ∧
    val2 0 < ∑ i : Fin k, valK ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ := by
  intro val2 valK
  have hval_eq : ∀ (n : ℕ) (hn : 0 < n) (i : Fin n),
      V n (unanimityCharFun n v) i = v / (n : R) := by
    intro n hn i
    have hsum := heff n v hn
    have hconst : ∑ j : Fin n, V n (unanimityCharFun n v) j =
        (n : R) * V n (unanimityCharFun n v) i := by
      calc
        ∑ j : Fin n, V n (unanimityCharFun n v) j
          = ∑ _ : Fin n, V n (unanimityCharFun n v) i :=
            Finset.sum_congr rfl fun j _ => hsym n v j i
        _ = (n : R) * V n (unanimityCharFun n v) i := by simp [Finset.sum_const, nsmul_eq_mul]
    rw [hconst] at hsum
    have hn_ne : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    exact eq_div_of_mul_eq hn_ne (by linarith)
  have h2_0 : val2 0 = v / 2 := by simpa using hval_eq 2 (by omega) 0
  have h2_1 : val2 1 = v / 2 := by simpa using hval_eq 2 (by omega) 1
  have hK_all : ∀ j : Fin (k + 1), valK j = v / ((k : R) + 1) := by
    intro j
    have h := hval_eq (k + 1) (Nat.succ_pos k) j
    simpa [Nat.cast_add, Nat.cast_one] using h
  have hsum_k :
      (∑ i : Fin k, valK ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) =
        (k : R) * v / ((k : R) + 1) := by
    calc
      (∑ i : Fin k, valK ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩)
        = ∑ _ : Fin k, v / ((k : R) + 1) :=
          Finset.sum_congr rfl fun i _ => hK_all _
      _ = (k : R) * (v / ((k : R) + 1)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = (k : R) * v / ((k : R) + 1) := by ring
  have hk_ge2 : (2 : R) ≤ (k : R) := by exact_mod_cast hk
  have hk1_pos : (0 : R) < (k : R) + 1 := by linarith
  have hstrict : v / 2 < (k : R) * v / ((k : R) + 1) := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : R) < 2) hk1_pos]
    have hdiff : 2 * ((k : R) * v) - v * ((k : R) + 1) = v * ((k : R) - 1) := by ring
    have hpos : 0 < v * ((k : R) - 1) := mul_pos hv (by linarith)
    linarith
  refine ⟨h2_0, h2_1, hK_all ⟨k, Nat.lt_succ_self k⟩, hsum_k, ?_⟩
  rw [h2_0, hsum_k]
  exact hstrict

/-- **Shapley Value Suffers Exact Veto-Clone Hijacking**:
Applying `no_anonymous_pareto_cloneProof` directly to `shapleyVal` proves Shapley awards a
`k`-cloned veto player `(k / (k + 1)) * v > v / 2`. -/
theorem shapley_unanimity_clone_hijack {v : R} (hv : 0 < v) {k : ℕ} (hk : 2 ≤ k) :
    shapleyVal (unanimityCharFun 2 v) Finset.univ 0 = v / 2 ∧
    (∑ i : Fin k, shapleyVal (unanimityCharFun (k + 1) v) Finset.univ
      ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) = (k : R) * v / ((k : R) + 1) ∧
    shapleyVal (unanimityCharFun 2 v) Finset.univ 0 <
      ∑ i : Fin k, shapleyVal (unanimityCharFun (k + 1) v) Finset.univ
        ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩ := by
  have h := no_anonymous_pareto_cloneProof (R := R)
    (fun n u i => shapleyVal u Finset.univ i)
    (fun n u hn => by
      have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
        ⟨⟨0, hn⟩, Finset.mem_univ _⟩
      have h0 : unanimityCharFun n u ∅ = 0 := by
        unfold unanimityCharFun
        have hne' : (∅ : Finset (Fin n)) ≠ Finset.univ := (Finset.Nonempty.ne_empty hne).symm
        simp [hne']
      have heff := shapleyVal_efficiency (unanimityCharFun n u) (S := Finset.univ) hne
      rw [heff, h0, sub_zero]
      simp [unanimityCharFun])
    (fun n u i j => by
      apply shapleyVal_symmetric (unanimityCharFun n u) Finset.univ
        (Finset.mem_univ i) (Finset.mem_univ j)
      intro T hT
      unfold unanimityCharFun
      by_cases hij : i = j
      · subst hij; rfl
      · have hjT : j ∉ T := fun hj => (Finset.notMem_erase j _ ) (hT hj)
        have hiT : i ∉ T := fun hi =>
          (Finset.notMem_erase i _) (Finset.erase_subset j _ (hT hi))
        have h1 : insert i T ≠ Finset.univ := by
          intro heq
          have hjmem : j ∈ insert i T := by rw [heq]; exact Finset.mem_univ j
          rcases Finset.mem_insert.mp hjmem with rfl | hjs
          · exact hij rfl
          · exact hjT hjs
        have h2 : insert j T ≠ Finset.univ := by
          intro heq
          have himem : i ∈ insert j T := by rw [heq]; exact Finset.mem_univ i
          rcases Finset.mem_insert.mp himem with rfl | his
          · exact hij rfl
          · exact hiT his
        simp [h1, h2])
    hv hk
  exact ⟨h.1, h.2.2.2.1, h.2.2.2.2⟩

/-! ### §3 Conservative Utility-Splitting in ROSE (Cooperative Unanimity) -/

/-- The `(k + 1)`-player **conserved-utility cooperative unanimity game**:
* Players `0, ..., k - 1` are `k` clones of Alice, each holding utility `v / (2 * k)` when
  everyone plays `true` (total Alice lineage utility = `v / 2`).
* Player `k` is Bob, holding utility `v / 2` when everyone plays `true`.
* Any deviation gives `0` to everyone. -/
def unanimitySplitGame (k : ℕ) (v : R) : NPlayerGame (k + 1) R where
  A := fun _ => Bool
  U := fun x i =>
    if ∀ j, x j = true then
      if i.1 < k then v / (2 * (k : R)) else v / 2
    else 0

/-- **ROSE Beats Shapley on Cooperative Veto-Splitting via `Sub-Max`**:
For **every** `k ≥ 1` and `v > 0`, in `unanimitySplitGame k v`:
1. Bob receives **exactly `v / 2`**.
2. Alice's entire `k`-clone lineage receives **identically `v / 2`** — 100% clone-proof,
   defeating Shapley's `(k / (k + 1)) * v` hijack via `roseVal_le_max` + `roseVal_pareto`! -/
theorem roseVal_conserved_unanimity_cloneProof {k : ℕ} (hk : 1 ≤ k) {v : R} (hv : 0 < v) :
    let G := unanimitySplitGame k v
    roseVal G ⟨k, Nat.lt_succ_self k⟩ = v / 2 ∧
    (∑ i : Fin k, roseVal G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩) = v / 2 := by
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
      roseVal G i ≤ if i.1 < k then v / (2 * (k : R)) else v / 2 := fun i =>
    le_trans (roseVal_le_max G i) (hmax_i i)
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
  have hpareto : ∑ i : Fin (k + 1), roseVal G i = v := by
    rw [roseVal_pareto G (Nat.succ_pos k)]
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
      roseVal G i = if i.1 < k then v / (2 * (k : R)) else v / 2 := by
    intro i
    by_contra hne
    have hlt : roseVal G i < if i.1 < k then v / (2 * (k : R)) else v / 2 :=
      lt_of_le_of_ne (hle_i i) hne
    have hsum_lt :
        ∑ j : Fin (k + 1), roseVal G j <
          ∑ j : Fin (k + 1), (if j.1 < k then v / (2 * (k : R)) else v / 2) :=
      Finset.sum_lt_sum (fun j _ => hle_i j) ⟨i, Finset.mem_univ i, hlt⟩
    rw [hpareto, hsum_caps] at hsum_lt
    exact lt_irrefl v hsum_lt
  constructor
  · simpa using heq_all ⟨k, Nat.lt_succ_self k⟩
  · calc
      (∑ i : Fin k, roseVal G ⟨i.1, Nat.lt_trans i.2 (Nat.lt_succ_self k)⟩)
        = ∑ _ : Fin k, v / (2 * (k : R)) :=
          Finset.sum_congr rfl fun i _ => by rw [heq_all]; simp [i.2]
      _ = (k : R) * (v / (2 * (k : R))) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = v / 2 := by field_simp [hk_ne]

end CarvingCore

/-! ### §3B & §4 Battle of the Sexes: Active Clone Immunity vs. Passive-Carving Friction (`ℚ`) -/

section BoSCarving

private theorem bool_cov (b : Bool) : b = false ∨ b = true := by cases b <;> simp

/-- 3-player **active conserved-utility split Battle of the Sexes**:
Alice splits conservatively into two active clones `0, 1` (`5` each on `all true`), while Bob is
player `2` (`10` on `all false`). Total utility is 100% conserved (`10` vs `10`). -/
def bosSplit3U (x : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  if x 0 = true ∧ x 1 = true ∧ x 2 = true then
    if i = 2 then 0 else 5
  else if x 0 = false ∧ x 1 = false ∧ x 2 = false then
    if i = 2 then 10 else 0
  else 0

def bosSplit3Game : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => Bool, bosSplit3U⟩

private theorem bosSplit3_initVals :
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
  have h012 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm012
  have h021 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm021
  have h102 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm102
  have h120 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm120
  have h201 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm201
  have h210 := initVal_fin3_twoAct false true bool_cov bosSplit3U perm210
  simp only [permProf_012, permProf_021, permProf_102, permProf_120, permProf_201, permProf_210,
    perm012_ev, perm021_ev, perm102_ev, perm120_ev, perm201_ev, perm210_ev, bosSplit3U]
    at h012 h021 h102 h120 h201 h210
  norm_num at h012 h021 h102 h120 h201 h210
  exact ⟨h012, h021, h102, h120, h201, h210⟩

/-- **ROSE Is Surprisingly Clone-Proof on Active Conserved-Split Battle of the Sexes**:
Even though Alice holds 2 of 3 players in `bosSplit3Game`, `Sub-Max` caps each clone at `5`
whenever Bob sits in the middle (`perm021`, `perm120`), yielding `roseVal = (5/2, 5/2, 5)`:
Alice's lineage stays identically at `5`, and Bob stays identically at `5`! -/
theorem roseVal_conserved_bos_cloneProof :
    roseVal bosSplit3Game 0 = 5 / 2 ∧
    roseVal bosSplit3Game 1 = 5 / 2 ∧
    roseVal bosSplit3Game 2 = 5 ∧
    roseVal bosSplit3Game 0 + roseVal bosSplit3Game 1 = 5 := by
  have h := bosSplit3_initVals
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm021.symm 0 = 0 ∧ perm021.symm 1 = 2 ∧ perm021.symm 2 = 1) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) ∧
      (perm120.symm 0 = 2 ∧ perm120.symm 1 = 0 ∧ perm120.symm 2 = 1) ∧
      (perm201.symm 0 = 1 ∧ perm201.symm 1 = 2 ∧ perm201.symm 2 = 0) ∧
      (perm210.symm 0 = 2 ∧ perm210.symm 1 = 1 ∧ perm210.symm 2 = 0) := by decide
  have hr0 : roseVal bosSplit3Game 0 = 5 / 2 := by
    unfold roseVal
    rw [sum_perm_fin3]
    simp only [hsymm, h, Nat.factorial]
    norm_num
  have hr1 : roseVal bosSplit3Game 1 = 5 / 2 := by
    unfold roseVal
    rw [sum_perm_fin3]
    simp only [hsymm, h, Nat.factorial]
    norm_num
  have hr2 : roseVal bosSplit3Game 2 = 5 := by
    unfold roseVal
    rw [sum_perm_fin3]
    simp only [hsymm, h, Nat.factorial]
    norm_num
  exact ⟨hr0, hr1, hr2, by linarith⟩

/-- 3-player **passive-copy carved Battle of the Sexes**:
Alice (`0` active, `1` passive utility-holder — `U` ignores `x 1`!) splits her utility `10`
conservatively into `(5, 5)` on `x 0 = true ∧ x 2 = true`, while Bob (`2`) gets `10` on
`x 0 = false ∧ x 2 = false`. Physically identical to 2-player Battle of the Sexes! -/
def bosPassiveSplit3U (x : Fin 3 → Bool) (i : Fin 3) : ℚ :=
  if x 0 = true ∧ x 2 = true then
    if i = 2 then 0 else 5
  else if x 0 = false ∧ x 2 = false then
    if i = 2 then 10 else 0
  else 0

def bosPassiveSplit3Game : NPlayerGame.{0, 0} 3 ℚ := ⟨fun _ => Bool, bosPassiveSplit3U⟩

private theorem bosPassiveSplit3_initVals :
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
  have h012 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm012
  have h021 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm021
  have h102 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm102
  have h120 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm120
  have h201 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm201
  have h210 := initVal_fin3_twoAct false true bool_cov bosPassiveSplit3U perm210
  simp only [permProf_012, permProf_021, permProf_102, permProf_120, permProf_201, permProf_210,
    perm012_ev, perm021_ev, perm102_ev, perm120_ev, perm201_ev, perm210_ev, bosPassiveSplit3U]
    at h012 h021 h102 h120 h201 h210
  norm_num at h012 h021 h102 h120 h201 h210
  exact ⟨h012, h021, h102, h120, h201, h210⟩

/-- **Passive-Copy Carving Breaks Uniform `1/n!` ROSE**:
Even though `bosPassiveSplit3Game` is physically identical to 2-player Battle of the Sexes
(just carving Alice's utility into an active core `0` and a passive half `1`), uniform `1/6`
ROSE shifts Bob from **`5` up to `35 / 6`** and drops Alice's lineage from **`5` down to `25 / 6`**
— caused by interleaved principal-agent friction in `perm120 = (1, 2, 0)` where Bob sits
between Alice's passive half and active half! -/
theorem roseVal_passive_split_breaks_carving :
    roseVal bosPassiveSplit3Game 2 = 35 / 6 ∧
    roseVal bosPassiveSplit3Game 0 + roseVal bosPassiveSplit3Game 1 = 25 / 6 ∧
    roseVal bosPassiveSplit3Game 0 + roseVal bosPassiveSplit3Game 1 < 5 := by
  have h := bosPassiveSplit3_initVals
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm021.symm 0 = 0 ∧ perm021.symm 1 = 2 ∧ perm021.symm 2 = 1) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) ∧
      (perm120.symm 0 = 2 ∧ perm120.symm 1 = 0 ∧ perm120.symm 2 = 1) ∧
      (perm201.symm 0 = 1 ∧ perm201.symm 1 = 2 ∧ perm201.symm 2 = 0) ∧
      (perm210.symm 0 = 2 ∧ perm210.symm 1 = 1 ∧ perm210.symm 2 = 0) := by decide
  have hr0 : roseVal bosPassiveSplit3Game 0 = 15 / 6 := by
    unfold roseVal; rw [sum_perm_fin3]; simp only [hsymm, h, Nat.factorial]; norm_num
  have hr1 : roseVal bosPassiveSplit3Game 1 = 10 / 6 := by
    unfold roseVal; rw [sum_perm_fin3]; simp only [hsymm, h, Nat.factorial]; norm_num
  have hr2 : roseVal bosPassiveSplit3Game 2 = 35 / 6 := by
    unfold roseVal; rw [sum_perm_fin3]; simp only [hsymm, h, Nat.factorial]; norm_num
  exact ⟨hr2, by linarith, by linarith⟩

/-- **Contiguous-Lineage Priority Weights** on `S₃`:
Forbids interleaving Bob (`2`) between Alice's split sub-parts `{0, 1}` — assigning `1/2` weight
to `perm012 = (0, 1, 2)` (Alice's lineage first) and `1/2` weight to `perm201 = (2, 0, 1)`
(Bob first). -/
def lineageContiguousWeights : Equiv.Perm (Fin 3) → ℚ :=
  fun σ => if σ = perm012 ∨ σ = perm201 then 1 / 2 else 0

/-- **The Two Conservation Laws Restore Exact Carving Invariance**:
Under `lineageContiguousWeights` (a valid probability distribution on `S₃`), `weightedRoseVal`
on `bosPassiveSplit3Game` restores **both** Bob and Alice's lineage identically to **`5`**! -/
theorem lineageContiguous_bos_carvingInvariant :
    (∀ σ : Equiv.Perm (Fin 3), 0 ≤ lineageContiguousWeights σ) ∧
    (∑ σ : Equiv.Perm (Fin 3), lineageContiguousWeights σ) = 1 ∧
    weightedRoseVal bosPassiveSplit3Game lineageContiguousWeights 2 = 5 ∧
    weightedRoseVal bosPassiveSplit3Game lineageContiguousWeights 0 +
      weightedRoseVal bosPassiveSplit3Game lineageContiguousWeights 1 = 5 := by
  have h := bosPassiveSplit3_initVals
  have hsymm :
      (perm012.symm 0 = 0 ∧ perm012.symm 1 = 1 ∧ perm012.symm 2 = 2) ∧
      (perm021.symm 0 = 0 ∧ perm021.symm 1 = 2 ∧ perm021.symm 2 = 1) ∧
      (perm102.symm 0 = 1 ∧ perm102.symm 1 = 0 ∧ perm102.symm 2 = 2) ∧
      (perm120.symm 0 = 2 ∧ perm120.symm 1 = 0 ∧ perm120.symm 2 = 1) ∧
      (perm201.symm 0 = 1 ∧ perm201.symm 1 = 2 ∧ perm201.symm 2 = 0) ∧
      (perm210.symm 0 = 2 ∧ perm210.symm 1 = 1 ∧ perm210.symm 2 = 0) := by decide
  have hw_eval :
      lineageContiguousWeights perm012 = 1 / 2 ∧
      lineageContiguousWeights perm021 = 0 ∧
      lineageContiguousWeights perm102 = 0 ∧
      lineageContiguousWeights perm120 = 0 ∧
      lineageContiguousWeights perm201 = 1 / 2 ∧
      lineageContiguousWeights perm210 = 0 := by
    unfold lineageContiguousWeights
    refine ⟨by simp, by decide, by decide, by decide, by simp, by decide⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [forall_perm_fin3]
    simp only [hw_eval]
    norm_num
  · rw [sum_perm_fin3]
    simp only [hw_eval]
    norm_num
  · unfold weightedRoseVal
    rw [sum_perm_fin3]
    simp only [hw_eval, hsymm, h]
    norm_num
  · unfold weightedRoseVal
    rw [sum_perm_fin3, sum_perm_fin3]
    simp only [hw_eval, hsymm, h]
    norm_num

end BoSCarving

/-! ### §5 Mutual Cloning Arms Race (Tullock Rent-Seeking Contest) -/

section MutualCloningAndBigmind

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Net payoff of a player with cloning count `k_self`, opponent count `k_opp`, prize `v`, and
linear cloning cost `c` under an anonymous veto-splitting rule. -/
def tullockPay (v c k_self k_opp : R) : R :=
  (k_self / (k_self + k_opp)) * v - c * k_self

/-- **Mutual Cloning Arms Race — Exact Nash Equilibrium (Zero-Calculus Proof)**:
For any prize `v > 0` and linear cloning costs `c_A, c_B > 0`:
`k_A* = c_B * v / (c_A + c_B)²`, `k_B* = c_A * v / (c_A + c_B)²` is a Nash equilibrium over all
positive cloning levels `k_A, k_B > 0`, via the exact identity
`tullockPay v c_A k_A* k_B* - tullockPay v c_A k_A k_B* = c_A * (k_A - k_A*)² / (k_A + k_B*)`. -/
theorem tullock_cloning_nash_equilibrium {v c_A c_B : R}
    (hv : 0 < v) (hcA : 0 < c_A) (hcB : 0 < c_B) :
    let kA := c_B * v / (c_A + c_B) ^ 2
    let kB := c_A * v / (c_A + c_B) ^ 2
    0 < kA ∧ 0 < kB ∧
    (∀ k : R, 0 < k → tullockPay v c_A k kB ≤ tullockPay v c_A kA kB) ∧
    (∀ k : R, 0 < k → tullockPay v c_B k kA ≤ tullockPay v c_B kB kA) := by
  intro kA kB
  have hsum_pos : 0 < c_A + c_B := add_pos hcA hcB
  have hsum_ne : c_A + c_B ≠ 0 := ne_of_gt hsum_pos
  have hkA_pos : 0 < kA := div_pos (mul_pos hcB hv) (sq_pos_of_pos hsum_pos)
  have hkB_pos : 0 < kB := div_pos (mul_pos hcA hv) (sq_pos_of_pos hsum_pos)
  refine ⟨hkA_pos, hkB_pos, ?_, ?_⟩
  · intro k hk
    have hden1 : 0 < k + kB := add_pos hk hkB_pos
    have hden2 : 0 < kA + kB := add_pos hkA_pos hkB_pos
    have hden1_ne : k + kB ≠ 0 := ne_of_gt hden1
    have hden2_ne : kA + kB ≠ 0 := ne_of_gt hden2
    have hdiff :
        tullockPay v c_A kA kB - tullockPay v c_A k kB =
          c_A * (k - kA) ^ 2 / (k + kB) := by
      unfold tullockPay
      dsimp only [kA, kB] at hden1_ne hden2_ne ⊢
      field_simp [hsum_ne, hden1_ne, hden2_ne]
      ring
    have hnonneg : 0 ≤ c_A * (k - kA) ^ 2 / (k + kB) :=
      div_nonneg (mul_nonneg (le_of_lt hcA) (sq_nonneg _)) (le_of_lt hden1)
    linarith
  · intro k hk
    have hden1 : 0 < k + kA := add_pos hk hkA_pos
    have hden2 : 0 < kB + kA := add_pos hkB_pos hkA_pos
    have hden1_ne : k + kA ≠ 0 := ne_of_gt hden1
    have hden2_ne : kB + kA ≠ 0 := ne_of_gt hden2
    have hdiff :
        tullockPay v c_B kB kA - tullockPay v c_B k kA =
          c_B * (k - kB) ^ 2 / (k + kA) := by
      unfold tullockPay
      dsimp only [kA, kB] at hden1_ne hden2_ne ⊢
      field_simp [hsum_ne, hden1_ne, hden2_ne]
      ring
    have hnonneg : 0 ≤ c_B * (k - kB) ^ 2 / (k + kA) :=
      div_nonneg (mul_nonneg (le_of_lt hcB) (sq_nonneg _)) (le_of_lt hden1)
    linarith

/-- **Symmetric Cloning Arms Race Burns 50% of Total Surplus**:
When `c_A = c_B = c > 0`, both sides clone to `k* = v / (4 c)`, still split the prize 50/50,
each net only `v / 4`, and waste `c * k* + c * k* = v / 2` (half of total surplus!) on
unproductive Sybil clones. -/
theorem tullock_symmetric_burns_half_surplus {v c : R} (hv : 0 < v) (hc : 0 < c) :
    let k := c * v / (c + c) ^ 2
    k = v / (4 * c) ∧
    c * k + c * k = v / 2 ∧
    tullockPay v c k k = v / 4 := by
  intro k
  have hc_ne : c ≠ 0 := ne_of_gt hc
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hk_eq : k = v / (4 * c) := by
    dsimp only [k]
    field_simp [hc_ne]
    ring
  have hburn : c * k + c * k = v / 2 := by
    rw [hk_eq]; field_simp [hc_ne]; ring
  have hpay : tullockPay v c k k = v / 4 := by
    unfold tullockPay
    rw [hk_eq]
    have h2 : v / (4 * c) + v / (4 * c) = v / (2 * c) := by field_simp [hc_ne]; ring
    rw [h2]
    field_simp [hc_ne, hv_ne]
    ring
  exact ⟨hk_eq, hburn, hpay⟩

/-- **Asymmetric Cloning Speed Captures Extra Share**:
When `0 < c_A < c_B`, Alice's equilibrium clone share `k_A* / (k_A* + k_B*) = c_B / (c_A + c_B)`
strictly exceeds `1 / 2` purely from faster/cheaper cloning. -/
theorem tullock_faster_cloner_wins_share {v c_A c_B : R}
    (hv : 0 < v) (hcA : 0 < c_A) (hfast : c_A < c_B) :
    let kA := c_B * v / (c_A + c_B) ^ 2
    let kB := c_A * v / (c_A + c_B) ^ 2
    kA / (kA + kB) = c_B / (c_A + c_B) ∧
    (1 : R) / 2 < kA / (kA + kB) := by
  intro kA kB
  have hcB : 0 < c_B := lt_trans hcA hfast
  have hsum_pos : 0 < c_A + c_B := add_pos hcA hcB
  have hsum_ne : c_A + c_B ≠ 0 := ne_of_gt hsum_pos
  have hv_ne : v ≠ 0 := ne_of_gt hv
  have hshare : kA / (kA + kB) = c_B / (c_A + c_B) := by
    dsimp only [kA, kB]
    have hadd : c_B * v / (c_A + c_B) ^ 2 + c_A * v / (c_A + c_B) ^ 2 = v / (c_A + c_B) := by
      field_simp [hsum_ne]; ring
    rw [hadd]
    field_simp [hsum_ne, hv_ne]
  refine ⟨hshare, ?_⟩
  rw [hshare, div_lt_div_iff₀ (by norm_num : (0 : R) < 2) hsum_pos]
  linarith

/-! ### §6 Bigmind Thresholds & the Core+Swarm Hybrid Loophole -/

/-- **Bigmind vs. Fragmentation Threshold (`↔`)**:
Under anonymous veto-splitting (`k ≥ 1` small clones yielding surplus `V_small` vs. staying a
unified bigmind yielding surplus `V_big`), staying unified (`V_big / 2`) beats fragmenting
into `k` small minds (`(k / (k + 1)) * V_small`) **if and only if**
`2 * k * V_small ≤ (k + 1) * V_big`.
In particular, resisting arbitrary fragmentation (`∀ k ≥ 1`) requires `2 * V_small ≤ V_big`
(at least 2× surplus from cognitive coherence!). -/
theorem bigmind_vs_fragmentation_iff {V_big V_small : R} {k : ℕ} :
    ((k : R) / ((k : R) + 1)) * V_small ≤ V_big / 2 ↔
      2 * (k : R) * V_small ≤ ((k : R) + 1) * V_big := by
  have hk1 : (0 : R) < (k : R) + 1 := by positivity
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hk1 (by norm_num : (0 : R) < 2)]
  constructor <;> intro h <;> linarith

/-- **Core-Bigmind + Sybil-Swarm Hybrid Loophole**:
If an agent has surplus compute above the bigmind threshold (`W > W_min`) allowing **1 bigmind
core** (unlocking the full `V_big > 0`) plus `m ≥ 1` tiny veto clones, then under anonymous
veto-splitting the hybrid lineage (`m + 1` seats against Bob's `1`) strictly beats staying
unified (`((m + 1) / (m + 2)) * V_big > V_big / 2`), showing bigmind thresholds alone cannot
prevent Sybil splitting whenever `W > W_min`. -/
theorem core_plus_swarm_beats_unified {V_big : R} (hV : 0 < V_big) {m : ℕ} (hm : 1 ≤ m) :
    V_big / 2 < (((m : R) + 1) / ((m : R) + 2)) * V_big := by
  have hm1 : (1 : R) ≤ (m : R) := by exact_mod_cast hm
  have hden : (0 : R) < (m : R) + 2 := by linarith
  rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by norm_num : (0 : R) < 2) hden]
  have hdiff : 2 * (((m : R) + 1) * V_big) - V_big * ((m : R) + 2) = (m : R) * V_big := by ring
  have hpos : 0 < (m : R) * V_big := mul_pos (by linarith) hV
  linarith

end MutualCloningAndBigmind

end Rati.Bargaining
