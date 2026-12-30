/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderReserve

/-!
# How often can one trader match the best known horizon?

For each dyadic target, count it if its deadline is within a factor `r`
of the target. The number of such targets is at most exponential in `r`.
The estimate covers every finite subfamily. No common bound on the
dates or computability assumption is needed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game

open Finset

variable {f : Rule} {k r m : ℕ} {H L : ℚ} {I : Finset ℕ}

/-- At most exponentially many dyadic targets have a given time budget per
unit of target. This formulation also handles completely irregular deadlines. -/
def Sparse (T : ℕ → ℕ) (C : ℕ) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ I : Finset ℕ, (∀ k ∈ I, T k ≤ r * 2^k) → I.card ≤ 2^(C*r)

theorem Reserve.opening (h : Reserve f H L) (large : 1 < H) : L ≤ 1 :=
  h [] (by simp [Valid]) (by simpa only [Below] using large)

private theorem doubling (m : ℕ) (pos : 0 < m) :
    (1 + (4 : ℚ) / ((m : ℚ) * 8)) ^ m ≤ 2 := by
  let a := (4 : ℚ) / ((m : ℚ) * 8)
  have mp : (1 : ℚ) ≤ m := by exact_mod_cast pos
  have ap : 0 < a := by unfold a; positivity
  have au : a ≤ 1 := (div_le_iff₀ (by positivity : 0 < (m : ℚ) * 8)).mpr (by linarith)
  have step : (m : ℚ) * a = 1/2 := by
    unfold a
    field_simp
    ring
  have two : 1 ≤ 2 * (1 + -a) ^ m := by
    linarith only [one_add_mul_le_pow (by linarith : -2 ≤ -a) m, step]
  have prod : (1 + a) ^ m * (1 + -a) ^ m ≤ 1 := by
    rw [← mul_pow]
    apply pow_le_one₀ <;> nlinarith
  apply le_of_mul_le_mul_right _ (by linarith : 0 < (1 + -a) ^ m)
  exact prod.trans two

private theorem growth (hk : 3 ≤ k) (r : ℕ) :
    (1 / (2 : ℚ) ^ (8*r)) * (1 + 4 / 2^k) ^ (r * 2^k) ≤ 1 := by
  let m := 2^(k - 3)
  have split : 2^k = m * 8 := by
    unfold m
    exact (Nat.pow_sub_mul_pow 2 hk).symm
  have split' : (2 : ℚ)^k = (m : ℚ) * 8 := by exact_mod_cast split
  rw [one_div, inv_mul_le_iff₀ (by positivity), mul_one, split', split, mul_comm r,
    mul_assoc, pow_mul]
  exact pow_le_pow_left₀ (by positivity) (doubling m (by unfold m; positivity)) _

private theorem skip (start : ∀ j ∈ I, k ≤ j) (m : ℕ) :
    I.card ≤ #{j ∈ I | k + m ≤ j} + m := by
  have count := card_filter_add_card_filter_not (s := I) (fun j => k + m ≤ j)
  have cover : {j ∈ I | ¬ k + m ≤ j} ⊆ Ico k (k + m) := by
    intro j h
    obtain ⟨mem, lt⟩ := mem_filter.mp h
    exact mem_Ico.mpr ⟨start _ mem, not_le.mp lt⟩
  rw [← count]
  exact Nat.add_le_add_left ((card_le_card cover).trans (by simp)) _

/-- Consecutive groups of `8*r` possible exponents cost one reserve of
`2^(-8*r)` each. Choosing the least remaining exponent allows gaps. -/
private theorem pack (safe : Solvent 1 f) (pos : 0 < r) (large : 3 ≤ k)
    (start : ∀ j ∈ I, k ≤ j) (hit : ∀ j ∈ I, Forces 1 f (2 ^ j) (r * 2 ^ j)) :
    Reserve f (2^k) (I.card / ((8*r : ℕ) * (2 : ℚ)^(8*r))) := by
  induction I using Finset.strongInductionOn generalizing k with
  | _ I ih =>
    rcases I.eq_empty_or_nonempty with rfl | ne
    · simpa using safe.zero_reserve (2^k)
    let j := I.min' ne
    have mem : j ∈ I := min'_mem _ _
    have min : ∀ i ∈ I, j ≤ i := fun _ h => min'_le _ _ h
    have high := large.trans (start j mem)
    let m := 8*r
    have mp : 0 < m := by unfold m; omega
    let J := {i ∈ I | j + m ≤ i}
    have sub : J ⊂ I := filter_ssubset.mpr ⟨j, mem, by omega⟩
    have future := ih J sub (k := j + m) (by omega) (fun _ h => (mem_filter.mp h).2)
      (fun _ h => hit _ (mem_filter.mp h).1)
    have level : (2 : ℚ) ≤ 2^j :=
      le_self_pow₀ (by norm_num) (by omega)
    have small := future.opening (one_lt_pow₀ (by norm_num) (by omega))
    let ε := 1 / (2 : ℚ) ^ m
    have eq : (2 : ℚ)^(j+m) = 2^j / ε := by rw [pow_add]; simp [ε]
    rw [eq] at future
    have res := (Reserve.step safe level small
      (by unfold ε; positivity : 0 < ε) future (hit _ mem) (growth high r)).mono
        (pow_le_pow_right₀ (by norm_num) (start j mem))
    intro s valid low
    apply le_trans _ (res _ valid low)
    change (I.card : ℚ) / (m * (2 : ℚ)^m) ≤ J.card / (m * (2 : ℚ)^m) + 1 / (2 : ℚ)^m
    have count : (I.card : ℚ) ≤ J.card + (m : ℚ) := by exact_mod_cast skip min m
    field_simp
    linarith

private theorem exponential (pos : 0 < r) :
    8 * r * 2^(8*r) + 3 ≤ 2^(12*r) := by
  have exp : 8*r + 3 ≤ 2^(4*r) := by
    induction r with
    | zero => omega
    | succ r ih =>
      by_cases zero : r = 0
      · subst r
        decide
      have := ih (by omega)
      rw [Nat.mul_succ 4, pow_add]
      omega
  calc
    _ ≤ (8*r + 3) * 2^(8*r) := by
      rw [Nat.add_mul]
      have : 0 < 2^(8*r) := by positivity
      omega
    _ ≤ 2^(4*r) * 2^(8*r) := Nat.mul_le_mul_right _ exp
    _ = _ := by rw [← pow_add]; congr 1; omega

/-- A fixed trader can meet the horizon benchmark to within a factor `r`
on at most `2^(12*r)` distinct dyadic scales. -/
theorem deadlines (safe : Solvent 1 f) (pos : 0 < r)
    (hit : ∀ j ∈ I, Forces 1 f (2 ^ j) (r * 2 ^ j)) :
    I.card ≤ 2^(12*r) := by
  let J := {j ∈ I | 3 ≤ j}
  have reserve := pack (I := J) safe pos (le_refl 3) (fun _ h => (mem_filter.mp h).2)
    (fun _ h => hit _ (mem_filter.mp h).1)
  have count : (J.card : ℚ) ≤ ((8*r : ℕ) : ℚ) * 2^(8*r) :=
    (div_le_one (by positivity)).mp (reserve.opening (by norm_num))
  have bound : J.card ≤ 8*r * 2^(8*r) := by exact_mod_cast count
  exact (skip (I := I) (k := 0) (fun _ _ => Nat.zero_le _) 3).trans
    ((Nat.add_le_add_right bound 3).trans (exponential pos))

/-- Deadlines for the peaks `2^k`, up to one common multiplicative
slowdown. All the guarantees must be met by one solvent rule. -/
def Anytime (T : ℕ → ℕ) : Prop :=
  ∃ (f : Rule) (c : ℕ), 0 < c ∧ Solvent 1 f ∧ ∀ k, Forces 1 f (2^k) (c * T k)

theorem Anytime.sparse {T : ℕ → ℕ} (win : Anytime T) : ∃ C, Sparse T C := by
  obtain ⟨f, c, pos, safe, hit⟩ := win
  refine ⟨12*c, fun r hr I fast => ?_⟩
  rw [Nat.mul_assoc]
  apply deadlines safe (Nat.mul_pos pos hr)
  intro j hj
  apply (hit j).relax le_rfl
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left c (fast _ hj)

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game
