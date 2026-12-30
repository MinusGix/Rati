/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveTraderDeadlines

/-!
# Planning against a sequence of unrelated deadlines

Round `t` of the plan has duration proportional to `2^t`. It pursues the
largest target of exponent at most `t` due by `2^(t+1)`. This handles
ties and reversals in the original deadlines. Budget the round by the
ratio of available time to chosen target. The same target can appear
many times but only once at each ratio.
-/

namespace Rati.LogicalInduction.Universal.Effective.Diagonal.Game.Plan

open Finset

variable {T : ℕ → ℕ} {C r k t : ℕ}

def best (T : ℕ → ℕ) (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => if T (n + 1) ≤ b then n + 1 else best T b n

def index (T : ℕ → ℕ) (t : ℕ) : ℕ := best T (2^(t+1)) t

def ratio (T : ℕ → ℕ) (t : ℕ) : ℕ := 2^(t - index T t)

def bits (T : ℕ → ℕ) (C t : ℕ) : ℕ := (2*C + 2) * ratio T t

def cost (T : ℕ → ℕ) (C t : ℕ) : ℚ := (1 / 2 : ℚ) ^ bits T C t

theorem ratio_pos (T : ℕ → ℕ) (t : ℕ) : 0 < ratio T t := Nat.pow_pos (by decide)

private theorem best_spec (T : ℕ → ℕ) (b n : ℕ) :
    best T b n ≤ n ∧ (best T b n = 0 ∨ T (best T b n) ≤ b) ∧
      ∀ k ≤ n, T k ≤ b → k ≤ best T b n := by
  induction n with
  | zero => simp [best]
  | succ n ih =>
    rw [best]
    split
    · next h => exact ⟨le_rfl, .inr h, fun _ h _ => h⟩
    · next h =>
      refine ⟨ih.1.trans (Nat.le_succ n), ih.2.1, fun k le due => ih.2.2 k ?_ due⟩
      exact Nat.le_of_lt_succ (lt_of_le_of_ne le (fun eq => h (by subst k; exact due)))

theorem index_le (T : ℕ → ℕ) (t : ℕ) : index T t ≤ t := (best_spec T _ t).1

theorem covered (le : k ≤ t) (due : T k ≤ 2 ^ (t + 1)) : k ≤ index T t :=
  (best_spec T _ t).2.2 k le due

theorem ratio_mul (T : ℕ → ℕ) (t : ℕ) : ratio T t * 2^(index T t) = 2^t :=
  Nat.pow_sub_mul_pow 2 (index_le T t)

/-- There is at most one extra round at a given ratio which pursues the
default target in the absence of any deadline. -/
theorem count (few : Sparse T C) (pos : 0 < r) (I : Finset ℕ)
    (fixed : ∀ i ∈ I, ratio T i = r) : I.card ≤ 2^(C * (2*r)) + 1 := by
  have inj : Set.InjOn (index T) I := by
    intro i hi j hj eq
    apply Nat.pow_right_injective (by decide : 2 ≤ 2)
    change 2^i = 2^j
    rw [← ratio_mul T i, ← ratio_mul T j, fixed i hi, fixed j hj, eq]
  let J := I.image (index T)
  have due (k : ℕ) (hk : k ∈ J.erase 0) : T k ≤ 2*r * 2^k := by
    obtain ⟨ne, h⟩ := mem_erase.mp hk
    obtain ⟨t, ht, rfl⟩ := mem_image.mp h
    have le := ((best_spec T (2^(t+1)) t).2.1).resolve_left ne
    rw [← fixed _ ht, mul_assoc, ratio_mul, ← pow_succ']
    exact le
  have upper := few (2*r) (by omega) _ due
  rw [← card_image_of_injOn inj]
  exact (card_le_card (show J ⊆ insert 0 (J.erase 0) by
    intro j hj
    by_cases eq : j = 0 <;> simp [eq, hj])).trans
      ((card_insert_le ..).trans (Nat.add_le_add_right upper 1))

private theorem tranche (few : Sparse T C) (pos : 0 < r) (I : Finset ℕ)
    (fixed : ∀ i ∈ I, ratio T i = r) :
    ∑ i ∈ I, cost T C i ≤ (1/2 : ℚ)^r := by
  let b := C * (2*r)
  have count' : (I.card : ℚ) ≤ (2 : ℚ)^(b+r) := by
    have one : 1 ≤ 2^b := Nat.one_le_pow _ _ (by decide)
    have le : 2^b + 1 ≤ 2^(b+r) := by
      apply le_trans _ (Nat.pow_le_pow_right (by decide : 0 < 2) (show b+1 ≤ b+r by omega))
      rw [pow_succ]
      omega
    exact_mod_cast (count few pos I fixed).trans le
  calc
    ∑ i ∈ I, cost T C i = ∑ _i ∈ I, (1/2 : ℚ)^(b+r+r) := by
      apply sum_congr rfl
      intro i hi
      dsimp [cost, bits, b]
      rw [fixed i hi]
      congr 1
      ring
    _ = (I.card : ℚ) * (1/2 : ℚ)^(b+r+r) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ (2 : ℚ)^(b+r) * (1/2 : ℚ)^(b+r+r) :=
      mul_le_mul_of_nonneg_right count' (by positivity)
    _ = _ := by
      rw [pow_add _ (b+r) r, ← mul_assoc, ← mul_pow]
      norm_num

private theorem geometric (n : ℕ) : ∑ i ∈ range n, (1/2 : ℚ)^(i+1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ (1/2 : ℚ) (_+1), ← sum_mul]
    linarith

/-- One unit pays for the risk allocated to all rounds together. -/
theorem budget (few : Sparse T C) (n : ℕ) : ∑ i ∈ range n, cost T C i ≤ 1 := by
  let g (i : ℕ) := ratio T i - 1
  have fits (i : ℕ) (hi : i ∈ range n) : g i ∈ range (2^n) := by
    have le : ratio T i ≤ 2^n :=
      Nat.pow_le_pow_right (by decide) ((Nat.sub_le _ _).trans (mem_range.mp hi).le)
    have p := ratio_pos T i
    exact mem_range.mpr (by unfold g; omega)
  rw [← sum_fiberwise_of_maps_to fits]
  apply le_trans _ (geometric (2^n))
  apply sum_le_sum
  intro j _
  apply tranche few (Nat.succ_pos j)
  intro i hi
  have eq := (mem_filter.mp hi).2
  have pos := ratio_pos T i
  unfold g at eq
  omega

/-- The first `t` rounds use geometrically increasing windows. -/
def start (C t : ℕ) : ℕ := 4 * (2*C + 3) * (2^t - 1)

def height (T : ℕ → ℕ) (t : ℕ) : ℕ := 2^(index T t + 1)

theorem window (C t : ℕ) :
    start C (t + 1) - start C t = 4 * (2*C + 3) * 2^t := by
  have p : 0 < 2^t := by positivity
  rw [start, start, ← Nat.mul_sub, pow_succ]
  congr 1
  omega

theorem increasing (C : ℕ) : StrictMono (start C) := by
  apply strictMono_nat_of_lt_succ
  intro t
  have h := window C t
  have : 0 < 4 * (2*C + 3) * 2^t := by positivity
  omega

theorem duration (T : ℕ → ℕ) (C t : ℕ) :
    2 * height T t * (bits T C t + 1) ≤ start C (t+1) - start C t := by
  have p := ratio_pos T t
  have le : bits T C t + 1 ≤ (2*C + 3) * ratio T t := by
    unfold bits
    rw [show 2*C + 3 = 2*C + 2 + 1 by omega, Nat.succ_mul (2*C + 2)]
    omega
  apply le_trans (Nat.mul_le_mul_left _ le)
  rw [window, ← ratio_mul T t, height, pow_succ]
  exact le_of_eq (by ring)

theorem deadline (C : ℕ) (le : 2 ^ t ≤ T k) : start C (t+1) ≤ 8 * (2*C + 3) * T k := by
  rw [start, pow_succ]
  calc
    _ ≤ 4 * (2*C + 3) * (T k * 2) :=
      Nat.mul_le_mul_left _ ((Nat.sub_le _ 1).trans (Nat.mul_le_mul_right 2 le))
    _ = _ := by ring

end Rati.LogicalInduction.Universal.Effective.Diagonal.Game.Plan
