/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupBlindTarget
import Rati.LogicalInduction.UniversalGroupLearn
import Rati.LogicalInduction.UniversalGroupTable

/-!
# One quote a day, two ways to publish

Each world can pay any signed amounts in `[-1, 1]` within one band
of claims and pays zero outside it. The bands are 0–3, 4–15, 16–63,
and so on. The target quotes 1/2, 1/8, 1/32, ... on successive bands.

The scan identifies safe targets. Publishing the latest reply for each
claim separately produces an unsafe market even on exact replies to
this target. Publishing complete bands works for every safe target
and permits adversarial errors up to `2^(-n)` on day `n`.
-/

namespace LogicalProbeExamples

open Rati.LogicalInduction Universal Groups Finset

def band (j : ℕ) := j.log2 / 2
def boundary (k : ℕ) := 2 ^ (2 * k)
def release (j : ℕ) := boundary (band j + 1)
def evidence := stream ℚ (oneBlock band)
def price (j : ℕ) := Blind.weight ℚ (band j)
def reply (n : ℕ) := price (Refresh.slot n)

#guard (List.range 9).map Refresh.slot = [0, 0, 1, 1, 0, 1, 2, 2, 2]
#guard [0, 3, 4, 15, 16].map price = [1/2, 1/2, 1/8, 1/8, 1/32]
#guard (List.range 4).map (Refresh.table reply 7) = [1/2, 1/2, 1/2, 0]
#guard ((List.range 20).map (Refresh.cost reply)).sum = 2

-- Round four reads claims 0–3 on days 16–19 and publishes them on day 25.
#guard (List.range 4).map (readDate 4) = [16, 17, 18, 19]
#guard (List.range 4).map (decode release reply 24) = [0, 0, 0, 0]
#guard (List.range 4).map (decode release reply 25) = [1/2, 1/2, 1/2, 1/2]
#guard [4, 15, 16].map (decode release reply 289) = [1/8, 1/8, 0]

theorem identifies : (Refresh.coordinates ℚ).Identifies evidence eval :=
  Groups.identifies (full_oneBlock band)

private theorem late (j : ℕ) : j < release j := by
  unfold release boundary band
  exact Nat.lt_log2_self.trans_le (Nat.pow_le_pow_right (by decide) (by omega))

theorem target_safe : IsLogicalInductorStream evidence eval Set.univ (fun _ => price) := by
  have finite (k : ℕ) : ∃ m, ∀ j, band j = k → j < m :=
    ⟨boundary (k + 1), fun j eq => by simpa [release, eq] using late j⟩
  exact li_of_centered (Blind.center finite (fun j => (abs_of_pos (Blind.positive (band j))).le))

theorem exact_replies : (Refresh.coordinates ℚ).truthful (fun _ => price) = reply := by
  funext i
  rw [Probe.truthful_eq]
  simp [Refresh.coordinates, Probe.scan, Probe.questions, reply, Refresh.slot]

/-- The claims from `4^k` through `4^(k+1)-1` always add 3/2 to the
sum of absolute prices. Claim zero contributes the initial 1/2. -/
theorem price_sum (k : ℕ) :
    ∑ j ∈ range (boundary k), |price j| = 1/2 + (k : ℚ) * (3/2) := by
  induction k with
  | zero => norm_num [boundary, price, Blind.weight, band]
  | succ k ih =>
    have next : boundary (k + 1) = boundary k * 4 := by
      rw [boundary, Nat.mul_succ, pow_add]
      rfl
    have same (j) (hj : j ∈ Ico (boundary k) (boundary (k + 1))) : band j = k := by
      obtain ⟨lo, hi⟩ := mem_Ico.mp hj
      have pos : 0 < boundary k := by
        unfold boundary
        positivity
      have ne : j ≠ 0 := (pos.trans_le lo).ne'
      have a : 2 * k ≤ j.log2 := (Nat.le_log2 ne).mpr lo
      have b : j.log2 < 2 * (k + 1) := lt_of_not_ge fun h => hi.not_ge ((Nat.le_log2 ne).mp h)
      unfold band
      omega
    have add : ∑ j ∈ Ico (boundary k) (boundary (k + 1)), |price j| = 3/2 := by
      apply Eq.trans (b := ∑ _j ∈ Ico (boundary k) (boundary (k + 1)), Blind.weight ℚ k)
      · exact sum_congr rfl fun j hj => by rw [price, same j hj, abs_of_pos (Blind.positive k)]
      rw [sum_const, nsmul_eq_mul, Nat.card_Ico,
        show boundary (k + 1) - boundary k = 3 * boundary k by omega]
      unfold boundary Blind.weight
      push_cast
      rw [div_pow, one_pow, pow_succ]
      field_simp
    rw [← sum_range_add_sum_Ico _ (show boundary k ≤ boundary (k + 1) by omega),
      ih, add, Nat.cast_succ]
    ring

/-- Total movement before the first query of the next band. -/
theorem movement (k : ℕ) :
    ∑ i ∈ range (Nat.pair (boundary k) 0), Refresh.cost reply i = 1/2 + (k : ℚ) * (3/2) := by
  rw [← exact_replies, table_cost, price_sum]

theorem latest_unsafe :
    ¬ IsLogicalInductorStream evidence eval Set.univ (Refresh.table reply) := by
  rw [← exact_replies]
  intro safe
  obtain ⟨_, B, bound⟩ := (table_safe_iff (full_oneBlock band) target_safe).mp safe
  obtain ⟨k, big⟩ := exists_nat_gt B
  have cap := bound (boundary k)
  rw [price_sum] at cap
  linarith [Nat.cast_nonneg (α := ℚ) k]

theorem latest_fails :
    ¬ (Refresh.coordinates ℚ).Decodes evidence eval Refresh.table := by
  intro dec
  apply latest_unsafe
  rw [← exact_replies]
  exact (dec.2 _ target_safe _ ((Refresh.valid ℚ).accepts _)).1

/-- Each world touches a single release round, however large its band. -/
theorem reconstructs :
    (Refresh.coordinates ℚ).Decodes evidence eval (decode release) := by
  apply Groups.decodes (K := 1) ⟨_, full_oneBlock band 0⟩ late
  intro F mem
  rw [show release = (fun k => boundary (k + 1)) ∘ band from rfl, ← image_image]
  exact card_image_le.trans mem

theorem recovered :
    IsLogicalInductorStream evidence eval Set.univ (decode release reply) ∧
      Approaches evidence eval (fun _ => price) (decode release reply) := by
  rw [← exact_replies]
  exact reconstructs.2 _ target_safe _ ((Refresh.valid ℚ).accepts _)

end LogicalProbeExamples
