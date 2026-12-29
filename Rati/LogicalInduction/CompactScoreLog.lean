/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactScorePartition
import Rati.LogicalInduction.BranchLog

/-!
# Three regimes for converging price paths

Every diagonal quote is strictly between zero and one and tends
uniformly to one over the allowed paths. Vary only the base of a
logarithm. Below four every path is safe. At sixteen and above no
path is safe. In between some are safe and no finite team can
recognize exactly which ones.
-/

namespace Rati.LogicalInduction.Compact

open Finset

open Universal

namespace Score

open Profile OpenFrontier Effective
open Diagonal (orders discount mark)

variable {f g : ℕ → ℚ} {w : ℕ → ℕ → ℚ} {i j k m n : ℕ}
  {u v : Bits} {P Q : Path}

namespace Logarithmic

variable {b : ℕ}

/-- Row i and column j specify a positive maximal discount. -/
def width (b n : ℕ) : ℚ :=
  (1 / 2 : ℚ) ^ (n.unpair.1 + 1 + Nat.log b (n.unpair.2 + 1))

theorem width_pos (b n : ℕ) : 0 < width b n := by unfold width; positivity

theorem width_lt (b n : ℕ) : width b n < 1 := by
  unfold width
  exact pow_lt_one₀ (by norm_num) (by norm_num) (by omega)

def band (b : ℕ) : Band where
  lo t := width b t ^ 2
  hi := width b
  low _ := sq_nonneg _
  le t := by
    rw [sq]
    exact mul_le_of_le_one_right (width_pos _ _).le (width_lt b t).le
  high t := (width_lt b t).le

theorem interior (hp : P ∈ (band b).allowed) (n : ℕ) :
    0 < P n n ∧ P n n < 1 := by
  have lo : 0 < (band b).lo n := pow_pos (width_pos b n) _
  have hi : (band b).hi n < 1 := width_lt b n
  have one := lo.trans_le (hp.2 n).1
  have two := ((hp.2 n).2).trans_lt hi
  unfold discount at one two
  constructor <;> linarith only [one, two]

theorem vanishes (hb : 2 ≤ b) {ε : ℚ} (pos : 0 < ε) :
    ∃ N, ∀ n ≥ N, ∀ P ∈ (band b).allowed, |P n n - 1| < ε := by
  obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one pos (show (1 / 2 : ℚ) < 1 by norm_num)
  let bound := (range k).sup (fun i => Nat.pair i (b ^ k))
  refine ⟨bound + 1, fun n late P hp => ?_⟩
  have enough : k ≤ n.unpair.1 + 1 + Nat.log b (n.unpair.2 + 1) := by
    by_contra! bad
    have row : n.unpair.1 ∈ range k := mem_range.mpr (by omega)
    have col := (Nat.log_lt_iff_lt_pow hb (Nat.succ_ne_zero n.unpair.2)).mp
      (show Nat.log b (n.unpair.2 + 1) < k by omega)
    have le : Nat.pair n.unpair.1 (b ^ k) ≤ bound :=
      le_sup (f := fun i => Nat.pair i (b ^ k)) row
    have lt := Nat.pair_lt_pair_right n.unpair.1 (show n.unpair.2 < b ^ k by omega)
    rw [Nat.pair_unpair] at lt
    omega
  rw [abs_sub_comm, abs_of_pos (sub_pos.mpr (interior hp n).2)]
  exact lt_of_le_of_lt ((hp.2 n).2.trans
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) enough)) small

private theorem rescale {a : ℚ} (pos : 0 < a) :
    FiniteCost (fun j => a * f j) ↔ FiniteCost f := by
  refine ⟨fun ok => ?_, fun ok => ok.scale pos.le⟩
  simpa only [inv_mul_cancel_left₀ pos.ne'] using ok.scale (inv_pos.mpr pos).le

theorem row_cost (hb : 2 ≤ b) (i d : ℕ) :
    FiniteCost (fun j => ((band b).room (Nat.pair i j)) ^ d) ↔ b < 4 ^ d := by
  let c := ((1 / 4 : ℚ) ^ (i + 1)) ^ d
  have eq (j) : ((band b).room (Nat.pair i j)) ^ d =
      c * (1 / 4 : ℚ) ^ (d * Nat.log b (j + 1)) := by
    simp only [Band.room, band, width, Nat.unpair_pair]
    rw [← pow_mul _ _ 2, Nat.mul_comm _ 2, pow_mul _ 2, show (1 / 2 : ℚ)^2 = 1 / 4 by norm_num,
      pow_add, mul_pow, ← pow_mul _ (Nat.log b (j + 1)) d, Nat.mul_comm (Nat.log _ _)]
  simp only [eq]
  rw [rescale (by unfold c; positivity : 0 < c)]
  exact Branching.Preview.scaled_log_cost_iff ℚ hb d

theorem best (hb : 2 ≤ b) (i : ℕ) :
    Pass (route i) (band b).base ↔ b < 16 := by
  rw [route_iff (f := (band b).base) (fun _ => sq_nonneg _)]
  exact row_cost hb i 2

theorem worst (hb : 2 ≤ b) (i : ℕ) :
    FiniteCost (fun j => (band b).room (Nat.pair i j)) ↔ b < 4 := by
  simpa using row_cost hb i 1

theorem some_safe (hb : 2 ≤ b) :
    (∃ P ∈ (band b).allowed, Protects bits bitPayoff (tests route) P) ↔ b < 16 := by
  rw [Band.exists_iff _ route_valid]
  exact ⟨fun ok => (best hb 0).mp (ok 0), fun lt i => (best hb i).mpr lt⟩

theorem all_safe (hb : 2 ≤ b) :
    (∀ P ∈ (band b).allowed, Protects bits bitPayoff (tests route) P) ↔ b < 4 := by
  rw [Band.all_iff _ route_valid]
  have law (i) : Pass (route i) (band b).room ↔ b < 4 :=
    (route_iff (fun _ => sq_nonneg _) i).trans (worst hb i)
  exact ⟨fun ok => (law 0).mp (ok 0), fun lt i => (law i).mpr lt⟩

theorem compress_iff (hb : 2 ≤ b) :
    Compress route (band b).allowed ↔ b < 4 ∨ 16 ≤ b := by
  rw [Band.compress_iff _ route_valid, route_basis,
    ← Band.exists_iff _ route_valid, some_safe hb]
  constructor
  · intro ok
    by_cases lt : b < 16
    · obtain ⟨k, yes⟩ := ok lt
      exact .inl ((worst hb k).mp (yes k le_rfl))
    exact .inr (le_of_not_gt lt)
  rintro (small | large) lt
  · exact ⟨0, fun i _ => (worst hb i).mpr small⟩
  exact (large.not_gt lt).elim

end Logarithmic

end Score

end Rati.LogicalInduction.Compact
