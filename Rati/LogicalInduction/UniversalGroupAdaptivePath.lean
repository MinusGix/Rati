/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveStages

/-!
# A safe path of successive forced retirements

Each stage lasts through the certified date. Its last day and the next
stage each cost at least a halving of the reserve. The target only
changes on those transitions, so the total variation telescopes.
The resulting market approaches zero even in relative units.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

variable {ask publish : Code} (ok : Prepared ask publish) {i k : ℕ}

/-- The accumulated actual price history at the start of stage `k`. -/
noncomputable def stage : ℕ → Past :=
  Nat.rec ⟨0, fun _ => 0⟩ fun _ h => h.extend ok

theorem next (k : ℕ) : stage ok (k + 1) = (stage ok k).extend ok := rfl

theorem times : StrictMono (fun k => (stage ok k).time) :=
  strictMono_nat_of_lt_succ fun k => (stage ok k).grows ok

theorem ends : StrictMono (fun k => (stage ok (k + 1)).time) :=
  fun _ _ lt => times ok (Nat.succ_lt_succ lt)

noncomputable def owner (i : ℕ) := intervalIndex (ends ok) i

private theorem owner_le : owner ok i ≤ k ↔ i < (stage ok (k + 1)).time :=
  intervalIndex_le (ends ok) i k

private theorem from_start (lo : (stage ok k).time ≤ i) : k ≤ owner ok i := by
  apply le_of_not_gt
  intro lt
  have le := (times ok).monotone (show owner ok i + 1 ≤ k from lt)
  exact ((owner_le ok).mp le_rfl).not_ge (le.trans lo)

private theorem owner_at (lo : (stage ok k).time ≤ i) (hi : i < (stage ok (k + 1)).time) :
    owner ok i = k := le_antisymm ((owner_le ok).mpr hi) (from_start ok lo)

private theorem after (i : ℕ) : (stage ok (owner ok i)).time ≤ i := by
  rcases eq : owner ok i with _ | k
  · exact Nat.zero_le _
  exact le_of_not_gt fun lt => (Nat.not_succ_le_self k) (eq.symm.trans_le ((owner_le ok).mpr lt))

private theorem before (i : ℕ) : i ≤ (stage ok (owner ok i)).finish ok :=
  Nat.le_of_lt_succ ((owner_le ok).mp le_rfl)

/-- A single target agreeing with each successive finite history. -/
noncomputable def market (i : ℕ) : ℕ → ℚ := (stage ok (owner ok i)).quote ok i

private noncomputable def reserve (i : ℕ) := (stage ok (owner ok i)).reserve ok i

theorem agrees (k : ℕ) (i : ℕ) (hi : i < (stage ok k).time) :
    market ok i = (stage ok k).market i := by
  induction k with
  | zero => exact (Nat.not_lt_zero _ hi).elim
  | succ k ih =>
    rw [next, Past.extend]
    dsimp only
    split
    · exact ih ‹_›
    rw [market, owner_at ok (le_of_not_gt ‹_›) hi]

private theorem near (i : ℕ) : Within (worlds.atDay i) eval 0 (market ok i) (reserve ok i) :=
  (stage ok (owner ok i)).near ok (before ok i)

/-- All price changes happen on days where at least half the reserve disappears. -/
private theorem drop_or_equal (i : ℕ) :
    (market ok i = market ok (i + 1) ∧ reserve ok i = reserve ok (i + 1)) ∨
      reserve ok (i + 1) ≤ reserve ok i / 2 := by
  let k := owner ok i
  let h := stage ok k
  have lo : h.time ≤ i := after ok i
  have hi : i ≤ h.finish ok := before ok i
  rcases hi.eq_or_lt with last | early
  · right
    have t : (stage ok (k + 1)).time = i + 1 := congrArg Nat.succ last.symm
    have later : owner ok (i + 1) = k + 1 :=
      owner_at ok t.le (t.symm.trans_lt (times ok (Nat.lt_succ_self (k + 1))))
    change reserve ok (i + 1) ≤ h.reserve ok i / 2
    have done : h.reserve ok i = 2 * amount h.time := ite_eq_right last.not_lt
    rw [reserve, later, done]
    apply ((stage ok (k + 1)).cap ok _).trans
    have falls : amount (stage ok (k + 1)).time ≤ amount h.time / 4 :=
      (amount_anti (h.grows ok)).trans_eq (amount_next _)
    linarith only [falls]
  have same : owner ok (i + 1) = k :=
    owner_at ok (lo.trans (Nat.le_succ i)) (Nat.succ_lt_succ early)
  unfold market reserve
  rw [same]
  rcases (show i + 1 ≤ h.finish ok from early).eq_or_lt with last | still
  · right
    change h.reserve ok (i + 1) ≤ h.reserve ok i / 2
    rw [Past.reserve, Past.reserve, ite_eq_right last.not_lt, ite_eq_left early]
    linarith
  left
  change h.quote ok i = h.quote ok (i + 1) ∧ h.reserve ok i = h.reserve ok (i + 1)
  simp only [Past.quote, Past.reserve, ite_eq_left early, ite_eq_left still, and_self]

private theorem variation : FiniteVariation worlds eval (market ok) := by
  let a := reserve ok
  have pos (i) : 0 < a i := (stage ok _).positive ok i
  have cost : FiniteCost (fun i => 3 * (a i - a (i + 1))) := by
    refine ⟨fun i => mul_nonneg (by norm_num) (sub_nonneg.mpr ?_), 3 * a 0, fun n => ?_⟩
    · rcases drop_or_equal ok i with h | h
      · exact h.2.ge
      exact h.trans (half_le_self (pos i).le)
    rw [← mul_sum, sum_range_sub']
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (pos n).le) (by norm_num)
  apply variation_of_steps (m := 0) cost
  intro i _
  rcases drop_or_equal ok i with same | fall
  · rw [same.1]
    exact Within.refl _ _ _ (cost.1 i)
  have later : Within (worlds.atDay i) eval 0 (market ok (i + 1)) (reserve ok (i + 1)) :=
    fun _ _ nn width => near ok _ _ _ nn (width.mono (worlds.anti (Nat.le_succ i)))
  apply ((near ok i).symm.trans later).mono
  unfold a
  linarith only [fall]

theorem safe : IsLogicalInductorStream worlds eval Set.univ (market ok) := by
  refine unrestricted_iff.mpr ⟨fun i => finiteUpside_of_bounded
    (fun j => ⟨1, fun _ hw => boxes.cube i _ hw j⟩), ⟨0, 3, by norm_num, fun i _ => ?_⟩,
    variation ok⟩
  apply centered (near ok i)
  apply ((stage ok (owner ok i)).cap ok i).trans
  linarith only [amount_small (stage ok (owner ok i)).time]

theorem approaches_zero : Approaches worlds eval (market ok) 0 := by
  intro ε pos
  obtain ⟨k, tiny⟩ := exists_pow_lt_of_lt_one (div_pos pos (show (0 : ℚ) < 4 by norm_num))
    (show (1 / 4 : ℚ) < 1 by norm_num)
  refine ⟨(stage ok k).time, fun i hi => (near ok i).symm.mono ?_⟩
  apply ((stage ok (owner ok i)).cap ok i).trans
  have large : k ≤ (stage ok (owner ok i)).time :=
    ((times ok).id_le _).trans ((times ok).monotone (from_start ok hi))
  have bound : amount (stage ok (owner ok i)).time ≤ (1 / 4 : ℚ) ^ k :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (large.trans (Nat.le_add_right ..))
  linarith only [bound, tiny]

/-- The completed forecast assigns a nonzero price to some silent
coordinate at arbitrarily late dates on this very same market. -/
theorem mistakes (m : ℕ) :
    ∃ i ≥ m, ∃ j, (∀ w ∈ worlds.atDay i, w j = 0) ∧
      read publish (transcript ask (market ok)) i j ≠ 0 :=
  ⟨(stage ok m).finish ok, ((times ok).id_le m).trans ((stage ok m).finish_ge ok),
    (stage ok m).mistake ok (agrees ok (m + 1))⟩

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
