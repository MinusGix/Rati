/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveHandoffCapital

/-!
# A stage cannot persist forever

On an unchanged stage the auxiliary account is fixed. A positive lower
bound for the first threshold of this stage therefore suffices. Under a
common upper bound on core capital the score would decrease by a fixed
positive amount per restart. Hence advances occur at arbitrarily high
stages, contradicting any uniform bound on the stakes seen at advances.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Handoff

private theorem no_descent {x : ℕ → ℚ} {d : ℚ} (pos : 0 < d)
    (low : ∀ n, 0 < x n) (decreases : ∀ n, x (n + 1) + d ≤ x n) : False := by
  have cost (n : ℕ) : x n + n * d ≤ x 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, decreases n]
  obtain ⟨n, big⟩ := exists_nat_gt (x 0 / d)
  linarith only [cost n, low n, (div_lt_iff₀ pos).mp big]

/-- No common bound for auxiliary capital over all stages is assumed. -/
theorem progress (a : ℕ → Account) (g : ℕ → Amounts) (up : ℕ → Prop) (t : ℕ → ℚ)
    (good : ∀ r, (a r).Good) (ok : ∀ r, Result (a r) (g r) (up r) (t r))
    (next : ∀ r, a (r + 1) = (a r).close (g r) (up r)) {B : ℚ}
    (left : ∀ r, (a r).gross .left ≤ B) (right : ∀ r, (a r).gross .right ≤ B)
    (peak : ∀ r, up r → Relay.stake (a r).stage ≤ B)
    (floor : ∀ k, ∃ c : ℚ, 0 < c ∧ ∀ r, (a r).stage = k → c ≤ t r) : False := by
  have bp := ((good 0).pos .left).trans_le (left 0)
  have later (n : ℕ) : ∃ r ≥ n, up r := by
    by_contra! stay
    have same (d : ℕ) : (a (n + d)).stage = (a n).stage := by
      induction d with
      | zero => rfl
      | succ d ih =>
        rw [← Nat.add_assoc, next]
        simpa only [Account.close, ite_eq_right (stay _ (Nat.le_add_right n d))] using ih
    obtain ⟨c, cp, threshold⟩ := floor (a n).stage
    let z : ℚ := 1 / (4 * (1 + 2 * B))
    have zp : 0 < z := by unfold z; positivity
    refine no_descent (d := z * c / 16) (by positivity)
      (fun d => (good (n + d)).score_pos) (fun d => ?_)
    have le := threshold _ (same d)
    have mult : z * c ≤ (a (n + d)).ζ * t (n + d) :=
      mul_le_mul ((good _).ζ_low (left _) (right _)) le cp.le (good _).ζ_pos.le
    have gain := (good _).restart (ok (n + d)) (cp.trans_le le) (stay _ (Nat.le_add_right n d))
    rw [← Nat.add_assoc, next]
    exact le_trans (add_le_add_right (div_le_div_of_nonneg_right mult (by norm_num)) _) gain
  have mono : Monotone (fun n => (a n).stage) :=
    monotone_nat_of_le_succ fun n => by
      rw [next]
      exact (Account.stages ..).1
  have reach (k : ℕ) : ∃ r, up r ∧ k ≤ (a r).stage := by
    induction k with
    | zero =>
      obtain ⟨r, _, advance⟩ := later 0
      exact ⟨r, advance, Nat.zero_le _⟩
    | succ k ih =>
      obtain ⟨r, advance, le⟩ := ih
      obtain ⟨s, after, more⟩ := later (r + 1)
      refine ⟨s, more, le_trans ?_ (mono after)⟩
      change k + 1 ≤ (a (r + 1)).stage
      rw [next]
      simpa only [Account.close, ite_eq_left advance] using Nat.succ_le_succ le
  obtain ⟨k, big⟩ := exists_nat_gt B
  obtain ⟨r, advance, le⟩ := reach k
  have cap := peak r advance
  unfold Relay.stake at cap
  linarith only [cap, big, Nat.cast_le (α := ℚ) |>.mpr le]

end Rati.LogicalInduction.Universal.Effective.Corner.Handoff
