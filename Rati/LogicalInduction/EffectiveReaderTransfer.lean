/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius
import Rati.LogicalInduction.UniversalVanishing
import Rati.LogicalInduction.Worldless

/-!
# Transferring safety from a market to a reader of its prices

Blending with a fixed price that respects every day's payoff floors
preserves safety against each fixed schedule. A reader may execute a
different schedule provided that its cumulative profit stays within
a bounded error of the schedule at the blended prices.
-/

namespace Rati.LogicalInduction.Universal.Effective.Reader

open Finset Worldless

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {T T' : Trader Φ ℚ} {p : Φ → ℚ} {c B M : ℚ}

def blend (p : Φ → ℚ) (c : ℚ) (P : Market Φ ℚ) : Market Φ ℚ :=
  fun n j => (1 - c) * p j + c * P n j

private theorem cash (p : Φ → ℚ) (c : ℚ) (P : Market Φ ℚ) (T : Trader Φ ℚ) (n : ℕ) :
    outlay (blend p c P) T n = (1 - c) * value p (holdings T n) + c * outlay P T n := by
  have eq (i : ℕ) : blend p c P i = (1 - c) • p + c • P i := rfl
  simp only [outlay, eq, value_add_left, value_smul_left, sum_add_distrib,
    holdings, value_finset_sum, mul_sum]

/-- A downside limit at the blended prices bounds the cash advantage
of those prices on the cumulative portfolio at every live date. -/
theorem blend_advantage (pos : 0 < c) (le : c ≤ 1)
    (ref : ∀ n, Respects (W.atDay n) eval p)
    (risk : ∀ n, ∀ w ∈ W.atDay n, -B ≤ worldProfit (blend p c P) eval T w n)
    (n : ℕ) (w : World) (hw : w ∈ W.atDay n) :
    worldProfit (blend p c P) eval T w n - worldProfit P eval T w n ≤ (1 - c) * B / c := by
  have floor : -B + outlay (blend p c P) T n ≤ value p (holdings T n) := by
    apply ref n _ _ _ ⟨w, hw⟩
    intro v hv
    rw [← le_sub_iff_add_le, ← profit]
    exact risk n v hv
  rw [profit, profit, le_div_iff₀ pos]
  linarith only [cash p c P T n, mul_le_mul_of_nonneg_left floor (sub_nonneg.mpr le)]

/-- A one-sided uniform comparison suffices to transfer exploitation. -/
theorem exploits_of_gap (exploit : ExploitsStream W eval Q T')
    (bound : ∀ n, ∀ w ∈ W.atDay n,
      worldProfit Q eval T' w n - worldProfit P eval T w n ≤ M) :
    ExploitsStream W eval P T := by
  obtain ⟨⟨b, risk⟩, big⟩ := exploit
  refine ⟨⟨b + M, fun n w hw => ?_⟩, fun K => ?_⟩
  · linarith only [risk n w hw, bound n w hw]
  obtain ⟨n, w, hw, high⟩ := big (K + M)
  exact ⟨n, w, hw, by linarith only [high, bound n w hw]⟩

theorem blend_safe (pos : 0 < c) (le : c ≤ 1) (ref : ∀ n, Respects (W.atDay n) eval p)
    (safe : ¬ ExploitsStream W eval P T) : ¬ ExploitsStream W eval (blend p c P) T := by
  intro exploit
  obtain ⟨_, risk⟩ := exploit.1
  exact safe (exploits_of_gap exploit (blend_advantage pos le ref risk))

/-- Compare two arbitrary schedules on the same evidence stream. -/
theorem transfer (pos : 0 < c) (le : c ≤ 1) (ref : ∀ n, Respects (W.atDay n) eval p)
    (safe : ¬ ExploitsStream W eval P T)
    (close : ∃ M : ℚ, 0 ≤ M ∧ ∀ n, ∀ w ∈ W.atDay n,
      |worldProfit Q eval T' w n - worldProfit (blend p c P) eval T w n| ≤ M) :
    ¬ ExploitsStream W eval Q T' := by
  obtain ⟨M, _, bound⟩ := close
  intro exploit
  exact blend_safe pos le ref safe (exploits_of_gap (M := M) exploit
    (fun n w hw => (le_abs_self _).trans (bound n w hw)))

private theorem daily_bound (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b)
    (P : Market Φ ℚ) (T : Trader Φ ℚ) :
    ∃ d : ℕ → ℚ, (∀ n, 0 ≤ d n) ∧ ∀ n, ∀ w ∈ W.atDay n, |dayProfit P eval T w n| ≤ d n := by
  choose b hb using fun n => value_bounded bounded (T n)
  refine ⟨fun n => |b n| + |value (P n) (T n)|, fun n => by positivity, fun n w hw => ?_⟩
  rw [dayProfit, profit_value]
  exact (abs_sub ..).trans
    (add_le_add_left ((hb n w (W.anti (Nat.zero_le _) hw)).trans (le_abs_self _)) _)

/-- Arbitrary initial trades are harmless when every individual claim
has bounded payoff. Claim values, portfolio sizes and prices need no
common bound. -/
theorem close_of_tail {d : ℕ → ℚ}
    (bounded : ∀ j, ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b) (cost : FiniteCost d)
    (close : ∃ i, ∀ n ≥ i, ∀ w ∈ W.atDay n,
      |dayProfit Q eval T' w n - dayProfit P eval T w n| ≤ d n) :
    ∃ M : ℚ, 0 ≤ M ∧ ∀ n, ∀ w ∈ W.atDay n,
      |worldProfit Q eval T' w n - worldProfit P eval T w n| ≤ M := by
  obtain ⟨i, late⟩ := close
  obtain ⟨a, ha, first⟩ := daily_bound bounded Q T'
  obtain ⟨b, hb, second⟩ := daily_bound bounded P T
  let e (n : ℕ) := if i ≤ n then d n else a n + b n
  have total : FiniteCost e := by
    refine cost.of_eventually_le (fun n => ?_) ⟨i, fun n hn => (ite_eq_left hn).le⟩
    unfold e
    split
    · exact cost.1 n
    exact add_nonneg (ha n) (hb n)
  obtain ⟨M, cap⟩ := total.2
  refine ⟨M, by simpa using cap 0, fun n w hw => ?_⟩
  rw [worldProfit, worldProfit, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs ..).trans ((sum_le_sum ?_).trans (cap (n + 1)))
  intro k hk
  have live := W.anti (Nat.le_of_lt_succ (mem_range.mp hk)) hw
  unfold e
  split
  · exact late k ‹_› w live
  exact (abs_sub ..).trans (add_le_add (first k w live) (second k w live))

/-- After an arbitrary finite prefix, a daily profit error of at most
`(1 / 2) ^ n` suffices on date `n`. -/
theorem transfer_tail (pos : 0 < c) (le : c ≤ 1) (ref : ∀ n, Respects (W.atDay n) eval p)
    (safe : ¬ ExploitsStream W eval P T)
    (unit : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ eval w j ∧ eval w j ≤ 1)
    (close : ∃ i, ∀ n ≥ i, ∀ w ∈ W.atDay n,
      |dayProfit Q eval T' w n - dayProfit (blend p c P) eval T w n| ≤ (1 / 2 : ℚ) ^ n) :
    ¬ ExploitsStream W eval Q T' := by
  have bounded (j) : ∃ b : ℚ, ∀ w ∈ W.atDay 0, |eval w j| ≤ b :=
    ⟨1, fun w hw => (abs_of_nonneg (unit w hw j).1).trans_le (unit w hw j).2⟩
  have cost : FiniteCost (fun n => (1 / 2 : ℚ) ^ n) := by
    refine ⟨fun n => by positivity, 2, fun n => ?_⟩
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ']
      simp_rw [pow_succ, ← sum_mul]
      linarith
  exact transfer pos le ref safe (close_of_tail bounded cost close)

end Rati.LogicalInduction.Universal.Effective.Reader
