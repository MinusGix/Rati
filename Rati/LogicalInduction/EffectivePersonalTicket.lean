/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectivePersonal

/-!
# A single horizon in the joint price calculation

The open balance is restarted at one unit of gain or when the
discount is too large for this horizon. On the other dates the full
weight of the account enters the price calculation. This keeps the
opening capital bounded without requiring a uniform bound on all
horizons.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Personal

open Existence Adaptive Reader Finset
open Horizon (scale scale_pos scale_le)

variable {i n : ℕ} {a b d : ℚ}

theorem total_weight (n : ℕ) : ∑ i ∈ range n, weight i ≤ 1 := by
  suffices ∑ i ∈ range n, weight i ≤ 1 - scale n by linarith only [this, scale_pos n]
  induction n with
  | zero => norm_num [scale]
  | succ n ih =>
    rw [sum_range_succ, weight, show scale (n+1) = scale n * (1/8) from pow_succ ..]
    linarith only [ih, scale_pos n]

/-- A summary of one budgeted account at one candidate row. -/
structure Ticket where
  before : Balance
  after : Balance
  carry : ℚ
  close : ℚ

namespace Ticket

variable {t : Ticket}

def debit (t : Ticket) := max 0 (-t.carry)

theorem debit_nn (t : Ticket) : 0 ≤ t.debit := le_max_left ..

def reaction (i : ℕ) (d : ℚ) (t : Ticket) := weight i * fade i d * t.close

def bill (i : ℕ) (d : ℚ) (t : Ticket) :=
  prior i * fade i d * (t.after.mean - t.before.mean)

def Reset (i : ℕ) (d : ℚ) (t : Ticket) : Prop :=
  scale i / 16 < d ∨ 1 ≤ t.after.mean

instance (i : ℕ) (d : ℚ) (t : Ticket) : Decidable (t.Reset i d) := by unfold Reset; infer_instance

structure Valid (i : ℕ) (a b : ℚ) (t : Ticket) : Prop where
  funded : t.before.funded
  small : t.before.mean ≤ 1
  safe : t.after.funded
  upper : t.close ≤ t.after.top + 3
  balance : a + b ≤ scale i / 8 →
    8 * scale i * (t.after.mean - t.before.mean) =
      scale i * a * (t.after.bottom - t.after.top - t.before.bottom + t.before.top) +
        (a + b) * (t.close - t.carry)

namespace Valid

variable (ok : t.Valid i a b) (ha : Box a) (hb : Box b)

include ok ha hb

private theorem raw (small : a + b ≤ scale i / 8) :
    8 * scale i * (t.after.mean - t.before.mean) ≤
      (a + b) * (t.close + 2 * (t.after.mean + 3) + 8 + t.debit) := by
  have shift : scale i * a ≤ a + b := by
    linarith only [mul_le_of_le_one_left ha.1 (scale_le i), hb.1]
  have diff : t.after.bottom - t.after.top - t.before.bottom + t.before.top ≤
      2 * (t.after.mean + 3) + 8 := by
    have h := ok.small
    unfold Balance.mean at *
    linarith only [h, ok.funded.1, ok.safe.2]
  have nn : 0 ≤ 2 * (t.after.mean + 3) + 8 := by
    unfold Balance.mean
    linarith only [ok.safe.1, ok.safe.2]
  have paid := mul_le_mul diff shift (mul_nonneg (scale_pos i).le ha.1) nn
  have loss : -t.carry ≤ t.debit := le_max_right ..
  linarith only [ok.balance small, paid, mul_le_mul_of_nonneg_left loss (add_nonneg ha.1 hb.1)]

private theorem cash (small : a + b ≤ scale i / 8) :
    t.after.mean + 3 ≤ 8 + t.debit / 32 := by
  have up : t.close ≤ 2 * (t.after.mean + 3) := by
    unfold Balance.mean
    linarith only [ok.upper, ok.safe.1]
  have nn : 0 ≤ 4 * (t.after.mean + 3) + 8 + t.debit := by
    unfold Balance.mean
    linarith only [ok.safe.1, ok.safe.2, t.debit_nn]
  have cap := mul_le_mul_of_nonneg_right small nn
  apply le_of_mul_le_mul_left _ (scale_pos i)
  linarith only [ok.raw ha hb small, cap, mul_le_mul_of_nonneg_left up (add_nonneg ha.1 hb.1),
    mul_nonneg (scale_pos i).le t.debit_nn, scale_pos i,
    mul_le_mul_of_nonneg_left ok.small (scale_pos i).le]

theorem high :
    reaction i (a + b) t ≤ weight i * (16 + t.debit / 16) := by
  have pos : 0 ≤ 16 + t.debit / 16 := by linarith only [t.debit_nn]
  unfold reaction
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (weight_pos i).le
  by_cases small : a + b ≤ scale i / 8
  · have cap := ok.cash ha hb small
    have upper : t.close ≤ 16 + t.debit / 16 := by
      unfold Balance.mean at cap
      linarith only [ok.upper, ok.safe.1, cap]
    exact (mul_le_mul_of_nonneg_left upper (fade_box i _).1).trans
      (mul_le_of_le_one_left pos (fade_box i _).2)
  rw [fade_zero (le_of_not_ge small), zero_mul]
  exact pos

theorem gain :
    8 * bill i (a + b) t ≤
      (a + b) * (reaction i (a + b) t + weight i * (24 + 17 / 16 * t.debit)) := by
  have pos := weight_pos i
  have nn := add_nonneg ha.1 hb.1
  have extra : 0 ≤ 24 + 17 / 16 * t.debit := by linarith only [t.debit_nn]
  unfold bill prior reaction
  by_cases small : a + b ≤ scale i / 8
  · have paid : 8 * scale i * (t.after.mean - t.before.mean) ≤
        (a + b) * (t.close + (24 + 17 / 16 * t.debit)) := by
      linarith only [ok.raw ha hb small,
        mul_le_mul_of_nonneg_left (ok.cash ha hb small) nn]
    obtain ⟨nnf, one⟩ := fade_box i (a + b)
    linarith only [mul_le_mul_of_nonneg_left paid (mul_nonneg pos.le nnf),
      mul_le_mul_of_nonneg_right one (mul_nonneg (mul_nonneg nn pos.le) extra)]
  rw [fade_zero (le_of_not_ge small)]
  simpa using mul_nonneg nn (mul_nonneg pos.le extra)

end Valid

/-- Amount reserved for each reset. The opening account may be
discarded on a day when its priority is being phased out. -/
def due (i : ℕ) (d : ℚ) (t : Ticket) : ℚ :=
  if t.Reset i d then prior i else 0

def next (i : ℕ) (d : ℚ) (t : Ticket) : ℚ :=
  if t.Reset i d then 0 else t.after.mean

theorem due_nn (i : ℕ) (d : ℚ) (t : Ticket) : 0 ≤ t.due i d := by
  unfold due
  split
  · exact (prior_pos _).le
  exact le_rfl

theorem expense (ok : t.Valid i a b) (ha : Box a) (hb : Box b) :
    prior i * (t.next i (a + b) - t.before.mean) + t.due i (a + b) ≤
      t.bill i (a + b) + 64 * weight i * (a + b) := by
  unfold next due bill
  have pp := (prior_pos i).le
  by_cases small : a + b ≤ scale i / 16
  · rw [fade_one small, mul_one]
    have nn := mul_nonneg (mul_nonneg (by norm_num : (0 : ℚ) ≤ 64) (weight_pos i).le)
      (add_nonneg ha.1 hb.1)
    split
    next reset =>
      have high := reset.resolve_left small.not_gt
      linarith only [mul_le_mul_of_nonneg_left high pp, nn]
    linarith only [nn]
  have big := lt_of_not_ge small
  have yes : t.Reset i (a + b) := .inl big
  rw [ite_eq_left yes, ite_eq_left yes]
  have low {u : Balance} (safe : u.funded) : -3 ≤ u.mean := by
    unfold Balance.mean
    linarith only [safe.1, safe.2]
  obtain ⟨nnf, one⟩ := fade_box i (a + b)
  have short : prior i * 4 ≤ 64 * weight i * (a + b) := by
    unfold prior
    linarith only [mul_le_mul_of_nonneg_left big.le (weight_pos i).le]
  linarith only [short, mul_le_mul_of_nonneg_left (low ok.funded)
    (mul_nonneg pp (sub_nonneg.mpr one)), mul_le_mul_of_nonneg_left (low ok.safe)
    (mul_nonneg pp nnf)]

end Ticket

end Rati.LogicalInduction.Universal.Effective.Corner.Personal
