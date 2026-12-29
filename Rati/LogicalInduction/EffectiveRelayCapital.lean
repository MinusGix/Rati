/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelayBlock

/-!
# Two self-financing accounts

Each account trades at half its own opening capital. Either one can
lose on a given block. A restart increases the product of the two
capitals by a positive factor depending only on the stage. On a stage
change the two losses have a common geometric bound. Thus neither
account needs a transfer from the other.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Adaptive Reader Finset

theorem level_first (k i : ℕ) : level k 0 ≤ level k i := by
  have high : 1 ≤ ratio k := le_trans (by norm_num) (large_ratio k)
  have sp := stake_pos k
  have fp := fee_pos k
  unfold level
  apply div_le_div_of_nonneg_left (by positivity) (one_pos.trans_le (one_le_pow₀ high))
  exact pow_le_pow_right₀ high (by omega)

namespace Tape

variable {k : ℕ} {u : Tape}

noncomputable def factor (u : Tape) (k : ℕ) (s : Bool) := 1 + u.net k s / 2

theorem Valid.low (ok : u.Valid k) (s : Bool) : 1 - fee k / 2 ≤ u.factor k s := by
  unfold factor
  linarith only [ok.reserve s]

theorem Valid.pos (ok : u.Valid k) (s : Bool) : 0 < u.factor k s := by
  linarith only [ok.low s, fee_le k]

theorem Valid.protect (ok : u.Valid k) :
    1 - fee k ≤ u.factor k false * u.factor k true := by
  have nn : 0 ≤ 1 - fee k / 2 := by linarith only [fee_le k]
  have bound := mul_le_mul (ok.low false) (ok.low true) nn (ok.pos false).le
  linarith only [bound, sq_nonneg (fee k)]

private theorem payment {x a b : ℚ} (pos : 0 < x) (small : x ≤ 1 / 4)
    (earn : 3 * x ≤ a) (risk : -x ≤ b) :
    1 + x / 2 ≤ (1 + a / 2) * (1 + b / 2) := by
  have bound := mul_le_mul (show 1 + 3 * x / 2 ≤ 1 + a / 2 by linarith only [earn])
    (show 1 - x / 2 ≤ 1 + b / 2 by linarith only [risk]) (by linarith only [small])
    (by linarith only [pos, earn])
  linarith only [pos, bound, mul_le_mul_of_nonneg_right small pos.le]

/-- If the block ends without a full sale then one of the two purchases
more than covers all losses on both sides, including the earlier dates. -/
theorem Valid.restart (ok : u.Valid k) (stay : ¬ u.Advance k) :
    1 + level k 0 / 8 ≤ u.factor k false * u.factor k true := by
  let i := u.stop k
  let t := level k i
  have step := ok i (u.inside k)
  have pos : 0 < t := level_pos k i
  have ff : level k 0 ≤ t := level_first k i
  have enough : t ≤ stake k * t := le_mul_of_one_le_left pos.le (one_le_stake k)
  have small : 4 * stake k * t ≤ fee k := level_le k i
  have left : (u i).quantity false * (u i).discount false - t / 16 ≤ u.net k false :=
    ok.last _
  have right : (u i).quantity true * (u i).discount true - t / 16 ≤ u.net k true :=
    ok.last _
  have purchase : (u i).quantity true = 1 ∨ (u i).quantity false = 1 := by
    by_contra! h
    exact stay (.inr ⟨fun e => stay (.inl e), h⟩)
  unfold factor
  rcases purchase with cur | later
  · rw [mul_comm]
    refine le_trans ?_ (payment (x := t / 4) (by positivity) ?_ ?_ ?_)
    · linarith only [ff]
    · linarith only [small, enough, fee_le k]
    · linarith only [pos, right, step.buyRight cur]
    linarith only [pos, left, step.costLeft]
  refine le_trans ?_ (payment (x := 5 / 2 * stake k * t) (by linarith only [pos, enough]) ?_ ?_ ?_)
  · linarith only [ff, enough, pos]
  · linarith only [small, enough, fee_le k, pos]
  · linarith only [pos, enough, left, step.buyLeft later]
  linarith only [pos, enough, right, step.costRight]

end Tape

structure Account where
  stage : ℕ
  scale : Bool → ℚ

namespace Account

def initial : Account := ⟨0, fun _ => 1⟩

open Classical in
noncomputable def close (a : Account) (u : Tape) : Account :=
  ⟨if u.Advance a.stage then a.stage + 1 else a.stage, fun s => a.scale s * u.factor a.stage s⟩

theorem stages (a : Account) (u : Tape) : (a.close u).stage ≤ a.stage + 1 := by
  simp only [close]
  split <;> omega

def product (a : Account) := a.scale false * a.scale true

def floor (k : ℕ) : ℚ := 1 / 2 + (1 / 2 : ℚ) ^ (k + 1)

def Good (a : Account) : Prop :=
  (∀ s, 0 < a.scale s) ∧ floor a.stage ≤ a.product

theorem start : initial.Good := by norm_num [Good, initial, product, floor]

variable {a : Account} {u : Tape}

theorem product_close (a : Account) (u : Tape) :
    (a.close u).product = a.product * (u.factor a.stage false * u.factor a.stage true) := by
  simp only [product, close]
  ring

theorem Good.low (h : a.Good) : 1 / 2 ≤ a.product :=
  (le_add_of_nonneg_right (by positivity : 0 ≤ (1 / 2 : ℚ) ^ (a.stage + 1))).trans h.2

theorem Good.restart (h : a.Good) (ok : u.Valid a.stage) (stay : ¬ u.Advance a.stage) :
    a.product + level a.stage 0 / 16 ≤ (a.close u).product := by
  rw [product_close]
  have bound := mul_le_mul_of_nonneg_left (ok.restart stay)
    (le_trans (by norm_num) h.low)
  linarith only [bound, mul_le_mul_of_nonneg_right h.low (level_pos a.stage 0).le]

theorem floor_next (k : ℕ) : floor (k+1) ≤ floor k * (1 - fee k) := by
  have split : floor (k+1) = floor k - fee k := by
    unfold floor fee
    rw [show k + 2 = (k + 1) + 1 by rfl, pow_succ _ (k + 1)]
    ring
  have small : floor k ≤ 1 := by
    rw [floor, pow_succ]
    linarith only [pow_le_one₀ (n := k) (by norm_num : (0 : ℚ) ≤ 1/2) (by norm_num)]
  linarith only [split, mul_le_mul_of_nonneg_right small (fee_pos k).le]

theorem Good.close (h : a.Good) (ok : u.Valid a.stage) : (a.close u).Good := by
  refine ⟨fun s => mul_pos (h.1 s) (ok.pos s), ?_⟩
  by_cases step : u.Advance a.stage
  · have next : (a.close u).stage = a.stage + 1 := by simp [Account.close, step]
    rw [next, product_close]
    exact (floor_next _).trans (mul_le_mul h.2 ok.protect
      (by linarith only [fee_le a.stage]) (le_trans (by norm_num) h.low))
  have still : (a.close u).stage = a.stage := by simp [Account.close, step]
  rw [still]
  linarith only [h.2, h.restart ok step, level_pos a.stage 0]

end Account
end Rati.LogicalInduction.Universal.Effective.Corner.Relay
