/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesGlobalConversations
import Rati.Condensation.ParityInteractiveCopiesFractionExample

/-!
# Three reply types above the last heavy mark
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
open Real Set Priority Priority.Diagonal TwoReader Rati.Learning Dialogue

open Disclosure

/-- The source determines the optimal coin. The evaluation prior
may replace a fraction c of the noisy-pair law by arbitrary mass. -/
structure LawData where
  n : Noise
  high : heavy.limit.p < n.p
  c : ℝ
  range : c ∈ Icc (0 : ℝ) 1

namespace LawData
variable (l : LawData)

def q := rate l.n
def t := 1-l.q
def s := 1-l.t*l.t
def a := (1-l.c)*((1-l.n.p)/2)
def b := (1-l.c)*(l.n.p/2)

/-- Residual between the unavoidable agreement weights on silence. -/
def tilt := l.a-l.t*l.t*(l.a+l.c)

theorem bit_lt : Disclosure.bit.limit.p < l.n.p := order_limits.2.2.1.trans l.high
theorem crossed : switchNoise.p < l.n.p := order_limits.1.trans (order_limits.2.1.trans l.bit_lt)
theorem qpos : 0 < l.q := (rate_mem l.n).1

theorem q_lt : l.q < heavy.limit.p := by
  have d : balanced heavy.limit = heavy.limit.p := sub_eq_zero.mp heavy.zero
  rw [q,after l.crossed.le,← d]
  exact balanced_strict _ l.high

theorem qmax : l.q ≤ 3/20 :=
  l.q_lt.le.trans (heavy.bracket.2.le.trans (by norm_num [Disclosure.hi]))

theorem small : Small l.q := Global.small l.crossed.le
theorem tmin : 17/20 ≤ l.t := by unfold t; linarith only [l.qmax]
theorem tpos : 0 < l.t := tail_pos l.small
theorem tmax : l.t < 1 := sub_lt_self _ l.qpos
theorem sum : l.q+l.t = 1 := by unfold t; ring
theorem c0 : 0 ≤ l.c := l.range.1
theorem a0 : 0 ≤ l.a := mul_nonneg (sub_nonneg.mpr l.range.2)
  (by linarith only [l.n.small])
theorem b0 : 0 ≤ l.b := mul_nonneg (sub_nonneg.mpr l.range.2)
  (div_nonneg l.n.pos.le (by norm_num))
theorem bpos : 0 < l.b ↔ l.c < 1 := by
  rw [b,mul_pos_iff_of_pos_right (half_pos l.n.pos),sub_pos]
theorem total : 2*l.a+2*l.b+l.c = 1 := by unfold a b; ring

theorem safe : l.b ≤ l.t*l.a := by
  have k : l.q < 1-2*l.n.p := rate_lt_corr l.n
  have e : l.n.p/2 ≤ l.t*((1-l.n.p)/2) := by
    unfold t
    linarith only [k,mul_pos l.qpos l.n.pos]
  unfold a b
  rw [mul_left_comm l.t]
  exact mul_le_mul_of_nonneg_left e (sub_nonneg.mpr l.range.2)

theorem ba : l.b ≤ l.a :=
  l.safe.trans (mul_le_of_le_one_left l.a0 l.tmax.le)

theorem s_eq : l.s = l.q*(1+l.t) := by unfold s t; ring

theorem tilt_le : l.tilt ≤ 2*(l.t*l.b) := by
  have d : l.q < l.n.p := l.q_lt.trans l.high
  have k : l.q*l.a ≤ l.t*l.b := by
    unfold a b t
    linarith only [mul_le_mul_of_nonneg_left d.le (sub_nonneg.mpr l.range.2)]
  have u : l.a*l.s ≤ 2*(l.t*l.b) := by
    rw [s_eq]
    linarith only [k,mul_le_mul_of_nonneg_left l.tmax.le (mul_nonneg l.qpos.le l.a0)]
  rw [s] at u
  unfold tilt
  linarith only [u,mul_nonneg (mul_nonneg l.tpos.le l.tpos.le) l.c0]

theorem late_modes {m : Mode} : Repeats l.n m ↔ m = .stop ∨ m = .both ∨ m = .rare := by
  refine ⟨fun a => ?_,?_⟩
  · rcases allowed_late l.bit_lt a with rfl|rfl|rfl|⟨_,p⟩
    · exact .inl rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr rfl)
    exact (l.high.not_ge p).elim
  rintro (rfl|rfl|rfl) <;> exact ⟨by decide,allowed_iff.mpr l.crossed.le⟩

end LawData

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies.Global.Late
