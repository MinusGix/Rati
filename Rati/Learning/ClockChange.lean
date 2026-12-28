/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RestartSupport

/-! # Changing the clock for a predictable target

The bound on each new clock increment need only hold eventually.
The multiplicative constant and the start time can depend on the path.
-/

noncomputable section
namespace Rati.Learning.Tube
open Filter Set Real
open scoped Topology

variable {Y S T D U V W Z : ℕ → ℝ} {p q : ℕ → Prop} {a b c x y ε : ℝ}
variable {R : ℕ → ℝ} {C K L t u d s : ℝ} {f : ℝ → ℝ}

/-- The increments of U are eventually dominated by those of T. -/
def ClockBound (U T : ℕ → ℝ) :=
  ∃ L > (0 : ℝ), ∀ᶠ n in atTop, U (n + 1) - U n ≤ L * (T (n + 1) - T n)

theorem ClockBound.nat (h : ClockBound U T) (ht : Monotone T) :
    ∃ L : ℕ, ∀ᶠ n in atTop, U (n + 1) - U n ≤ L * (T (n + 1) - T n) := by
  obtain ⟨K, _, he⟩ := h
  obtain ⟨L, hl⟩ := exists_nat_gt K
  exact ⟨L, he.mono fun n hn => hn.trans (mul_le_mul_of_nonneg_right hl.le
    (sub_nonneg.mpr (ht (Nat.le_succ n))))⟩

theorem ClockBound.interval (h : ClockBound U T) :
    ∃ L > (0 : ℝ), ∀ᶠ i in atTop, ∀ n ≥ i, U n - U i ≤ L * (T n - T i) := by
  obtain ⟨L, hl, he⟩ := h
  obtain ⟨j, hj⟩ := eventually_atTop.mp he
  refine ⟨L, hl, ?_⟩
  filter_upwards [eventually_ge_atTop j] with i hi n hn
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih => linarith only [ih, hj n (hi.trans hn)]

theorem ClockBound.windows (h : ClockBound U T) (C : ℝ) :
    ∃ m : ℕ, ∀ᶠ i in atTop, ∀ n ≥ i, T n ≤ T i + C → U n ≤ U i + m := by
  obtain ⟨L, hl, he⟩ := h.interval
  obtain ⟨m, hm⟩ := exists_nat_gt (L * C)
  refine ⟨m, ?_⟩
  filter_upwards [he] with i hi n hn hh
  exact sub_le_iff_le_add'.mp ((hi n hn).trans ((mul_le_mul_of_nonneg_left
    (sub_le_iff_le_add'.mpr hh) hl.le).trans hm.le))

theorem SlowDrift.change (h : SlowDrift D U) (ht : ClockBound U T) : SlowDrift D T := by
  intro C _ ε he
  obtain ⟨m, hm⟩ := ht.windows C
  filter_upwards [hm, h (m + 1) (by positivity) ε he] with i hi hh n hn hv
  exact hh n hn (by linarith only [hi n hn hv])

/-- The score is measured at information t and the target at u.
The latter advances by at most L times the former at each step. -/
def pacedValue (f : ℝ → ℝ) (K L a s t u : ℝ) :=
  exp (penalty (K * L) * a ^ 2 * t) * bump (a * (s - f u))

theorem paced_inside (ha : 0 < a) (hv : 0 < pacedValue f K L a s t u) :
    |s - f u| < 1 / a := by
  rw [pacedValue, mul_pos_iff_of_pos_left (exp_pos _), bump_pos, abs_mul, abs_of_pos ha,
    mul_comm] at hv
  exact (lt_div_iff₀ ha).mpr hv

theorem Curve.paced_pair (hf : Curve K f) (hl : 0 ≤ L) (ha : 1 ≤ a)
    (he : (2 * (K * L) + 4) * |a * d| ≤ 1 / 4) (hv : |y| ≤ L * d ^ 2) (s t u : ℝ) :
    2 * pacedValue f K L a s t u ≤ pacedValue f K L a (s + d) (t + d ^ 2) (u + y) +
      pacedValue f K L a (s - d) (t + d ^ 2) (u + y) := by
  have hp := zero_lt_one.trans_le ha
  have hh : |a * (f (u + y) - f u)| ≤ K * L * (a * d) ^ 2 := by
    rw [abs_mul, abs_of_pos hp]
    have hu := hf.lip (u + y) u
    rw [add_sub_cancel_left] at hu
    refine (mul_le_mul_of_nonneg_left (hu.trans
      (mul_le_mul_of_nonneg_left hv hf.nonneg)) hp.le).trans ?_
    rw [mul_pow, ← mul_assoc K, mul_left_comm a]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
      (le_self_pow₀ ha (by decide : (2 : ℕ) ≠ 0)) (sq_nonneg _)) (mul_nonneg hf.nonneg hl)
  have h := step (mul_nonneg hf.nonneg hl) hh he (a * (s - f u))
  rw [show a * (s - f u) + a * d - a * (f (u + y) - f u) =
    a * (s + d - f (u + y)) by ring,
    show a * (s - f u) - a * d - a * (f (u + y) - f u) =
    a * (s - d - f (u + y)) by ring] at h
  unfold pacedValue
  rw [← mul_add, show penalty (K * L) * a ^ 2 * (t + d ^ 2) =
    penalty (K * L) * a ^ 2 * t + penalty (K * L) * (a * d) ^ 2 by ring,
    exp_add, mul_assoc (exp _), mul_left_comm 2]
  exact mul_le_mul_of_nonneg_left h (exp_pos _).le

end Rati.Learning.Tube
