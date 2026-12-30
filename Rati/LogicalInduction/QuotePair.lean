/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.LogicalInduction.QuoteAverage
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# How long can the order of two workloads matter?

With two rows, the difference of their scores is a scalar feedback
variable. For squared row separation Q between zero and one, an
interior least squares weight p, and zero tolerance, the training
weight reported after T iterations is at most

  p + (1 - p) (1 - (1 - Q)^T) / (T Q).

Priority for the first row attains the bound. The bound decreases with
the horizon. No assumption about convergence of an optimizer is needed.
-/

public section

namespace Rati.LogicalInduction.QuoteDescent.Pair

open Finset

variable {k : ℕ} (A : Fin 2 → Fin (k + 1) → ℚ) (v : Fin (k + 1) → ℚ)

@[expose] def blend (x : ℚ) (j : Fin (k + 1)) := x * A 0 j + (1 - x) * A 1 j

@[expose] def separation := energy fun j => A 0 j - A 1 j

@[expose] def along := ∑ j, (v j - A 1 j) * (A 0 j - A 1 j)

theorem along_blend (x : ℚ) : along A (blend A x) = x * separation A := by
  simp only [along, blend, separation, energy, mul_sum]
  exact sum_congr rfl fun _ _ => by ring

variable (rule : Blend) (u : Fin (k + 1) → ℚ)

def share (i : Fin 2) : ℚ :=
  match rule with
  | .priority => portion (raw A u) i
  | .proportional => raw A u i * (max 1 (mass A u))⁻¹

theorem share_one : ∑ i, share A rule u i = 1 := by
  cases rule with
  | priority =>
    simp only [share, sum_portion (raw A u) (fun _ => le_max_left ..)]
    exact min_eq_left (one_le_mass A u)
  | proportional =>
    simp only [share, ← sum_mul, max_eq_right (one_le_mass A u)]
    exact mul_inv_cancel₀ (zero_lt_one.trans_le (one_le_mass A u)).ne'

theorem as_blend : prediction rule A u = blend A (share A rule u 0) := by
  have second := share_one A rule u
  rw [Fin.sum_univ_two] at second
  have e : share A rule u 1 = 1 - share A rule u 0 := by linarith only [second]
  funext j
  rw [blend, ← e]
  have mix : prediction rule A u j = ∑ i : Fin 2, share A rule u i * A i j := by
    cases rule with
    | priority => rfl
    | proportional =>
      simp only [prediction, share, sum_mul]
      exact sum_congr rfl fun i _ => mul_right_comm _ _ _
  rw [mix, Fin.sum_univ_two]

def gap := score A u 0 - score A u 1

theorem gap_eq : gap A u = ∑ j, u j * (A 0 j - A 1 j) := by
  simp only [gap, score, mul_sub, sum_sub_distrib]

private theorem raw_le_one : raw A u 0 ≤ 1 := by
  rw [raw]
  exact max_le zero_le_one (by linarith only [score_le_peak A u 0])

theorem share_le_raw : share A rule u 0 ≤ raw A u 0 := by
  cases rule with
  | priority => exact min_le_left ..
  | proportional =>
    exact mul_le_of_le_one_right (le_max_left ..) (inv_le_one_of_one_le₀ (le_max_left ..))

theorem priority_first : share A .priority u 0 = raw A u 0 := by
  have h : before (raw A u) 0 = 0 := by simp [before]
  rw [share, portion, h, sub_zero, max_eq_right zero_le_one, min_eq_left (raw_le_one A u)]

theorem raw_first (lo : -1 ≤ gap A u) (hi : gap A u ≤ 0) :
    raw A u 0 = 1 + gap A u := by
  have e : peak A u = score A u 1 := by
    have le := sub_nonpos.mp hi
    change score A u 0 ≤ score A u 1 at le
    change max (score A u 0) (max (score A u 1) (score A u 0)) = _
    rw [max_eq_left le, max_eq_right le]
  rw [raw, e, add_sub_assoc, max_eq_right (by unfold gap at lo; linarith only [lo])]
  rfl

/-- The two scores differ by a one-dimensional cumulative error. -/
theorem update_gap :
    gap A (fun j => u j + step rule A v 0 u j) =
      gap A u + along A v - share A rule u 0 * separation A := by
  rw [← along_blend, ← as_blend, gap_eq, gap_eq]
  simp only [along, step, zero_mul, sub_zero, ← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem share_le (lo : -1 ≤ gap A u) : share A rule u 0 ≤ 1 + gap A u := by
  refine (share_le_raw A rule u).trans ?_
  rw [raw]
  apply max_le
  · linarith only [lo]
  · unfold gap
    linarith only [score_le_peak A u 1]

def envelope (Q p : ℚ) (t : ℕ) := (p-1) * (1-(1-Q)^t)

variable {Q p : ℚ}

theorem envelope_bounds (size : 0 ≤ Q ∧ Q ≤ 1) (inside : 0 ≤ p ∧ p ≤ 1) (t : ℕ) :
    -1 ≤ envelope Q p t ∧ envelope Q p t ≤ 0 := by
  have h : 0 ≤ 1-Q := sub_nonneg.mpr size.2
  have hp : (1-Q)^t ≤ 1 := pow_le_one₀ h (sub_le_self 1 size.1)
  have hn := pow_nonneg h t
  unfold envelope
  exact ⟨by nlinarith only [inside.1, inside.2, hn],
    mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr inside.2) (sub_nonneg.mpr hp)⟩

theorem envelope_succ (Q p : ℚ) (t : ℕ) :
    envelope Q p (t + 1) = (1-Q) * envelope Q p t + (p-1) * Q := by
  rw [envelope, envelope, pow_succ]
  ring

variable (size : 0 < separation A ∧ separation A ≤ 1) (inside : 0 ≤ p ∧ p ≤ 1)
    (normal : along A v = p * separation A)

include size inside normal in
theorem gap_floor (t : ℕ) :
    envelope (separation A) p t ≤ gap A (state (step rule A v 0) t) ∧
    (rule = .priority → gap A (state (step rule A v 0) t) = envelope (separation A) p t) := by
  induction t with
  | zero => simp [envelope, gap, state, score]
  | succ t ih =>
    let now := state (step rule A v 0) t
    have ⟨low,high⟩ := envelope_bounds ⟨size.1.le,size.2⟩ inside t
    have lo : -1 ≤ gap A now := low.trans ih.1
    rw [state, update_gap, normal, envelope_succ]
    constructor
    · have a := mul_le_mul_of_nonneg_right (share_le A rule now lo) size.1.le
      have b := mul_le_mul_of_nonneg_left ih.1 (sub_nonneg.mpr size.2)
      change _ ≤ gap A now + _ - share A rule now 0 * _
      linarith only [a,b]
    · intro hr
      have equal : gap A now = envelope (separation A) p t := ih.2 hr
      have s : share A rule now 0 = 1 + gap A now := by
        conv_lhs => arg 2; rw [hr]
        rw [priority_first, raw_first A now lo (equal.trans_le high)]
      change gap A now + _ - share A rule now 0 * _ = _
      rw [s, equal]
      ring


theorem gap_average (T : ℕ) (pos : 0 < T) :
    gap A (state (step rule A v 0) T) =
      (T : ℚ) * (along A v - along A (average rule A v 0 T)) := by
  let f := step rule A v 0
  have ht : (0 : ℚ) < T := Nat.cast_pos.mpr pos
  have h (n : ℕ) (j) :
      state f n j = (n : ℚ) * v j -
        ∑ t ∈ range n, prediction rule A (state f t) j := by
    induction n with
    | zero => simp [state]
    | succ n ih =>
      rw [state, sum_range_succ, Nat.cast_succ]
      change state f n j + (v j - prediction rule A (state f n) j - 0 * _) = _
      rw [ih]
      ring
  rw [gap_eq, along, along, ← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [h T j, average]
  field_simp
  ring

/-- First-row weight when the first row takes priority. -/
@[expose] def ceiling (Q p : ℚ) (T : ℕ) : ℚ :=
  p + (1-p) * (1-(1-Q)^T) / ((T : ℚ)*Q)

include size inside normal in
theorem weight_bound (T : ℕ) (pos : 0 < T) :
    ∃ x : ℚ, 0 ≤ x ∧ x ≤ 1 ∧ average rule A v 0 T = blend A x ∧
      x ≤ ceiling (separation A) p T ∧ (rule = .priority → x = ceiling (separation A) p T) := by
  obtain ⟨w, hw, one, rep⟩ := average_mixture rule A v 0 T pos
  change Fin 2 → ℚ at w
  have total : ∑ i : Fin 2, w i = 1 := one
  rw [Fin.sum_univ_two] at total
  have b : average rule A v 0 T = blend A (w 0) := by
    funext j
    rw [rep, blend]
    change ∑ i : Fin 2, w i * A i j = _
    rw [Fin.sum_univ_two, show 1 - w 0 = w 1 by linarith only [total]]
  refine ⟨w 0, hw 0, by linarith only [hw 1, total], b, ?_⟩
  have bounds := gap_floor A v rule size inside normal T
  rw [gap_average A v rule T pos, b, along_blend, normal, envelope] at bounds
  have ht : 0 < (T : ℚ)*separation A := mul_pos (Nat.cast_pos.mpr pos) size.1
  unfold ceiling
  constructor
  · rw [← sub_le_iff_le_add', le_div_iff₀ ht]
    linarith only [bounds.1]
  · intro hp
    rw [← sub_eq_iff_eq_add', eq_div_iff ht.ne']
    linarith only [bounds.2 hp]

private theorem ceiling_sum (hQ : 0 < Q) (T : ℕ) :
    ceiling Q p T = p + (1-p) * ((∑ i ∈ range T, (1-Q)^i) / (T : ℚ)) := by
  have eq := geom_sum_mul_neg (1-Q) T
  rw [sub_sub_cancel] at eq
  rw [ceiling, ← eq, ← mul_assoc, mul_div_mul_right _ _ hQ.ne', mul_div_assoc]

theorem ceiling_anti (hQ : 0 < Q ∧ Q ≤ 1) (hp : p ≤ 1)
    {T S : ℕ} (pos : 0 < T) (later : T ≤ S) : ceiling Q p S ≤ ceiling Q p T := by
  induction S, later using Nat.le_induction with
  | base => exact le_rfl
  | succ S le ih =>
    refine le_trans ?_ ih
    rw [ceiling_sum hQ.1, ceiling_sum hQ.1]
    refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr hp)) _
    have hs : (0 : ℚ) < S := Nat.cast_pos.mpr (pos.trans_le le)
    rw [sum_range_succ, Nat.cast_succ, div_le_div_iff₀ (by linarith only [hs]) hs]
    have e : (S : ℚ) * (1 - Q)^S ≤ ∑ i ∈ range S, (1-Q)^i := by
      have h := sum_le_sum (s := range S) fun _ hi => pow_le_pow_of_le_one
        (sub_nonneg.mpr hQ.2) (sub_le_self _ hQ.1.le) (mem_range.mp hi).le
      simpa only [sum_const, card_range, nsmul_eq_mul] using h
    linarith only [e]

theorem ceiling_le (hQ : 0 < Q ∧ Q ≤ 1) (hp : p ≤ 1) (T : ℕ) :
    ceiling Q p T ≤ p + (1-p) / ((T : ℚ)*Q) := by
  refine add_le_add_right (div_le_div_of_nonneg_right ?_
    (mul_nonneg (Nat.cast_nonneg _) hQ.1.le)) _
  exact mul_le_of_le_one_right (sub_nonneg.mpr hp)
    (sub_le_self _ (pow_nonneg (sub_nonneg.mpr hQ.2) _))

end Rati.LogicalInduction.QuoteDescent.Pair
