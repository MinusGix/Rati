/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryLink
import Rati.Learning.AffinityBound

/-!
# Multiplication of evidence through a single binary report

Reference distance controls a change in the probability of each
input bit. The factor of channel strength enters through the change
of output law, even when some possible outputs are arbitrarily rare.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real

variable {U Y : Type*} [Fintype U] [Fintype Y]
    {r p q : ProbDist U ℝ} {η : ℝ}

theorem bind_lower {V : Type*} [Fintype V] (G : Channel U V ℝ)
    (h : ∀ a, η * r a ≤ p a) (v : V) :
    η * r.bind G.kernel v ≤ p.bind G.kernel v := by
  rw [bind_apply, bind_apply, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h a) ((G a).nonneg v)

/-- A very rare answer has a correspondingly small absolute change
in probability. The bound is uniform over randomized tests. -/
theorem bit_change (G : Channel U Bool ℝ) (hr : ∀ a, 0 < r a) (b : Bool) :
    (p.bind G.kernel b - q.bind G.kernel b) ^ 2 ≤
      referenceDistance r p q * r.bind G.kernel b := by
  rw [bind_apply, bind_apply, bind_apply, ← Finset.sum_sub_distrib, referenceDistance]
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun a _ => div_nonneg (sq_nonneg _) (hr a).le
  · exact fun a _ => mul_nonneg (hr a).le ((G a).nonneg _)
  intro a _
  rw [← sub_mul, mul_pow, ← mul_assoc, div_mul_cancel₀ _ (hr a).ne']
  exact mul_le_mul_of_nonneg_left (by
    rw [sq]; exact mul_le_of_le_one_right ((G a).nonneg _) ((G a).le_one _)) (sq_nonneg _)

variable (G : Channel U Bool ℝ) (K : Channel Bool Y ℝ)

def transmit (p : ProbDist U ℝ) := (p.bind G.kernel).bind K.kernel

theorem output_difference (p q : ProbDist U ℝ) (y : Y) :
    transmit G K p y - transmit G K q y =
      (p.bind G.kernel true - q.bind G.kernel true) * (K true y - K false y) := by
  have e (v : ProbDist U ℝ) : v.bind G.kernel false = 1 - v.bind G.kernel true := by
    have h := (v.bind G.kernel).sum_eq_one
    rw [Fintype.sum_bool] at h
    linarith
  unfold transmit
  rw [bind_apply, bind_apply (q.bind _), Fintype.sum_bool, Fintype.sum_bool, e, e]
  ring

theorem output_square (hr : ∀ a, 0 < r a) (y : Y) :
    (transmit G K p y - transmit G K q y) ^ 2 * (K true y + K false y) ≤
      referenceDistance r p q * transmit G K r y * (K true y - K false y) ^ 2 := by
  have e : p.bind G.kernel false - q.bind G.kernel false =
      -(p.bind G.kernel true - q.bind G.kernel true) := by
    have a := (p.bind G.kernel).sum_eq_one
    have b := (q.bind G.kernel).sum_eq_one
    rw [Fintype.sum_bool] at a b
    linarith
  have a := bit_change (p := p) (q := q) G hr true
  have b := bit_change (p := p) (q := q) G hr false
  rw [e, neg_sq] at b
  rw [output_difference, mul_pow, mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  rw [transmit, bind_apply (r.bind _), Fintype.sum_bool, mul_add, mul_add,
    ← mul_assoc (referenceDistance _ _ _), ← mul_assoc (referenceDistance _ _ _) _ (K false y)]
  exact add_le_add (mul_le_mul_of_nonneg_right a ((K true).nonneg _))
    (mul_le_mul_of_nonneg_right b ((K false).nonneg _))

theorem distance_nonneg (r p q : ProbDist U ℝ) : 0 ≤ referenceDistance r p q :=
  Finset.sum_nonneg fun _ _ => div_nonneg (sq_nonneg _) (r.nonneg _)

theorem output_root_of_le (hr : ∀ a, 0 < r a) (hη : 0 < η) (y : Y)
    (h : η * transmit G K r y ≤ transmit G K p y + transmit G K q y) :
    η * (√(transmit G K p y) - √(transmit G K q y)) ^ 2 ≤
      referenceDistance r p q * ((K true y - K false y) ^ 2 / (K true y + K false y)) := by
  let P := transmit G K p y
  let Q := transmit G K q y
  let R := transmit G K r y
  have a : 0 ≤ P := (transmit G K p).nonneg _
  have b : 0 ≤ Q := (transmit G K q).nonneg _
  have u := distance_nonneg r p q
  have z := add_nonneg ((K true).nonneg y) ((K false).nonneg y)
  by_cases e : P = Q
  · change η * (√P - √Q) ^ 2 ≤ _
    rw [e, sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact mul_nonneg u (div_nonneg (sq_nonneg _) z)
  have hz : 0 < K true y + K false y := by
    refine z.lt_of_ne fun he => e (sub_eq_zero.mp ?_)
    unfold P Q
    rw [output_difference, show K true y = K false y by
      linarith only [he, (K true).nonneg y, (K false).nonneg y], sub_self, mul_zero]
  have s : 0 < (√P + √Q) ^ 2 := by
    by_cases h : 0 < P
    · positivity
    have : 0 < Q := b.lt_of_ne (fun t => e ((le_antisymm (not_lt.mp h) a).trans t))
    positivity
  have v : η * R ≤ (√P + √Q) ^ 2 := h.trans (by
    change P + Q ≤ _
    nlinarith only [Real.sq_sqrt a, Real.sq_sqrt b, mul_nonneg (sqrt_nonneg P) (sqrt_nonneg Q)])
  rw [← mul_div_assoc, le_div_iff₀ hz]
  apply le_of_mul_le_mul_right _ s
  calc
    _ = η * ((P - Q) ^ 2 * (K true y + K false y)) := by
      have w : P - Q = (√P - √Q) * (√P + √Q) := by
        rw [mul_comm, ← sq_sub_sq, sq_sqrt a, sq_sqrt b]
      change η * (√P - √Q) ^ 2 * _ * _ = _
      rw [w]
      ring
    _ ≤ _ := by
      have hm := output_square (p := p) (q := q) G K hr y
      have h₂ := mul_le_mul_of_nonneg_left v (mul_nonneg u (sq_nonneg (K true y - K false y)))
      change (P - Q)^2 * _ ≤ _ * R * _ at hm
      linarith only [mul_le_mul_of_nonneg_left hm hη.le, h₂]

theorem output_root (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a)
    (hη : 0 < η) (y : Y) :
    η * (√(transmit G K p y) - √(transmit G K q y)) ^ 2 ≤
      referenceDistance r p q * ((K true y - K false y) ^ 2 / (K true y + K false y)) :=
  output_root_of_le G K hr hη y ((bind_lower K (bind_lower G hp) y).trans
    (le_add_of_nonneg_right ((transmit G K q).nonneg y)))

theorem deficit_of_le (hr : ∀ a, 0 < r a) (hη : 0 < η)
    (v : ∀ y, η * transmit G K r y ≤ transmit G K p y + transmit G K q y) :
    η * (1 - bhattacharyya (transmit G K p) (transmit G K q)) ≤
      referenceDistance r p q * strength K := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun y _ =>
    output_root_of_le G K hr hη y (v y)
  rw [← Finset.mul_sum, sum_sq_sqrt_sub_eq, ← Finset.mul_sum] at h
  have e : ∑ y, (K true y - K false y)^2 / (K true y + K false y) = 2 * strength K := by
    rw [strength_formula, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by
      rw [← div_div, ← mul_div_assoc, mul_div_cancel₀ _ two_ne_zero]
  rw [e] at h
  linarith only [h]

/-- The Hellinger deficit is at most the product of the discrepancy
of the source records and the strength of the reporting link, up to
the reciprocal of the common share. -/
theorem deficit (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a) (hη : 0 < η) :
    η * (1 - bhattacharyya (transmit G K p) (transmit G K q)) ≤
      referenceDistance r p q * strength K :=
  deficit_of_le G K hr hη fun y => (bind_lower K (bind_lower G hp) y).trans
    (le_add_of_nonneg_right ((transmit G K q).nonneg y))

theorem affinity_bound (hr : ∀ a, 0 < r a) (hp : ∀ a, η * r a ≤ p a)
    (hq : ∀ a, η * r a ≤ q a) (hη : 0 < η) :
    exp (-(referenceDistance r p q * strength K) / η ^ 2) ≤
      bhattacharyya (transmit G K p) (transmit G K q) := by
  have a : η ≤ bhattacharyya (transmit G K p) (transmit G K q) :=
    affinity_lower (bind_lower K (bind_lower G hp)) (bind_lower K (bind_lower G hq)) hη
  rw [← Real.le_log_iff_exp_le (hη.trans_le a), div_le_iff₀ (sq_pos_of_pos hη)]
  linarith only [deficit (q := q) G K hr hp hη,
    mul_le_mul_of_nonneg_left (affinity_log_gap hη a) hη.le]

end Rati.Learning.BinaryLink
