/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Latent

/-! # Local reconstruction from a unique split

The two internal parity checks give an affine system on the original
cloud. A separate obstruction applies even when the selector can use
either check on either side. See docs/PARITY_RECONSTRUCTION.md.
-/

noncomputable section
namespace Rati.Condensation.Reconstruction
open Finset

abbrev Bit := Fin 2

section Parity
variable {ι : Type} [Fintype ι] (m : ι → ι → Bit)

/-- For each vertex, count only interactions inside its assigned part. -/
def internal (x : ι → Bit) (i : ι) : Bit :=
  ∑ j, if x i = x j then m i j else 0

/-- Identity plus the binary graph Laplacian. -/
def system (x : ι → Bit) (i : ι) : Bit :=
  x i + ∑ j, m i j * (x i + x j)

private theorem bit_step (a b w : Bit) :
    (if a = b then w else 0) = w + w * (a + b) := by decide +revert

theorem affine (x : ι → Bit) (i : ι) :
    x i + internal m x i = (∑ j, m i j) + system m x i := by
  simp only [internal, bit_step, sum_add_distrib, system]
  rw [add_left_comm]

/-- Two solutions differ by a kernel vector, and every kernel
translation preserves the local checks. -/
theorem translate (x y : ι → Bit) :
    system m (x + y) = system m x + system m y := by
  funext i
  simp only [system, Pi.add_apply]
  have swap (j : ι) : x i + y i + (x j + y j) = x i + x j + (y i + y j) := by ac_rfl
  simp only [swap, mul_add, sum_add_distrib]
  ac_rfl

theorem unique_iff (x : ι → Bit) :
    (∀ y, system m y = system m x → y = x) ↔
      ∀ z, system m z = 0 → z = 0 := by
  constructor
  · intro h z hz
    have e := h (x + z) (by rw [translate, hz, add_zero])
    exact add_left_cancel (e.trans (add_zero x).symm)
  · intro h y hy
    have twice (a : Bit) : a + a = 0 := by decide +revert
    have zero (v : ι → Bit) : v + v = 0 := by
      funext i
      exact twice (v i)
    exact add_right_cancel ((h (y + x) (by rw [translate, hy, zero])).trans (zero x).symm)

/-- Each internal edge occurs twice, once at each endpoint. -/
theorem internal_sum [LinearOrder ι] (x : ι → Bit)
    (sym : ∀ i j, m i j = m j i) (diag : ∀ i, m i i = 0) :
    ∑ i, internal m x i = 0 := by
  let f := fun i j => if i < j ∧ x i = x j then m i j else 0
  have pair (i j : ι) : (if x i = x j then m i j else 0) = f i j + f j i := by
    unfold f
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h, not_lt.mpr h.le]
    · simp [diag]
    · simp [h, not_lt.mpr h.le, sym j i, eq_comm]
  simp only [internal, pair, sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i)]
  exact (by decide : ∀ a : Bit, a + a = 0) _

/-- A same-type assignment is impossible with even count and odd total tag. -/
theorem same_type_excluded [LinearOrder ι] (x b : ι → Bit) (t : Bit)
    (sym : ∀ i j, m i j = m j i) (diag : ∀ i, m i i = 0)
    (even : Even (Fintype.card ι)) (odd : ∑ i, b i = 1)
    (hit : ∀ i, b i = t + internal m x i) : False := by
  obtain ⟨k, hk⟩ := even
  have twice (a : Bit) : a + a = 0 := by decide +revert
  simp only [hit, sum_add_distrib, sum_const, card_univ, hk, add_smul,
    twice, internal_sum m x sym diag] at odd
  exact zero_ne_one odd

end Parity

/-- Expected reciprocal kernel size after bordering a symmetric
binary matrix. Given current reciprocal size u, nullity falls with
probability 1-u and otherwise stays or increases with equal probability. -/
theorem border_moment (u : ℝ) :
    (1 - u) * (2 * u) + u / 2 * (u + u / 2) = 2 * u - 5 / 4 * u ^ 2 := by ring

/-- Nullity after a symmetric border, using one uniform draw on [0,1). -/
def advance (k : ℕ) (coin : ℝ) : ℕ :=
  if coin < 1 - (1 / 2 : ℝ) ^ k then k - 1
  else if coin < 1 - (1 / 2 : ℝ) ^ (k + 1) then k else k + 1

/-- The upper threshold at k equals the lower one at k+1. Thus an
arbitrary initial matrix cannot improve on starting at nullity zero. -/
theorem advance_mono (coin : ℝ) : Monotone fun k => advance k coin := by
  apply monotone_nat_of_le_succ
  intro k
  unfold advance
  split_ifs <;> omega

theorem coupled_borders (draws : List ℝ) {i j : ℕ} (le : i ≤ j) :
    draws.foldl advance i ≤ draws.foldl advance j := by
  induction draws generalizing i j with
  | nil => exact le
  | cons t _ ih => exact ih (advance_mono t le)

/-- A nonzero quadratic has a nonzero value somewhere on every
translate of a two-dimensional plane with nonzero polar pairing. -/
theorem four_values (a b c d : Bit) (polar : a + b + c + d = 1) :
    a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0 := by
  by_contra! h
  simp [h.1, h.2.1, h.2.2.1, h.2.2.2] at polar

/-- If the conditional mean over a random change of basis is small
at every nontrivial frequency, it is small for the weighted spectrum. -/
theorem spectral_average {ι : Type} (s : Finset ι) (energy avoid : ι → ℝ)
    {δ : ℝ} (pos : ∀ i ∈ s, 0 ≤ energy i) (cap : ∑ i ∈ s, energy i ≤ 1)
    (hd : 0 ≤ δ) (small : ∀ i ∈ s, avoid i ≤ δ) :
    (∑ i ∈ s, energy i * avoid i) ≤ δ := by
  calc
    _ ≤ ∑ i ∈ s, energy i * δ := sum_le_sum fun i hi =>
      mul_le_mul_of_nonneg_left (small i hi) (pos i hi)
    _ ≤ δ := by rw [← sum_mul]; exact mul_le_of_le_one_left hd cap

/-- Transfer an ideal mass profile to the score list. If the total
probability of hits on a set of indices is too large compared with
their selected unique mass, that set has little reference mass. -/
theorem discarded {p a ref err : ℝ}
    (upper : p ≤ ref + err) (lower : 0.56 * ref ≤ a + err)
    (bad : a ≤ 0.32 * p) : ref ≤ 5.5 * err := by linarith

/-- Many responsive roots, yet less than half of them admit a
successful agreement between the two local records. -/
theorem reconstruction_gap {u loss roots spatial other : ℝ}
    (rank : 0.419 ≤ u) (small : loss ≤ 0.004)
    (mass : 0.25 + 0.75 * u - loss ≤ roots)
    (gate : spatial ≤ 0.25) (hard : other ≤ 0.001) :
    0.56 < roots ∧ spatial + other < 0.45 * roots := by
  constructor <;> linarith

/-- Even counts of odd total tag need a mixed pair. A conditional
failure on 30% of these clouds contradicts the dense split floor. -/
theorem return_exclusion {s parity miss : ℝ}
    (mass : 0.24 ≤ parity) (blocked : 0.30 ≤ miss)
    (coverage : s ≤ 1 - parity * miss) (dense : 0.95 < s) : False := by
  linarith only [coverage, dense, mul_le_mul mass blocked (by norm_num) (by linarith)]

end Rati.Condensation.Reconstruction
