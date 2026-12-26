/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Reconstruction

/-! # Multiplicity of competing decompositions

The minimum kernel counts shared threshold length. Its positive
quadratic form is used twice on a cycle of four fragments. See
docs/PARITY_MULTIPLICITY.md for the Poisson lifting and packing argument.
-/

noncomputable section
namespace Rati.Condensation.Multiplicity
open Finset Real

/-- Finite signed version of the nonnegative square of a tail function.
Peel off the layer up to the smallest level and continue above it. -/
theorem min_psd {ι : Type} (s : Finset ι) (w f : ι → ℝ)
    (pos : ∀ i ∈ s, 0 ≤ f i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (f i) (f j) := by
  classical
  induction s using Finset.strongInductionOn generalizing f with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨a, ha, low⟩ := exists_min_image s f h
    let g := fun i => f i - f a
    have hg (i : ι) (hi : i ∈ s) : 0 ≤ g i := sub_nonneg.mpr (low i hi)
    have step := ih (s.erase a) (erase_ssubset ha) g fun i hi => hg i (mem_of_mem_erase hi)
    have rem : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (g i) (g j) := by
      have ga : g a = 0 := sub_self _
      rw [← add_sum_erase s _ ha]
      have zero : (∑ j ∈ s, w a * w j * min (g a) (g j)) = 0 := by
        apply sum_eq_zero
        intro j hj
        rw [ga, min_eq_left (hg j hj), mul_zero]
      rw [zero, zero_add]
      refine step.trans_eq (sum_congr rfl fun i hi => ?_)
      rw [← add_sum_erase s _ ha, ga, min_eq_right (hg i (mem_of_mem_erase hi)),
        mul_zero, zero_add]
    have base : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * f a := by
      simp only [← sum_mul, ← mul_sum]
      exact mul_nonneg (mul_self_nonneg _) (pos _ ha)
    have both := add_nonneg rem base
    rw [← sum_add_distrib] at both
    refine both.trans_eq (sum_congr rfl fun i _ => ?_)
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold g
    rw [min_sub_sub_right, ← mul_add, sub_add_cancel]

/-- The length shared by two product scores can be read as a weighted
overlap of two ratio tests. The formula includes vanishing scores. -/
theorem ratio_overlap {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    min (a * d) (b * c) = b * d * min (a / b) (c / d) := by
  rcases hb.eq_or_lt with e | p
  · rw [← e, zero_mul, zero_mul, zero_mul, min_eq_right (mul_nonneg ha hd)]
  rcases hd.eq_or_lt with e | q
  · rw [← e, mul_zero, mul_zero, zero_mul, min_eq_left (mul_nonneg hb hc)]
  rw [mul_min_of_nonneg _ _ (mul_nonneg hb hd)]
  congr 1 <;> field_simp

/-- Positivity on arbitrary finite signed combinations of pairs of
scores, including those weighted by a fragment mask. -/
theorem product_min_psd {ι : Type} (s : Finset ι) (w x y : ι → ℝ)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hy : ∀ i ∈ s, 0 ≤ y i) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, w i * w j * min (x i * y j) (y i * x j) := by
  refine (min_psd s (fun i => w i * y i) (fun i => x i / y i)
    (fun i hi => div_nonneg (hx i hi) (hy i hi))).trans_eq ?_
  apply sum_congr rfl
  intro i hi
  apply sum_congr rfl
  intro j hj
  rw [ratio_overlap (hx i hi) (hy i hi) (hx j hj) (hy j hj)]
  ring

/-- Two applications of the positive forms. The intermediate term
is the overlap with a pair of independent edges. -/
theorem square_floor {cycle mixed reference : ℝ}
    (first : 0 ≤ cycle - 2 * mixed + reference)
    (second : 0 ≤ mixed - reference) :
    reference ≤ cycle := by linarith

/-- A mask on uniformly colored fragments removes volume. Only the
selected tail, which is at most one, needs to be squared. -/
theorem mask_loss {f v v' : ℝ} (hf : 0 ≤ f) (cap : f ≤ 1) (hit : f ≤ v)
    (mask : v' ≤ v) : f ^ 2 ≤ v' ^ 2 + 2 * (v - v') := by
  rcases le_total f v' with le | le
  · nlinarith
  · nlinarith [mul_nonneg (sub_nonneg.mpr le) (show 0 ≤ 2 - f - v' by linarith)]

/-- Pointwise charge in decreasing score rank x. -/
theorem rank_charge {z x m : ℝ} (hz : 0 < z) (hx : 0 ≤ x) (hm : 0 < m) :
    log z + log (1 + 2 * x / m) ≤ z + 2 * x * z / m - 1 := by
  rw [← log_mul hz.ne' (by positivity)]
  convert log_le_sub_one_of_pos (show 0 < z * (1 + 2 * x / m) by positivity) using 1
  ring

/-- Count the ordered rival pairs for short lists and pay for them
using only the unselected hits. -/
theorem short_list {n chosen m : ℝ} (hn : 0 ≤ n)
    (present : chosen ≤ n) (one : chosen ≤ 1) (cap : n ≤ m) :
    n * (n - 1) ≤ m * (n - chosen) := by
  linarith only [mul_nonneg hn (sub_nonneg.mpr one),
    mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr present)]

/-- Integer refinement for the third factorial moment. For each
nonempty list the slack is (n-1)(n-4)(n-5). -/
theorem third_factorial (n : ℕ) (chosen : ℝ)
    (present : chosen ≤ n) (one : chosen ≤ 1) :
    (n : ℝ) * (n - 1) * (n - 2) ≥
      7 * n * (n - 1) - 20 * (n - chosen) := by
  rcases n.eq_zero_or_pos with e | p
  · subst n
    norm_num at *
    linarith
  have pos : (1 : ℝ) ≤ n := by exact_mod_cast p
  have aux : 0 ≤ ((n : ℝ) - 4) * (n - 5) := by
    rcases le_or_gt n 4 with h | h
    · have v : (n : ℝ) ≤ 4 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have v : (5 : ℝ) ≤ n := by exact_mod_cast h
      exact mul_nonneg (by linarith) (by linarith)
  linarith only [one, mul_nonneg (sub_nonneg.mpr pos) aux]

/-- Combine the central information budget, rank charge and masked
four-cycle inequality. J is the integral of the log rank weight up
to rank one. -/
theorem collision_floor {b m logTwo score j tail err waste pairs square loss : ℝ}
    (hm : 0 < m) (hb : b ≤ 1) (ln : 0.5 ≤ logTwo)
    (budget : b / 2 ≤ b * logTwo + score + tail + err)
    (rank : score + j + tail ≤ square / m - waste)
    (cycle : square ≤ pairs + loss) :
    m * (j - (logTwo - 0.5) - err) - loss ≤ pairs - m * waste := by
  have h : j - (logTwo - 0.5) - err + waste ≤ square / m := by
    linarith only [budget, rank, mul_nonneg (sub_nonneg.mpr hb) (sub_nonneg.mpr ln)]
  linarith only [(le_div_iff₀ hm).mp h, cycle]

/-- Even after deleting local records of probability p, the part of
the crossing count on lists of at least five remains large. -/
theorem five_floor {pairs waste large p : ℝ}
    (gap : 4 * (0.21639 - (0.6932 - 0.5) - 0.0024) - 4 * p ≤ pairs - 4 * waste)
    (small : pairs - large ≤ 4 * waste) :
    0.083 - 4 * p < large := by linarith

/-- The capped statistic and the square of the selected tail must
be separated under the half-nat budget. -/
theorem capped_deficit {square waste capped : ℝ}
    (gap : 4 * (0.21639 - (0.6932 - 0.5) - 0.0024) ≤ square - 4 * waste)
    (limit : capped ≤ 4 * waste) : 0.083 < square - capped := by linarith

/-- Exact-two hits alone can pay for the square of the selected
profile in the size-tag example. -/
theorem two_suffice {h : ℝ} (lo : 0.60 ≤ h) (hi : h ≤ 0.61) :
    (h / 2) ^ 2 < 2 * 0.95 * (h / 8 - 0.0001) := by
  nlinarith only [lo, mul_self_le_mul_self (by linarith : 0 ≤ h) hi]

/-- A maximal submeasure with four marginals bounded by the local
record law saturates every remaining tuple in some coordinate. -/
theorem packed_mass {mass deleted left : ℝ}
    (capacity : deleted ≤ mass) (covered : left ≤ mass)
    (robust : 0.083 - 4 * deleted < left) :
    0.0166 < mass := by linarith


section Cycle

variable {L V : Type} [Fintype L] [Fintype V]

/-- Contraction of two arrays of two-edge weights. The two products
read opposite sides of the four-cycle. -/
def overlap (x : L → ℝ) (r s : L × L → ℝ) : ℝ :=
  ∑ i, ∑ j, r i * s j * min (x i.1 * x j.2) (x i.2 * x j.1)

theorem overlap_tangent (x : L → ℝ) (hx : ∀ i, 0 ≤ x i)
    (r s : L × L → ℝ) :
    2 * overlap x r s ≤ overlap x r r + overlap x s s := by
  have h := product_min_psd (univ : Finset (L × L)) (fun i => r i - s i)
    (fun i => x i.1) (fun i => x i.2) (fun i _ => hx i.1) (fun i _ => hx i.2)
  have sym : overlap x s r = overlap x r s := by
    unfold overlap
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mul_comm (s j), mul_comm (x j.1), mul_comm (x j.2), min_comm]
  simp only [sub_mul, mul_sub, sum_sub_distrib] at h
  unfold overlap at *
  linarith only [h, sym]

def outer (v : L → ℝ) (i : L × L) := v i.1 * v i.2

/-- The mixed contraction is an ordinary minimum form after
interchanging the second and fourth label. -/
theorem outer_nonneg (x : L → ℝ) (hx : ∀ i, 0 ≤ x i) (d u : L → ℝ) :
    0 ≤ overlap x (outer d) (outer u) := by
  have h := min_psd (univ : Finset (L × L)) (fun i => d i.1 * u i.2)
    (fun i => x i.1 * x i.2) (fun i _ => mul_nonneg (hx i.1) (hx i.2))
  unfold overlap outer
  simp only [Fintype.sum_prod_type] at *
  refine h.trans_eq (sum_congr rfl fun i _ => ?_)
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  apply sum_congr rfl
  intro l _
  ring

/-- The moment relation records that the two-edge array averaged
over its exterior fragments is the independent array plus the
covariance of degrees at the middle fragment. -/
theorem four_cycle (x : L → ℝ) (hx : ∀ i, 0 ≤ x i)
    (w : V → ℝ) (hw : ∀ a, 0 ≤ w a) (mass : ∑ a, w a = 1)
    (r : V → L × L → ℝ) (u : L → ℝ) (d : V → L → ℝ)
    (moment : ∀ i, (∑ a, w a * r a i) = outer u i + ∑ a, w a * outer (d a) i) :
    overlap x (outer u) (outer u) ≤ ∑ a, w a * overlap x (r a) (r a) := by
  have avg (s : V → L × L → ℝ) :
      (∑ a, w a * overlap x (s a) (outer u)) =
        overlap x (fun i => ∑ a, w a * s a i) (outer u) := by
    unfold overlap
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro a _
    ring
  have gap : overlap x (outer u) (outer u) ≤
      ∑ a, w a * overlap x (r a) (outer u) := by
    have p := sum_nonneg (s := univ) fun a _ =>
      mul_nonneg (hw a) (outer_nonneg x hx (d a) u)
    rw [avg (fun a => outer (d a))] at p
    rw [avg r]
    simp only [moment, overlap, add_mul, sum_add_distrib]
    exact le_add_of_nonneg_right p
  have h := sum_le_sum (s := univ) fun a _ =>
    mul_le_mul_of_nonneg_left (overlap_tangent x hx (r a) (outer u)) (hw a)
  simp only [mul_add, mul_left_comm (w _) 2, sum_add_distrib, ← mul_sum,
    ← sum_mul, mass, one_mul] at h
  linarith only [h, gap]

end Cycle
end Rati.Condensation.Multiplicity
