/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalMissingRatio
import Rati.LogicalInduction.UniversalReadout

/-!
# Exact reconstruction can hold without density

On the coordinate cube over any incomplete Archimedean ordered field,
the books determine every feasible quote exactly. A nonzero second
coordinate in their common kernel would give a ratio tracking a missing
cut. Yet each finite selection annihilates a possible world with second
coordinate one. No combination of books can reduce the spread of the
second claim even slightly.
-/

namespace Rati.LogicalInduction.Universal.Dictionary.ExactGap

open Finset MissingRatio

noncomputable section

variable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Point := ℕ → R
def cube : Set (Point R) := {w | ∀ j, |w j| ≤ 1}
def stream : WorldStream (Point R) := .const (cube R)

variable {R}

abbrev eval : Point R → ℕ → R := id
def e (j : ℕ) : Portfolio ℕ R := Finsupp.single j 1

theorem live (i : ℕ) : ((stream R).atDay i).Nonempty := ⟨0, fun _ => by simp⟩

omit [IsStrictOrderedRing R] in
private theorem opposite {w : Point R} (hw : w ∈ cube R) : (-1 : R) • w ∈ cube R := by
  intro j
  simpa using hw j

theorem zero_center (i : ℕ) : Centered ((stream R).atDay i) eval 0 1 := by
  rw [centered_floor_iff]
  intro q b low w hw
  have hi : b ≤ value ((-1 : R) • w) q := low _ (opposite hw)
  rw [value_smul_left] at hi
  rw [value_zero_left]
  change value w q - b ≤ _
  linarith

theorem zero_safe : IsLogicalInductorStream (stream R) eval Set.univ 0 :=
  li_of_centered (zero_center 0)

variable [Archimedean R] (gap : ¬ HasSuprema R)

/-- The k-th book tests the missing ratio up to a bounded error term. -/
def books (k : ℕ) : Portfolio ℕ R :=
  e 0 - c gap k • e 1 - r R k • e (k + 2)

theorem value_books (w : Point R) (k : ℕ) :
    value w (books gap k) = w 0 - c gap k * w 1 - r R k * w (k + 2) := by
  simp only [books, e, sub_eq_add_neg, value_add, value_neg, value_smul, value_single, one_mul]

theorem book_bound {w : Point R} (hw : w ∈ cube R) (k : ℕ) : |value w (books gap k)| ≤ 3 := by
  have unit {a b : R} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hb
  have first := unit (c_bound gap k) (hw 1)
  have last := unit ((abs_of_pos (r_pos R k)).trans_le (r_le_one R k)) (hw (k + 2))
  rw [value_books]
  apply (abs_sub ..).trans
  linarith [hw 0, abs_sub (w 0) (c gap k * w 1)]

/-- Every finite selection misses a whole direction of the cube. -/
theorem finite_kernel (s : Finset ℕ) :
    ∃ w ∈ cube R, w 1 = 1 ∧ ∀ k ∈ s, value w (books gap k) = 0 := by
  let i := s.sup id
  refine ⟨(2 : R) • mark gap i, ?_, ?_, ?_⟩
  · intro j
    rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (by norm_num : (0 : R) < 2)]
    linarith [mark_bound gap i j]
  · norm_num [mark_one]
  intro k hk
  have le : k ≤ i := le_sup (f := id) hk
  rw [value_smul_left, value_books, mark_match gap le, mul_zero]

/-- The residual retains the original spread of at least two. -/
theorem residual_bound (i : ℕ) (u : Portfolio ℕ R) {d : R}
    (width : Spread ((stream R).atDay i) eval
      (e 1 - Finsupp.linearCombination R (books gap) u) d) :
    2 ≤ d := by
  obtain ⟨w, hw, one, vanish⟩ := finite_kernel gap u.support
  have zero : value w (Finsupp.linearCombination R (books gap) u) = 0 := by
    rw [value_combination, value, Finsupp.sum]
    exact sum_eq_zero fun k hk => by rw [vanish k hk, mul_zero]
  have eq : value w (e 1 - Finsupp.linearCombination R (books gap) u) = 1 := by
    rw [sub_eq_add_neg, value_add, value_neg, zero, e, value_single, one, one_mul]
    simp
  have lim := width w hw _ (opposite hw)
  simp only [eval, id_eq, value_smul_left, eq] at lim
  linarith

theorem not_dense : ¬ Dense (stream R) eval (books gap) := by
  intro dense
  have width : Spread ((stream R).atDay 0) eval (e 1) 2 := by
    intro w hw v hv
    simp only [e, value_single, one_mul, eval, id_eq]
    linarith [(abs_le.mp (hw 1)).2, (abs_le.mp (hv 1)).1]
  obtain ⟨i, _, u, small⟩ := dense 0 _ _ (by norm_num) width 1 zero_lt_one
  exact (by norm_num : ¬ (2 : R) ≤ 1) (residual_bound gap i u small)

/-- A bounded difference annihilating *all* books vanishes. -/
private theorem kernel_zero (z : Point R) (bound : ∀ j, |z j| ≤ 2)
    (vanish : ∀ k, value z (books gap k) = 0) : z = 0 := by
  have eq (k) : z 0 - c gap k * z 1 = r R k * z (k + 2) :=
    sub_eq_zero.mp ((value_books gap z k).symm.trans (vanish k))
  have near (k) : |z 0 - c gap k * z 1| ≤ r R k * 2 := by
    rw [eq, abs_mul, abs_of_pos (r_pos R k)]
    exact mul_le_mul_of_nonneg_left (bound _) (r_pos R k).le
  have second : z 1 = 0 := by
    by_contra nz
    obtain ⟨k, miss⟩ := c_missing gap (z 0 / z 1) (2 / |z 1|)
      (div_pos zero_lt_two (abs_pos.mpr nz))
    have ratio : z 0 / z 1 - c gap k = (z 0 - c gap k * z 1) / z 1 := by
      rw [sub_div, mul_div_cancel_right₀ _ nz]
    rw [ratio, abs_div, ← mul_div_assoc] at miss
    exact miss.not_ge (div_le_div_of_nonneg_right (near k) (abs_nonneg _))
  have first : z 0 = 0 := by
    by_contra nz
    obtain ⟨k, small⟩ := exists_pow_lt_of_lt_one (half_pos (abs_pos.mpr nz))
      (by norm_num : (1/2 : R) < 1)
    have lim := near k
    rw [second, mul_zero, sub_zero] at lim
    exact ((lt_div_iff₀ zero_lt_two).mp small).not_ge lim
  funext j
  match j with
  | 0 => exact first
  | 1 => exact second
  | k + 2 =>
    have link := eq k
    rw [first, second, mul_zero, sub_zero] at link
    exact (mul_eq_zero.mp link.symm).resolve_left (r_pos R k).ne'

/-- Exact observations uniquely specify a quote in the cube. -/
theorem eq_of_books {p q : Point R} (hp : p ∈ cube R) (hq : q ∈ cube R)
    (same : ∀ k, value p (books gap k) = value q (books gap k)) : p = q := by
  apply sub_eq_zero.mp
  apply kernel_zero gap
  · intro j
    exact (abs_sub ..).trans (by linarith [hp j, hq j])
  intro k
  rw [value_sub_left, same k, sub_self]

private theorem eventually_in_cube {P : Market ℕ R}
    (safe : IsLogicalInductorStream (stream R) eval Set.univ P) :
    ∃ m, ∀ i ≥ m, P i ∈ cube R := by
  obtain ⟨m, feasible⟩ := (daily_of_safe safe).feasible
  refine ⟨m, fun i hi j => ?_⟩
  have ok := feasible i hi
  have lo := ok (e j) (-1) (fun w hw => by
    simpa [e] using (abs_le.mp (hw j)).1) (live i)
  have hi' := ok (-e j) (-1) (fun w hw => by
    rw [value_neg, neg_le_neg_iff]
    simpa [e] using (abs_le.mp (hw j)).2) (live i)
  simp only [value_neg, neg_le_neg_iff, e, value_single, one_mul] at lo hi'
  exact abs_le.mpr ⟨lo, hi'⟩

/-- Agreement means actual equality on every book from one date onward. -/
theorem eventually_eq {P Q : Market ℕ R}
    (safeP : IsLogicalInductorStream (stream R) eval Set.univ P)
    (safeQ : IsLogicalInductorStream (stream R) eval Set.univ Q)
    (same : ∃ m, ∀ i ≥ m, read P (books gap) i = read Q (books gap) i) :
    ∃ n, ∀ i ≥ n, P i = Q i := by
  obtain ⟨m, obs⟩ := same
  obtain ⟨j, hp⟩ := eventually_in_cube safeP
  obtain ⟨k, hq⟩ := eventually_in_cube safeQ
  refine ⟨m + j + k, fun i hi => eq_of_books gap (hp i (by omega)) (hq i (by omega)) ?_⟩
  exact fun b => congrFun (obs i (by omega)) b

/-- Zero tolerance detects every difference between safe markets.
Each book is bounded, so its own singleton is among the observed tests. -/
theorem exact : Exact (stream R) eval (books gap) := by
  rintro P Q safeP safeQ ⟨m, pass⟩
  have same (i) (hi : m ≤ i) : read P (books gap) i = read Q (books gap) i := by
    funext k
    have width : Spread ((stream R).atDay i) (payoff eval (books gap)) (e k) 6 := by
      intro w hw v hv
      simp only [e, value_single, one_mul, payoff, eval, id_eq]
      linarith [(abs_le.mp (book_bound gap hw k)).2, (abs_le.mp (book_bound gap hv k)).1]
    have lim := pass i hi trivial _ 6 (by norm_num) width
    simp only [Pi.zero_apply, zero_mul, e, value_single, one_mul] at lim
    exact sub_eq_zero.mp (abs_nonpos_iff.mp lim)
  obtain ⟨n, eq⟩ := eventually_eq gap safeP safeQ ⟨m, same⟩
  intro ε pos
  refine ⟨n, fun i hi => ?_⟩
  rw [eq i hi]
  exact Within.refl _ _ _ pos.le

end
end Rati.LogicalInduction.Universal.Dictionary.ExactGap
