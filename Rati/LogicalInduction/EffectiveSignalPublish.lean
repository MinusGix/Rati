/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveSignalBudget

/-!
# Publishing prices inside a chosen signal class

The price vector first moves toward the reference valuation, then a
much shorter distance toward the second valuation. This puts
the observed discount inside the interval selected from the past.
A final small adjustment realizes the selected tuple of order lists.
-/

namespace Rati.LogicalInduction.Universal.Effective.Signal

open Adaptive Reader

variable {σ Φ World : Type*} {signal : ℚ → σ} {claim : ℕ → Φ}
  {W : WorldStream World} {eval : World → Φ → ℚ}
  {P Q : Market Φ ℚ} {p : Φ → ℚ} {c : ℚ}

theorem DenseAnswer.near {a x ε : ℚ} {b : σ} (dense : DenseAnswer signal a c b)
    (gap : a < c) (low : a ≤ x) (high : x ≤ c) (small : 0 < ε) :
    ∃ d : ℚ, a < d ∧ d < c ∧ signal d = b ∧ |d-x| ≤ ε := by
  have h : max a (x-ε) < min c (x+ε) :=
    max_lt (lt_min gap (by linarith)) (lt_min (by linarith) (by linarith))
  obtain ⟨l, left, rest⟩ := exists_between h
  obtain ⟨u, inner, right⟩ := exists_between rest
  obtain ⟨ll, lx⟩ := max_lt_iff.mp left
  obtain ⟨uc, ux⟩ := lt_min_iff.mp right
  obtain ⟨d, dl, du, ans⟩ := dense l u ll inner uc
  exact ⟨d, ll.trans dl, du.trans uc, ans, abs_le.mpr ⟨by linarith, by linarith⟩⟩

namespace Plan

variable (z : Plan σ Φ) {n i : ℕ}

def first (v : Φ → ℚ) (j : Φ) := (1 - z.c/2) * z.ref j + z.c/2 * v j

noncomputable def move (n : ℕ) (h : Fin n → Φ → ℚ) (v : Φ → ℚ) (j : Φ) : ℚ :=
  z.weight n h * z.opposite n j + (1 - z.weight n h) * z.first v j

private theorem convex {a x y : ℚ} (lo : 0 ≤ a) (hi : a ≤ 1)
    (xx : 0 ≤ x ∧ x ≤ 1) (yy : 0 ≤ y ∧ y ≤ 1) :
    0 ≤ a*x + (1-a)*y ∧ a*x + (1-a)*y ≤ 1 :=
  ⟨add_nonneg (mul_nonneg lo xx.1) (mul_nonneg (sub_nonneg.mpr hi) yy.1),
    by linarith only [mul_le_of_le_one_right lo xx.2,
      mul_le_of_le_one_right (sub_nonneg.mpr hi) yy.2]⟩

theorem move_unit (h : Fin n → Φ → ℚ) {v : Φ → ℚ} (unit : ∀ j, 0 ≤ v j ∧ v j ≤ 1)
    (j : Φ) : 0 ≤ z.move n h v j ∧ z.move n h v j ≤ 1 := by
  refine convex (z.weight_nn h) ((z.weight_half h).trans (by norm_num)) (z.unit n j) ?_
  rw [first, add_comm]
  exact convex (half_pos z.pos).le (by linarith [z.le]) (unit j) (z.bound j)

private theorem fits (h : Fin n → Φ → ℚ) {v : Φ → ℚ} (unit : ∀ j, 0 ≤ v j ∧ v j ≤ 1) :
    z.floor n h ≤ 1 - z.move n h v (z.claim n) ∧
    1 - z.move n h v (z.claim n) ≤ z.c := by
  have x := unit (z.claim n)
  have lo := z.weight_nn h
  have hi := z.weight_small h
  have eq : 1 - z.move n h v (z.claim n) =
      z.floor n h + (1 - z.weight n h) * (z.c/2 * (1 - v (z.claim n))) := by
    rw [move, first, z.top, floor]
    ring
  rw [eq]
  have nn := mul_nonneg (half_pos z.pos).le (sub_nonneg.mpr x.2)
  constructor
  · exact le_add_of_nonneg_right (mul_nonneg (by linarith [z.le]) nn)
  linarith only [hi, z.floor_le h, mul_le_of_le_one_left nn (sub_le_self 1 lo),
    mul_le_of_le_one_right (half_pos z.pos).le (sub_le_self 1 x.1)]

private theorem stamp (n : ℕ) (h : Fin n → Φ → ℚ) (v : Φ → ℚ) :
    ∃ u : Φ → ℚ, (∀ j, 0 ≤ v j ∧ v j ≤ 1) →
      (∀ j, 0 ≤ u j ∧ u j ≤ 1) ∧
      (∀ i ≤ n, (z.rules i (z.signal n (1 - u (z.claim n)))).day n h = z.book n h i) ∧
      ∀ j, |u j - z.move n h v j| ≤ radius n (z.book n h) := by
  classical
  by_cases unit : ∀ j, 0 ≤ v j ∧ v j ≤ 1
  · have ok := z.fits h unit
    obtain ⟨d, lo, hi, eq, near⟩ := (z.available h).near (z.room h) ok.1 ok.2
      (radius_pos n (z.book n h))
    refine ⟨fun j => if j = z.claim n then 1-d else z.move n h v j, fun _ => ⟨?_, ?_, ?_⟩⟩
    · intro j
      dsimp only
      split
      · exact ⟨sub_nonneg.mpr (hi.le.trans z.le), sub_le_self _
          ((z.floor_nn h).trans lo.le)⟩
      exact z.move_unit h unit j
    · intro i le
      have hit := congrFun eq ⟨i, Nat.lt_succ_of_le le⟩
      simpa [books, book] using hit
    intro j
    dsimp only
    split
    · next same =>
      subst j
      rw [abs_sub_comm] at near
      convert near using 2
      ring
    rw [sub_self, abs_zero]
    exact (radius_pos ..).le
  exact ⟨v, fun h => (unit h).elim⟩

noncomputable def view : View Φ := ⟨fun n h v => (z.stamp n h v).choose⟩

/-- Affine quote before rounding. Its past argument consists of the
prices actually published by the view. -/
noncomputable def before (P : Market Φ ℚ) : Market Φ ℚ :=
  fun n => z.move n (z.view.tape P n) (P n)

theorem output_spec (unit : UnitPrices P) (n : ℕ) :
    (∀ j, 0 ≤ z.view.output P n j ∧ z.view.output P n j ≤ 1) ∧
      (∀ i ≤ n, (z.rules i (z.signal n (1 - z.view.output P n (z.claim n)))).day n
        (z.view.tape P n) = z.book n (z.view.tape P n) i) ∧
      ∀ j, |z.view.output P n j - z.before P n j| ≤ radius n (z.book n (z.view.tape P n)) := by
  rw [z.view.output_eq]
  exact (z.stamp n (z.view.tape P n) (P n)).choose_spec (unit n)

theorem before_unit (unit : UnitPrices P) : UnitPrices (z.before P) :=
  fun n => z.move_unit _ (unit n)

theorem output_unit (unit : UnitPrices P) : UnitPrices (z.view.output P) :=
  fun n => (z.output_spec unit n).1

end Plan

end Rati.LogicalInduction.Universal.Effective.Signal
