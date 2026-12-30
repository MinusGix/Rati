/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskRecovery

/-!
# An interval of discounts at every sufficiently late open cell

Use the whole risk budget on one claim. As a fraction of the
remaining possible loss, the menu must be dense above any fixed
small positive floor, up to a common positive ceiling. The floor
can be made arbitrarily small by waiting longer.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

variable {u : ℕ → Φ → ℚ} {j : Φ} {l r a b : ℚ}

theorem RelativeCap.single (cap : RelativeCap W eval D c m B)
    (late : m ≤ n) {v : ℚ} (pos : 0 < v)
    (upper : ∀ w ∈ W.atDay n, 1 - eval w j ≤ v)
    (ok : Eligible W eval D c (n, j) l) :
    l ≤ B * v := by
  have key := cap {(n, j)} (fun _ => 1/v) (fun _ => l)
    ⟨unit_stake (i := (n, j)) pos upper, fun i hi => by
      rw [mem_singleton.mp hi]
      exact ⟨late, ok⟩⟩
  rw [sum_singleton, one_div_mul_eq_div] at key
  exact (div_le_iff₀ pos).mp key

theorem Small.window (small : Small W eval D) (scale : Scale W eval u) :
    ∃ c : ℚ, 0 < c ∧ c ≤ 1 ∧ ∀ ε : ℚ, 0 < ε → ∃ m, ∀ n ≥ m, ∀ j,
      Open W eval (n, j) → Band.Window (D n j) (ε * u n j) (c * u n j) := by
  obtain ⟨c, cp, le, cost⟩ := small
  refine ⟨c/2, half_pos cp, by linarith, fun ε ep => ?_⟩
  obtain ⟨m, cap⟩ := cost ε ep
  refine ⟨m, fun n late j openNow l r lo gap hi => ?_⟩
  by_contra miss
  obtain ⟨w, hw, large⟩ := scale.lower n j openNow
  have pos := scale.pos n j
  have hit : Eligible W eval D c (n, j) l := by
    refine ⟨w, hw, r, (mul_pos ep pos).trans lo, gap, hi.trans_le ?_, ?_⟩
    · change c / 2 * u n j ≤ c * (1 - eval w j)
      linarith only [mul_le_mul_of_nonneg_left large cp.le]
    exact fun p hp low => le_of_not_gt fun high => miss ⟨p, hp, low, high⟩
  exact lo.not_ge (cap.single late pos (scale.upper n j) hit)

/-- Failure of density on every nonempty discount interval. -/
def Thin (A : Set ℚ) := ∀ a b : ℚ, a < b → ¬ Band.Window A a b

theorem Thin.of_finite (finite : A.Finite) : Thin A := by
  have gaps : ∀ a b : ℚ, a < b → ∃ l r, a < l ∧ l < r ∧ r < b ∧
      ∀ p ∈ A, l < 1 - p → r ≤ 1 - p := by
    induction A, finite using Set.Finite.induction_on with
    | empty =>
      intro a b lt
      obtain ⟨l, al, lb⟩ := exists_between lt
      obtain ⟨r, lr, rb⟩ := exists_between lb
      exact ⟨l, r, al, lr, rb, by simp⟩
    | @insert p A _ _ ih =>
      intro a b lt
      obtain ⟨l, r, al, lr, rb, miss⟩ := ih a b lt
      by_cases low : l < 1 - p
      · obtain ⟨z, lz, zr⟩ := exists_between (lt_min lr low)
        refine ⟨l, z, al, lz, (zr.trans_le (min_le_left ..)).trans rb, ?_⟩
        rintro q (rfl | mem) high
        · exact zr.le.trans (min_le_right ..)
        exact (zr.le.trans (min_le_left ..)).trans (miss q mem high)
      refine ⟨l, r, al, lr, rb, ?_⟩
      rintro q (rfl | mem) high
      · exact (low high).elim
      exact miss q mem high
  intro a b lt window
  obtain ⟨l, r, al, lr, rb, miss⟩ := gaps a b lt
  obtain ⟨p, fit, high, low⟩ := window l r al lr rb
  exact low.not_ge (miss p fit high)

theorem Thin.eligible (thin : Thin (D n j)) (pos : 0 < c)
    (top : ∀ w ∈ W.atDay 0, ∀ i, eval w i ≤ 1)
    (active : Open W eval (n, j)) :
    ∃ l, Eligible W eval D c (n, j) l := by
  unfold Open Known at active
  push Not at active
  obtain ⟨w, hw, ne⟩ := active
  have loss := sub_pos.mpr (lt_of_le_of_ne (top w (W.anti (Nat.zero_le _) hw) j) ne)
  have fail := thin 0 _ (mul_pos pos loss)
  unfold Band.Window at fail
  push Not at fail
  obtain ⟨l, r, lp, lt, hi, gap⟩ := fail
  exact ⟨l, w, hw, r, lp, lt, hi, gap⟩

/-- Recurrent thin menus turn recovery into a condition on the
evidence alone. Each claim can have its own recurrence dates. -/
theorem renews_iff_fades (h : Limits W eval)
    (often : ∀ j k, ∃ t ≥ k, Thin (D t j)) :
    Renews W eval D ↔ Fades W eval := by
  refine ⟨?_, Fades.renews⟩
  rintro ⟨c, pos, m, save⟩ j
  apply save.contract (h.bound j)
  intro k
  obtain ⟨t, late, thin⟩ := often j k
  exact ⟨t, late, or_iff_not_imp_left.mpr (thin.eligible pos h.top)⟩

end Risk

end Rati.LogicalInduction.Compact
