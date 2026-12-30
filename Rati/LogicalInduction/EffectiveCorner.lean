/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Market

/-!
# Moving one price at a time

Write the two quotes as `1/2 + a` and `1/2 - b`. Each reader may
branch arbitrarily on its own quote. Its response must change slowly
in the other quote, uniformly over its own answers. Starting at the
origin, if either response is too negative, increase only the other
coordinate. A fine enough rational mesh preserves nonpositive gain.
The outer edge stops the walk after finitely many steps.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

def Box (a : ℚ) : Prop := 0 ≤ a ∧ a ≤ 1 / 4

/-- Uniform Lipschitz control in the second input only. -/
def Vertical (x : ℚ → ℚ → ℚ) : Prop :=
  ∃ L : ℚ, 0 ≤ L ∧ ∀ a, Box a → ∀ b, Box b → ∀ c, Box c →
    |x a b - x a c| ≤ L * |b - c|

variable {x y E : ℚ → ℚ → ℚ} {K M T : ℚ}

/-- A mesh may be chosen without examining the values of the first input. -/
theorem Vertical.step (hx : Vertical x) {δ : ℚ} (pos : 0 < δ) :
    ∃ r : ℚ, 0 < r ∧ ∀ a, Box a → ∀ b, Box b → ∀ h : ℚ,
      0 ≤ h → h ≤ r → Box (b + h) → x a (b + h) ≤ x a b + δ := by
  obtain ⟨L, nn, lip⟩ := hx
  have inc : 0 < L + 1 := by linarith
  refine ⟨δ / (L + 1), div_pos pos inc, fun a ha b hb h hn le endpt => ?_⟩
  have bound := (le_abs_self _).trans (lip a ha _ endpt b hb)
  rw [add_sub_cancel_left, abs_of_nonneg hn] at bound
  linarith only [bound, hn, (le_div_iff₀ inc).mp le]

/-- Starting at the origin, take equal steps along one of the two axes
until the sum is one quarter. The choice of axis may depend on the point. -/
theorem walk {F : ℚ → ℚ → Prop} (start : F 0 0) {r : ℚ} (pos : 0 < r)
    (advance : ∀ a, Box a → ∀ b, Box b → F a b → ∀ h : ℚ,
      0 < h → h ≤ r → Box (a + h) → Box (b + h) → F (a + h) b ∨ F a (b + h)) :
    ∃ a, Box a ∧ ∃ b, Box b ∧ F a b ∧ a + b = 1 / 4 := by
  obtain ⟨N, large⟩ := exists_nat_gt ((1 / 4 : ℚ) / r)
  have np : 0 < (N : ℚ) := lt_trans (by positivity) large
  let h := (1 / 4 : ℚ) / N
  have hp : 0 < h := div_pos (by norm_num) np
  have small : h ≤ r := (div_le_iff₀ np).mpr (by linarith only [(div_lt_iff₀ pos).mp large])
  have endpt : (N : ℚ) * h = 1 / 4 := mul_div_cancel₀ _ np.ne'
  have reach (n : ℕ) (le : n ≤ N) : ∃ a, Box a ∧ ∃ b, Box b ∧ F a b ∧ a + b = n * h := by
    induction n with
    | zero =>
      have z : Box 0 := ⟨le_rfl, by norm_num⟩
      exact ⟨0, z, 0, z, start, by simp⟩
    | succ n ih =>
      obtain ⟨a, ha, b, hb, ok, eq⟩ := ih (Nat.le_of_succ_le le)
      have now : a + b + h = (↑(n + 1) : ℚ) * h := by rw [eq, Nat.cast_succ, add_mul, one_mul]
      have bound := (now.trans_le (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr le) hp.le)).trans_eq endpt
      have ea : Box (a + h) := ⟨add_nonneg ha.1 hp.le, by linarith only [bound, hb.1]⟩
      have eb : Box (b + h) := ⟨add_nonneg hb.1 hp.le, by linarith only [bound, ha.1]⟩
      rcases advance a ha b hb ok h hp small ea eb with east | north
      · exact ⟨_, ea, b, hb, east, by linarith only [now]⟩
      exact ⟨a, ha, _, eb, north, by linarith only [now]⟩
  obtain ⟨a, ha, b, hb, ok, eq⟩ := reach N le_rfl
  exact ⟨a, ha, b, hb, ok, eq.trans endpt⟩

/-- A sale of size greater than `T` leaves enough margin to move the
other price. The gain itself needs no regularity. -/
theorem exists_pair_of_margin (cover : M ≤ T) (margin : 2 * K < T)
    (up : ∀ a, Box a → ∀ b, Box b → x a b ≤ K ∧ y a b ≤ K)
    (outer : ∀ a, Box a → ∀ b, Box b → a + b = 1 / 4 → -M ≤ x a b ∧ -M ≤ y a b)
    (gain : ∀ a, Box a → ∀ b, Box b → E a b ≤ (a + b) * (x a b + y a b + K))
    (hx : Vertical x) (hy : Vertical (fun b a => y a b)) :
    ∃ a, Box a ∧ ∃ b, Box b ∧ E a b ≤ 0 ∧ -T ≤ x a b ∧ -T ≤ y a b := by
  obtain ⟨r, hr, dx⟩ := hx.step (sub_pos.mpr margin)
  obtain ⟨s, hs, dy⟩ := hy.step (sub_pos.mpr margin)
  have z : Box 0 := ⟨le_rfl, by norm_num⟩
  have start : E 0 0 ≤ 0 := by simpa using gain 0 z 0 z
  by_contra miss
  have bad (a) (ha : Box a) (b) (hb : Box b) (ok : E a b ≤ 0) :
      x a b < -T ∨ y a b < -T := by
    by_contra! both
    exact miss ⟨a, ha, b, hb, ok, both⟩
  have step (a) (ha : Box a) (b) (hb : Box b) (ok : E a b ≤ 0)
      (h : ℚ) (hp : 0 < h) (small : h ≤ min r s) (ea : Box (a + h)) (eb : Box (b + h)) :
      E (a + h) b ≤ 0 ∨ E a (b + h) ≤ 0 := by
    rcases bad a ha b hb ok with left | right
    · right
      apply (gain a ha _ eb).trans
      apply mul_nonpos_of_nonneg_of_nonpos (add_nonneg ha.1 eb.1)
      linarith only [left, dx a ha b hb h hp.le (le_min_iff.mp small).1 eb, (up a ha _ eb).2]
    left
    apply (gain _ ea b hb).trans
    apply mul_nonpos_of_nonneg_of_nonpos (add_nonneg ea.1 hb.1)
    linarith only [right, dy b hb a ha h hp.le (le_min_iff.mp small).2 ea, (up _ ea b hb).1]
  obtain ⟨a, ha, b, hb, ok, eq⟩ := walk (F := fun i j => E i j ≤ 0) start (lt_min hr hs) step
  have bound := outer a ha b hb eq
  exact miss ⟨a, ha, b, hb, ok, (neg_le_neg cover).trans bound.1,
    (neg_le_neg cover).trans bound.2⟩

/-- An explicit common bound for both responses at a nonpositive gain. -/
theorem exists_pair (nn : 0 ≤ K) (nn' : 0 ≤ M)
    (up : ∀ a, Box a → ∀ b, Box b → x a b ≤ K ∧ y a b ≤ K)
    (outer : ∀ a, Box a → ∀ b, Box b → 1 / 4 ≤ a + b → -M ≤ x a b ∧ -M ≤ y a b)
    (gain : ∀ a, Box a → ∀ b, Box b → E a b ≤ (a + b) * (x a b + y a b + K))
    (hx : Vertical x) (hy : Vertical (fun b a => y a b)) :
    ∃ a, Box a ∧ ∃ b, Box b ∧ E a b ≤ 0 ∧
      -(M + 3 * K + 1) ≤ x a b ∧ -(M + 3 * K + 1) ≤ y a b :=
  exists_pair_of_margin (M := M) (by linarith) (by linarith) up
    (fun a ha b hb eq => outer a ha b hb eq.ge) gain hx hy

end Rati.LogicalInduction.Universal.Effective.Corner
