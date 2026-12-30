/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCornerLedger

/-!
# A clearing bound that allows an inherited position

Each firm holds a weighted position in the unresolved claims. The total
may be negative. At the opening it is at least -66, and the clearing rule
keeps it at least -512 at the close. The next opening benefits from a
factor of eight reduction in the weights of surviving claims.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Horizon

/-- Today's copy has the smallest positive weight in the book. -/
def scale (H : ℕ) : ℚ := (1 / 8 : ℚ) ^ H

theorem scale_pos (H : ℕ) : 0 < scale H := by unfold scale; positivity

theorem scale_le (H : ℕ) : scale H ≤ 1 :=
  pow_le_one₀ (by norm_num) (by norm_num)

/-- Shift of the common price from one half. -/
def shift (H : ℕ) (a : ℚ) : ℚ := scale H * a / 8

/-- Maximum discount of an unresolved copy relative to the common claim. -/
def gap (a b : ℚ) : ℚ := (a + b) / 8

variable {a b : ℚ}

theorem sizes (H : ℕ) (ha : Box a) (hb : Box b) :
    0 ≤ shift H a ∧ shift H a ≤ gap a b ∧ gap a b ≤ 1 / 16 := by
  have h := mul_le_of_le_one_left ha.1 (scale_le H)
  unfold shift gap
  exact ⟨div_nonneg (mul_nonneg (scale_pos H).le ha.1) (by norm_num),
    by linarith only [h, hb.1], by linarith only [ha.2, hb.2]⟩

/-- The value inequality uses a debit for at most 66 units inherited
from earlier trades. The end position `x` includes all unresolved copies. -/
structure Entry (H : ℕ) (u v : Balance) (a b x : ℚ) : Prop where
  solvent : v.funded
  weighted : -3 ≤ v.top - x
  cost : v.mean + shift H a * (v.top - v.bottom) - gap a b * x ≤
    u.mean + shift H a * (u.top - u.bottom) + gap a b * 66

namespace Entry

variable {H : ℕ} {u v : Balance} {x : ℚ}
  (s : Entry H u v a b x) (before : u.ready) (ha : Box a) (hb : Box b)

include s before ha hb

/-- After adding the three units of firm reserve, the two permanent
marks and the mark discounted by `x` are nonnegative. -/
private theorem budget :
    3 / 8 * (v.bottom + 3) + 3 / 8 * (v.top + 3) + gap a b * (v.top - x + 3) ≤
      12 + gap a b * 66 := by
  obtain ⟨nn, le, cap⟩ := sizes H ha hb
  have left : (3 / 8 : ℚ) ≤ 1 / 2 - shift H a := by linarith
  have right : (3 / 8 : ℚ) ≤ 1 / 2 + shift H a - gap a b := by linarith
  have paid := s.cost
  unfold Balance.mean at paid
  linarith only [paid,
    mul_le_mul_of_nonneg_right left (by linarith [s.solvent.1] : 0 ≤ v.bottom + 3),
    mul_le_mul_of_nonneg_right right (by linarith [s.solvent.2] : 0 ≤ v.top + 3),
    mul_le_mul_of_nonneg_left before.2.1 (by linarith : 0 ≤ 1 / 2 - shift H a),
    mul_le_mul_of_nonneg_left before.2.2 (by linarith : 0 ≤ 1 / 2 + shift H a)]

private theorem balances : v.bottom ≤ 40 ∧ v.top ≤ 40 := by
  obtain ⟨nn, le, cap⟩ := sizes H ha hb
  have safe := mul_nonneg (nn.trans le) (show 0 ≤ v.top - x + 3 by linarith [s.weighted])
  have total := s.budget before ha hb
  constructor <;> linarith only [total, safe, cap, s.solvent.1, s.solvent.2]

theorem outer (edge : a + b = 1 / 4) : -450 ≤ x := by
  have total := s.budget before ha hb
  rw [show gap a b = 1 / 32 by unfold gap; rw [edge]; norm_num] at total
  linarith only [total, s.solvent.1, s.solvent.2]

theorem up : x ≤ 242 := by
  linarith only [(s.balances before ha hb).2, s.weighted]

theorem gain : 8 * (v.mean - u.mean) ≤ (a + b) * (x + 121) := by
  have bound : v.bottom - v.top - u.bottom + u.top ≤ 55 := by
    linarith only [(s.balances before ha hb).1, s.solvent.2, before.1.1, before.2.2]
  obtain ⟨nn, le, _⟩ := sizes H ha hb
  have paid := s.cost
  unfold gap at paid le
  linarith only [paid, mul_le_mul_of_nonneg_left bound nn, le]

end Entry

/-- Joint clearing of two separately informed firms. -/
theorem clear {H : ℕ} {u v : Balance} {left right : ℚ → ℚ → Balance} {x y : ℚ → ℚ → ℚ}
    (hu : u.funded) (hv : v.funded) (budget : u.mean + v.mean ≤ 0)
    (l : ∀ a, Box a → ∀ b, Box b → Entry H u (left a b) a b (x a b))
    (r : ∀ a, Box a → ∀ b, Box b → Entry H v (right a b) a b (y a b))
    (hx : Vertical x) (hy : Vertical (fun b a => y a b)) :
    ∃ a, Box a ∧ ∃ b, Box b ∧ (left a b).mean + (right a b).mean ≤ 0 ∧
      -512 ≤ x a b ∧ -512 ≤ y a b := by
  have ru := Balance.ready_of_sum hu hv budget
  have rv := Balance.ready_of_sum hv hu (by rwa [add_comm])
  let E (a b : ℚ) := 8 * ((left a b).mean + (right a b).mean)
  have gain (a) (ha : Box a) (b) (hb : Box b) : E a b ≤ (a + b) * (x a b + y a b + 242) := by
    unfold E
    linarith only [(l a ha b hb).gain ru ha hb, (r a ha b hb).gain rv ha hb, budget]
  obtain ⟨a, ha, b, hb, earn, low, high⟩ := exists_pair_of_margin (M := 450) (T := 512)
    (by norm_num) (by norm_num)
    (fun a ha b hb => ⟨(l a ha b hb).up ru ha hb, (r a ha b hb).up rv ha hb⟩)
    (fun a ha b hb eq => ⟨(l a ha b hb).outer ru ha hb eq, (r a ha b hb).outer rv ha hb eq⟩)
    gain hx hy
  unfold E at earn
  exact ⟨a, ha, b, hb, by linarith only [earn], low, high⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Horizon
