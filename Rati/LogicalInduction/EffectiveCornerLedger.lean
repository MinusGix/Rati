/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCorner

/-!
# Three marks for a listed market

The bottom and top marks are profits if every claim pays zero or one.
A third mark gives all earlier copies their top payoff and zero to
the newest copy. Its net purchase is the top mark minus the third mark.

Solvency bounds both extreme marks uniformly. It bounds the third one
on the outer edge of the price square. These inequalities and continuity
across the other price are enough to choose both quotes.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

/-- One firm's two balances in the permanent worlds. -/
structure Balance where
  bottom : ℚ
  top : ℚ

def Balance.mean (u : Balance) : ℚ := (u.bottom + u.top) / 2

def Balance.funded (u : Balance) : Prop := -3 ≤ u.bottom ∧ -3 ≤ u.top

def Balance.ready (u : Balance) : Prop := u.funded ∧ u.bottom ≤ 9 ∧ u.top ≤ 9

theorem Balance.ready_of_sum {u v : Balance} (hu : u.funded) (hv : v.funded)
    (le : u.mean + v.mean ≤ 0) : u.ready := by
  unfold mean at le
  exact ⟨hu, by linarith only [hu.2, hv.1, hv.2, le], by linarith only [hu.1, hv.1, hv.2, le]⟩

/-- The reference price is `1 / 2+a`, the spread is `a + b`.
The variable `x` denotes shares of the new copy. -/
structure Entry (u v : Balance) (a b x : ℚ) : Prop where
  solvent : v.funded
  zero : -3 ≤ v.top - x
  value : (1 / 2 - a) * v.bottom + (1 / 2 - b) * v.top + (a + b) * (v.top - x) =
    (1 / 2 - a) * u.bottom + (1 / 2 + a) * u.top

namespace Entry

variable {u v : Balance} {a b x : ℚ}

theorem capital (s : Entry u v a b x) (before : u.ready) (ha : Box a) :
    (1 / 2 - a) * (v.bottom + 3) + (1 / 2 - b) * (v.top + 3) + (a + b) * (v.top - x + 3) ≤ 12 := by
  linarith only [s.value, mul_le_mul_of_nonneg_left before.2.1
    (show 0 ≤ 1 / 2 - a by linarith [ha.2]), mul_le_mul_of_nonneg_left before.2.2
      (show 0 ≤ 1 / 2 + a by linarith [ha.1])]

theorem bounds (s : Entry u v a b x) (before : u.ready) (ha : Box a) (hb : Box b) :
    v.bottom ≤ 45 ∧ v.top ≤ 45 ∧ (1 / 4 ≤ a + b → v.top - x ≤ 45) := by
  have low : (1 / 4) * (v.bottom + 3) ≤ (1 / 2 - a) * (v.bottom + 3) :=
    mul_le_mul_of_nonneg_right (by linarith only [ha.2]) (by linarith only [s.solvent.1])
  have high : (1 / 4) * (v.top + 3) ≤ (1 / 2 - b) * (v.top + 3) :=
    mul_le_mul_of_nonneg_right (by linarith only [hb.2]) (by linarith only [s.solvent.2])
  have nn : 0 ≤ v.top - x + 3 := by linarith only [s.zero]
  have all := s.capital before ha
  have pair : (1 / 4) * (v.bottom + 3) + (1 / 4) * (v.top + 3) ≤ 12 := by
    linarith only [low, high, all, mul_nonneg (add_nonneg ha.1 hb.1) nn]
  exact ⟨by linarith only [pair, s.solvent.2], by linarith only [pair, s.solvent.1],
    fun outer => by linarith only [s.solvent.1, s.solvent.2, low, high, all,
      mul_le_mul_of_nonneg_right outer nn]⟩

theorem gain (s : Entry u v a b x) (before : u.ready) (ha : Box a) (hb : Box b) :
    v.mean - u.mean ≤ (a + b) * (x + 60) := by
  obtain ⟨low, _, _⟩ := s.bounds before ha hb
  have cost : v.bottom - v.top - u.bottom + u.top ≤ 60 := by
    linarith only [low, s.solvent.2, before.1.1, before.2.2]
  unfold Balance.mean
  linarith only [s.value, mul_le_mul_of_nonneg_left cost ha.1, hb.1]

theorem up (s : Entry u v a b x) (before : u.ready) (ha : Box a) (hb : Box b) : x ≤ 120 := by
  linarith only [(s.bounds before ha hb).2.1, s.zero]

theorem outer (s : Entry u v a b x) (before : u.ready) (ha : Box a) (hb : Box b)
    (edge : 1 / 4 ≤ a + b) : -48 ≤ x := by
  linarith only [(s.bounds before ha hb).2.2 edge, s.solvent.2]

end Entry

/-- The bound on the new exposure holds for each firm. The mean
capital is controlled for the pair, allowing them to offset one another. -/
theorem clear {u v : Balance} {left right : ℚ → ℚ → Balance} {x y : ℚ → ℚ → ℚ}
    (hu : u.funded) (hv : v.funded) (budget : u.mean + v.mean ≤ 0)
    (l : ∀ a, Box a → ∀ b, Box b → Entry u (left a b) a b (x a b))
    (r : ∀ a, Box a → ∀ b, Box b → Entry v (right a b) a b (y a b))
    (hx : Vertical x) (hy : Vertical (fun b a => y a b)) :
    ∃ a, Box a ∧ ∃ b, Box b ∧ (left a b).mean + (right a b).mean ≤ 0 ∧
      -241 ≤ x a b ∧ -241 ≤ y a b := by
  have ru := Balance.ready_of_sum hu hv budget
  have rv := Balance.ready_of_sum hv hu (by rwa [add_comm])
  let E (a b : ℚ) := (left a b).mean + (right a b).mean
  have gain (a) (ha : Box a) (b) (hb : Box b) : E a b ≤ (a + b) * (x a b + y a b + 120) := by
    unfold E
    linarith only [(l a ha b hb).gain ru ha hb, (r a ha b hb).gain rv ha hb, budget]
  exact exists_pair_of_margin (M := 48) (by norm_num) (by norm_num)
    (fun a ha b hb => ⟨(l a ha b hb).up ru ha hb, (r a ha b hb).up rv ha hb⟩)
    (fun a ha b hb eq => ⟨(l a ha b hb).outer ru ha hb eq.ge,
      (r a ha b hb).outer rv ha hb eq.ge⟩) gain hx hy

end Rati.LogicalInduction.Universal.Effective.Corner
