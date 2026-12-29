/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveCorner
import Rati.LogicalInduction.EffectiveSpreadMatch

/-!
# The obstruction to matching with finite menus

In the matching construction, a full sale by one reader forces a
sale somewhere on each nearby row obtained by moving only the other
reader's price. This propagates the sale across the square. At its
outside edge the rule would require both readers to buy.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner

open Rati.LogicalInduction.Universal.Effective.Spread

/-- Uniform control in the other price prevents a pair of readers
from matching through the entire transition band. -/
theorem not_match {k : ℕ} {d x y : ℚ → ℚ → ℚ}
    (low : d 0 0 < Signal.limit k / 2)
    (high : ∀ a, Box a → ∀ b, Box b → a + b = 1 / 4 → Signal.limit k < d a b)
    (hx : Vertical x) (hy : Vertical (fun b a => y a b)) :
    ¬ ∀ a, Box a → ∀ b, Box b → Match k (d a b) (x a b) (y a b) := by
  intro ok
  obtain ⟨r, hr, dx⟩ := hx.step one_pos
  obtain ⟨s, hs, dy⟩ := hy.step one_pos
  let sale := fun a b => x a b < 1 ∨ y a b < 1
  have z : Box 0 := ⟨le_rfl, by norm_num⟩
  have start : sale 0 0 := by
    by_contra buy
    exact low.not_ge ((ok 0 z 0 z).buy buy).1
  have step (a) (ha : Box a) (b) (hb : Box b) (hit : sale a b)
      (h : ℚ) (hp : 0 < h) (small : h ≤ min r s) (ea : Box (a + h)) (eb : Box (b + h)) :
      sale (a + h) b ∨ sale a (b + h) := by
    have nn := Nat.cast_nonneg (α := ℚ) k
    rcases ((ok a ha b hb).sell hit).2 with left | right
    · exact .inr (.inl (by
        linarith only [nn, left, dx a ha b hb h hp.le (le_min_iff.mp small).1 eb]))
    exact .inl (.inr (by
      linarith only [nn, right, dy b hb a ha h hp.le (le_min_iff.mp small).2 ea]))
  obtain ⟨a, ha, b, hb, hit, eq⟩ := walk (F := sale) start (lt_min hr hs) step
  exact (high a ha b hb eq).not_ge ((ok a ha b hb).sell hit).1

variable {σ τ Φ : Type*} {n k : ℕ} {f : ℚ → σ} {g : ℚ → τ}

/-- Only the Lipschitz constants of the selected expressions must be
bounded. Finiteness of the expressions is one sufficient condition. -/
private theorem feature_vertical (P : ℚ → ℚ → Market Φ ℚ)
    (unit : ∀ a, Box a → ∀ b, Box b → Reader.UnitPrices (P a b))
    (past : ∀ a b c, ∀ i < n, P a b i = P a c i)
    (dist : ∀ a b c j, |P a b n j - P a c n j| ≤ |b - c|)
    (u : ℚ → ExpressibleFeature Φ ℚ) (rank : ∀ a, (u a).rank ≤ n)
    (cap : BddAbove (Set.range fun a => (u a).lip)) :
    Vertical (fun a b => (u a).eval (P a b)) := by
  classical
  obtain ⟨L, bound⟩ := cap
  have le (a) : (u a).lip ≤ L := bound (Set.mem_range_self a)
  refine ⟨L, (u 0).lip_nonneg.trans (le 0), fun a ha b hb c hc => ?_⟩
  exact ((u a).abs_eval_sub_le n (unit a ha b hb) (unit a ha c hc)
    (rank a) (past a b c) (abs_nonneg (b - c)) (fun j _ => dist a b c j)).trans
    (mul_le_mul_of_nonneg_right (le a) (abs_nonneg _))

variable {l : Orders σ Φ} {r : Orders τ Φ}

/-- At every date and positive stage a compatible pair would have to
allow arbitrarily large sensitivities on at least one side. -/
theorem not_match_of_bounded (claim : ℕ → Φ) (pos : 1 ≤ k)
    (left : BddAbove (Set.range fun z => (l.size n k (f z)).lip))
    (right : BddAbove (Set.range fun z => (r.size n k (g z)).lip)) :
    ¬ ∀ P, Reader.UnitPrices P → Match k (priceGap claim P n)
      (l.atPrice f (fun _ => none) P n k) (r.atPrice g (fun i => some (claim i)) P n k) := by
  let P : ℚ → ℚ → Market (Option Φ) ℚ := fun a b i j =>
    if i < n then 0 else j.elim (1 / 2 + a) (fun _ => 1 / 2 - b)
  have unit (a) (ha : Box a) (b) (hb : Box b) : Reader.UnitPrices (P a b) := by
    intro i j
    unfold P
    split
    · norm_num
    cases j <;> simp only [Option.elim] <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]
  have past (a b i) (hi : i < n) : P a b i = 0 := by
    funext j
    simp [P, hi]
  let x (a b) := (l.size n k (f (1 / 2 + a))).eval (P a b)
  let y (a b) := (r.size n k (g (1 / 2 - b))).eval (P a b)
  have hx : Vertical x := by
    refine feature_vertical (n := n) P unit
      (fun a b c i hi => (past a b i hi).trans (past a c i hi).symm)
      ?_ (fun a => l.size n k (f (1 / 2 + a))) (fun _ => l.rank ..) ?_
    · intro a b c j
      cases j <;> simp [P, Option.elim, abs_sub_comm]
    apply left.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨1 / 2 + a, rfl⟩
  have hy : Vertical (fun b a => y a b) := by
    refine feature_vertical (n := n) (fun b a => P a b) (fun b hb a ha => unit a ha b hb)
      (fun b a c i hi => (past a b i hi).trans (past c b i hi).symm)
      ?_ (fun b => r.size n k (g (1 / 2 - b))) (fun _ => r.rank ..) ?_
    · intro b a c j
      cases j <;> simp [P, Option.elim]
    apply right.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨1 / 2 - b, rfl⟩
  have small : Signal.limit k < 1 / 4 :=
    (Moving.Gate.limit_anti pos).trans_lt (by norm_num [Signal.limit])
  intro ok
  apply not_match (k := k) (d := fun a b => a + b)
    (by simpa using half_pos (Moving.Gate.limit_unit k).1)
    (fun _ _ _ _ eq => small.trans_eq eq.symm) hx hy
  intro a ha b hb
  simpa [priceGap, P, Orders.atPrice, x, y, Option.elim, sub_eq_add_neg, add_assoc,
    add_comm, add_left_comm] using ok _ (unit a ha b hb)

/-- Even a single date and stage with two finite menus obstructs
universal compatibility. No common bound across dates is needed. -/
theorem not_compatible (claim : ℕ → Φ) (pos : 1 ≤ k)
    (left : (Set.range fun z => l.size n k (f z)).Finite)
    (right : (Set.range fun z => r.size n k (g z)).Finite) :
    ¬ ∀ P, Reader.UnitPrices P → Team.Compatible claim f g l r P := by
  intro ok
  apply not_match_of_bounded (n := n) (l := l) (r := r) (f := f) (g := g) claim pos
  · apply (left.image ExpressibleFeature.lip).bddAbove.mono
    rintro _ ⟨a, rfl⟩
    exact ⟨_, ⟨a, rfl⟩, rfl⟩
  · apply (right.image ExpressibleFeature.lip).bddAbove.mono
    rintro _ ⟨b, rfl⟩
    exact ⟨_, ⟨b, rfl⟩, rfl⟩
  exact fun P unit => ok P unit n k

end Rati.LogicalInduction.Universal.Effective.Corner
