/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanel
import Rati.LogicalInduction.CompactLanguageDictionary

/-!
# Trading on the failure of a finite test

There is no discontinuous choice of a winning portfolio. When its
advantage rises from half the threshold to the full threshold, a
continuous expression gradually transfers the account to that
portfolio. The total spread never exceeds one.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Panel

open Universal
open Adaptive (Policy)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {A : Set (Φ → ℚ)} {s : Set World} {p r : Φ → ℚ}
  {P Q : Market Φ ℚ} {e : ℕ → ℚ} {q : Portfolio Φ ℚ}
  {m n i : ℕ} {a b d ε : ℚ}

open Language (Legs order order_rank amount positions amount_positions quote_rank quote_value)

def edge (r p : Φ → ℚ) (q : Portfolio Φ ℚ) := value r q - value p q

theorem order_value (x : ExpressibleFeature Φ ℚ) (d : DayStrategy Φ ℚ)
    (l : Legs Φ) (P : Market Φ ℚ) (p : Φ → ℚ) :
    value p ((order x d l).toPortfolio P) =
      x.eval P * amount p l + value p (d.toPortfolio P) := by
  induction l with
  | nil => simp [order, amount]
  | cons z l ih =>
    simp only [order, DayStrategy.toPortfolio, List.foldr_cons, value_add, value_single,
      ExpressibleFeature.eval, amount] at ih ⊢
    rw [ih]
    ring

private theorem choose_order (r : Φ → ℚ) (n : ℕ) (a : ℚ) (q : Portfolio Φ ℚ)
    (d : DayStrategy Φ ℚ) (legal : d.rank ≤ n) :
    ∃ b : DayStrategy Φ ℚ, b.rank ≤ n ∧ ∀ P : Market Φ ℚ, ∀ p : Φ → ℚ,
      let t := ctsIndGt (a/2) (edge r (P n) q) (a/2)
      value p (b.toPortfolio P) = t * value p q + (1-t) * value p (d.toPortfolio P) := by
  let x : ExpressibleFeature Φ ℚ := .ctsIndGtFeature (a/2)
    (.sub (.const (value r q)) (Language.quote n (positions q))) (.const (a/2))
  let y : ExpressibleFeature Φ ℚ := .sub (.const 1) x
  have rx : x.rank ≤ n := by
    simp [x, ExpressibleFeature.rank_ctsIndGtFeature, ExpressibleFeature.rank, quote_rank]
  have ry : y.rank ≤ n := by simp [y, ExpressibleFeature.rank, rx]
  refine ⟨order x (d.scale y) (positions q),
    order_rank rx (DayStrategy.rank_scale_le _ _ ry legal) _, fun P p => ?_⟩
  simp only [order_value, amount_positions, DayStrategy.toPortfolio_scale, value_smul,
    y, x, ExpressibleFeature.eval_sub, ExpressibleFeature.eval_ctsIndGtFeature,
    ExpressibleFeature.eval, quote_value, edge]

private theorem gain {x y : ℚ} (pos : 0 < a) (nn : 0 ≤ y) :
    let t := ctsIndGt (a/2) x (a/2)
    let g := t*x + (1-t)*y
    0 ≤ g ∧ (a < x ∨ a/2 ≤ y → a/2 ≤ g) := by
  intro t g
  have tp : 0 ≤ t := ctsIndGt_nonneg ..
  have le : t ≤ 1 := ctsIndGt_le_one ..
  have first : t * (a/2) ≤ t*x := by
    rcases tp.eq_or_lt with zero | high
    · rw [← zero, zero_mul, zero_mul]
    exact mul_le_mul_of_nonneg_left (lt_of_ctsIndGt_pos (half_pos pos) high).le tp
  have rest := sub_nonneg.mpr le
  refine ⟨add_nonneg ((mul_nonneg tp (half_pos pos).le).trans first) (mul_nonneg rest nn), ?_⟩
  rintro (big | old)
  · have eq : t = 1 := ctsIndGt_eq_one_of_ge (half_pos pos) (by linarith)
    unfold g
    rw [eq, one_mul, sub_self, zero_mul, add_zero]
    exact (half_lt_self pos).le.trans big.le
  unfold g
  linarith only [first, mul_le_mul_of_nonneg_left old rest]

theorem response (n : ℕ) (r : Φ → ℚ) (pos : 0 < a) (F : Finset (Portfolio Φ ℚ)) :
    ∃ d : DayStrategy Φ ℚ, d.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      Spread s eval (d.toPortfolio P) 1 ∧ 0 ≤ edge r (P n) (d.toPortfolio P) ∧
      ((∃ q ∈ F, Spread s eval q 1 ∧ a < edge r (P n) q) →
        a/2 ≤ edge r (P n) (d.toPortfolio P)) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    refine ⟨.zero, Nat.zero_le _, fun P => ?_⟩
    simp [Spread, edge, DayStrategy.toPortfolio_zero]
  | @insert q F _ ih =>
    obtain ⟨d, legal, ok⟩ := ih
    by_cases wide : Spread s eval q 1
    · obtain ⟨b, rank, rule⟩ := choose_order r n a q d legal
      refine ⟨b, rank, fun P => ?_⟩
      obtain ⟨old, nn, earns⟩ := ok P
      let t := ctsIndGt (a/2) (edge r (P n) q) (a/2)
      have shift (p z : Φ → ℚ) : value p (b.toPortfolio P) - value z (b.toPortfolio P) =
          t * (value p q - value z q) + (1-t) * (value p (d.toPortfolio P) -
          value z (d.toPortfolio P)) := by
        rw [rule, rule]
        dsimp only [t]
        ring
      have paid := gain (x := edge r (P n) q) pos nn
      have eq : edge r (P n) (b.toPortfolio P) =
          t * edge r (P n) q + (1-t) * edge r (P n) (d.toPortfolio P) := shift r _
      rw [eq]
      refine ⟨fun w hw v hv => ?_, paid.1, ?_⟩
      · rw [shift]
        have tp : 0 ≤ t := ctsIndGt_nonneg ..
        have rp : 0 ≤ 1 - t := sub_nonneg.mpr (ctsIndGt_le_one ..)
        linarith only [mul_le_mul_of_nonneg_left (wide w hw v hv) tp,
          mul_le_mul_of_nonneg_left (old w hw v hv) rp]
      rintro ⟨p, mem, small, high⟩
      apply paid.2
      rcases mem_insert.mp mem with rfl | tail
      · exact .inl high
      exact .inr (earns ⟨p, tail, small, high⟩)
    refine ⟨d, legal, fun P => ⟨(ok P).1, (ok P).2.1, ?_⟩⟩
    rintro ⟨p, mem, small, high⟩
    rcases mem_insert.mp mem with rfl | tail
    · exact (wide small).elim
    exact (ok P).2.2 ⟨p, tail, small, high⟩

theorem respond (n : ℕ) (bad : a = 0 ∨ 0 < a ∧ ¬ Test s eval r A a) :
    ∃ d : DayStrategy Φ ℚ, d.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      Spread s eval (d.toPortfolio P) 1 ∧ 0 ≤ edge r (P n) (d.toPortfolio P) ∧
        (P n ∈ A → a/2 ≤ edge r (P n) (d.toPortfolio P)) := by
  rcases bad with rfl | ⟨pos, fail⟩
  · exact ⟨.zero, Nat.zero_le _, fun _ => by simp [DayStrategy.toPortfolio_zero, edge, Spread]⟩
  unfold Test at fail
  push Not at fail
  obtain ⟨F, miss⟩ := fail
  obtain ⟨d, rank, good⟩ := response (s := s) (eval := eval) n r pos F
  exact ⟨d, rank, fun P => ⟨(good P).1, (good P).2.1,
    fun ok => (good P).2.2 (miss _ ok)⟩⟩

end Panel

end Rati.LogicalInduction.Compact
