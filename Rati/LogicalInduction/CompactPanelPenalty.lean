/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelScaled

/-!
# Charging a failed amplified equality

For a portfolio paying a constant, the trader can buy either sign
at any scale without adding spread. Multiply its price discrepancy
by the square of the requested factor. The resulting advantage is
exactly the square of the tested error and is never negative, even
on price histories outside the allowed set.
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

open Filter
open Universal

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

namespace Scaled


open Language (positions amount_positions order order_rank quote_rank quote_value)

def multiplier (n : ℕ) : List Φ → ExpressibleFeature Φ ℚ
  | [] => .const 1
  | j :: l => .mul (.max (.const 1) (.max (.price n j) (.neg (.price n j)))) (multiplier n l)

theorem multiplier_rank (n : ℕ) (l : List Φ) : (multiplier n l).rank ≤ n := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons j l ih => simp [multiplier, ExpressibleFeature.rank, ih]

theorem multiplier_eval (P : Market Φ ℚ) (n : ℕ) (l : List Φ) :
    (multiplier n l).eval P = factor (P n) l := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [multiplier, ExpressibleFeature.eval, ih]
    simp [factor, ExpressibleFeature.eval, abs_eq_max_neg]

theorem penalty (r : Φ → ℚ) (n : ℕ) (E : Finset (Check Φ)) :
    ∃ d : DayStrategy Φ ℚ, d.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      Spread s eval (d.toPortfolio P) 0 ∧ 0 ≤ edge r (P n) (d.toPortfolio P) ∧
      (¬ (∀ x ∈ E, Pass s eval r (P n) x) → 1 ≤ edge r (P n) (d.toPortfolio P)) := by
  classical
  induction E using Finset.induction_on with
  | empty => exact ⟨.zero, Nat.zero_le _, fun _ => by
      simp [DayStrategy.toPortfolio_zero, edge, Spread]⟩
  | @insert x E _ ih =>
    obtain ⟨d, legal, good⟩ := ih
    by_cases flat : Spread s eval x.1 0
    case neg =>
      refine ⟨d, legal, fun P => ⟨(good P).1, (good P).2.1, fun fail =>
        (good P).2.2 fun pass => fail ?_⟩⟩
      rintro y hy
      rcases mem_insert.mp hy with rfl | mem
      · exact fun h => (flat h).elim
      exact pass _ mem
    let f := multiplier n x.2
    let y : ExpressibleFeature Φ ℚ := .mul (.mul f f)
      (.sub (.const (value r x.1)) (Language.quote n (positions x.1)))
    let new := order y d (positions x.1)
    have rank : y.rank ≤ n := by
      simp [y, f, ExpressibleFeature.rank, multiplier_rank, quote_rank]
    refine ⟨new, order_rank rank legal _, fun P => ?_⟩
    obtain ⟨width, nn, high⟩ := good P
    have quote (p : Φ → ℚ) :
        value p (new.toPortfolio P) = y.eval P * value p x.1 + value p (d.toPortfolio P) := by
      rw [show new = order y d (positions x.1) from rfl, order_value, amount_positions]
    have eq : edge r (P n) (new.toPortfolio P) =
        (factor (P n) x.2 * edge r (P n) x.1)^2 + edge r (P n) (d.toPortfolio P) := by
      rw [edge, quote, quote]
      simp only [edge, y, f, ExpressibleFeature.eval, ExpressibleFeature.eval_sub,
        quote_value, amount_positions, multiplier_eval]
      ring
    rw [eq]
    refine ⟨fun w hw v hv => ?_, add_nonneg (sq_nonneg _) nn, fun fail => ?_⟩
    · rw [quote, quote, flat_eq flat hw hv, add_sub_add_left_eq_sub]
      exact width w hw v hv
    by_cases pass : Pass s eval r (P n) x
    · refine (high (fun valid => fail ?_)).trans (le_add_of_nonneg_left (sq_nonneg _))
      intro z hz
      rcases mem_insert.mp hz with rfl | mem
      · exact pass
      exact valid _ mem
    have big : 1 < |factor (P n) x.2 * edge r (P n) x.1| :=
      lt_of_not_ge fun le => pass fun _ => le
    have enough := one_le_mul_of_one_le_of_one_le big.le big.le
    rw [← sq, sq_abs] at enough
    exact enough.trans (le_add_of_nonneg_right nn)

theorem respond (n : ℕ) (pos : 0 < a) (one : a ≤ 1) (bad : ¬ Test s eval r A a) :
    ∃ d : DayStrategy Φ ℚ, d.rank ≤ n ∧ ∀ P : Market Φ ℚ,
      Spread s eval (d.toPortfolio P) 1 ∧ 0 ≤ edge r (P n) (d.toPortfolio P) ∧
        (P n ∈ A → a/2 ≤ edge r (P n) (d.toPortfolio P)) := by
  obtain ⟨E, fail⟩ := not_forall.mp bad
  obtain ⟨d, legal, good⟩ := Panel.respond n (.inr ⟨pos, fail⟩)
  obtain ⟨z, rank, fine⟩ := penalty (eval := eval) (s := s) r n E
  refine ⟨d.add z, by rw [DayStrategy.rank_add]; exact max_le legal rank, fun P => ?_⟩
  obtain ⟨width, nn, high⟩ := good P
  obtain ⟨flat, extra, pay⟩ := fine P
  have add (q h : Portfolio Φ ℚ) : edge r (P n) (q + h) = edge r (P n) q + edge r (P n) h := by
    simp only [edge, value_add]
    ring
  rw [DayStrategy.toPortfolio_add, add]
  refine ⟨by simpa only [add_zero] using width.add flat, add_nonneg nn extra, fun inside => ?_⟩
  by_cases pass : ∀ x ∈ E, Pass s eval r (P n) x
  · exact (high ⟨inside, pass⟩).trans (le_add_of_nonneg_right extra)
  linarith only [pay pass, nn, one]

end Scaled
end Panel

end Rati.LogicalInduction.Compact
