/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelQuotient

/-!
# How large a trade can depend on today's prices

A finite product of quote magnitudes, with each factor raised to
at least one, dominates each expression up to a constant. Repeated
claims in the product are allowed. The bound is needed only at a
single date with the past held fixed.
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


def factor (p : Φ → ℚ) (l : List Φ) := (l.map fun j => max 1 |p j|).prod

theorem one_le (p : Φ → ℚ) (l : List Φ) : 1 ≤ factor p l := by
  induction l with
  | nil => exact le_rfl
  | cons j _ ih => exact one_le_mul_of_one_le_of_one_le (le_max_left ..) ih

theorem append (p : Φ → ℚ) (l k : List Φ) :
    factor p (l ++ k) = factor p l * factor p k := by simp [factor]

def Moderate (y : (Φ → ℚ) → ℚ) :=
  ∃ b : ℚ, 0 < b ∧ ∃ l : List Φ, ∀ p, |y p| ≤ b * factor p l

theorem Moderate.bound (b : ℚ) (bp : 0 < b) (h : ∀ p, |y p| ≤ b) : Moderate y :=
  ⟨b, bp, [], fun p => by simpa [factor] using h p⟩

theorem Moderate.const (c : ℚ) : Moderate (fun _ : Φ → ℚ => c) :=
  .bound (|c|+1) (by positivity) fun _ => (le_add_of_nonneg_right zero_le_one)

theorem Moderate.pair (left : Moderate y) (right : Moderate z)
    {v : (Φ → ℚ) → ℚ} (le : ∀ p, |v p| ≤ |y p| + |z p|) : Moderate v := by
  obtain ⟨b, bp, l, h⟩ := left
  obtain ⟨c, cp, k, g⟩ := right
  refine ⟨b+c, add_pos bp cp, l++k, fun p => (le p).trans ?_⟩
  rw [append, add_mul]
  exact add_le_add ((h p).trans (mul_le_mul_of_nonneg_left
    (le_mul_of_one_le_right (zero_le_one.trans (one_le p l)) (one_le p k)) bp.le))
    ((g p).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_left (zero_le_one.trans (one_le p k)) (one_le p l)) cp.le))

theorem Moderate.add (left : Moderate y) (right : Moderate z) :
    Moderate (fun p => y p + z p) := left.pair right fun _ => abs_add_le ..

theorem Moderate.sub (left : Moderate y) (right : Moderate z) :
    Moderate (fun p => y p - z p) := left.pair right fun p => by
  simpa [sub_eq_add_neg] using abs_add_le (y p) (-z p)

theorem Moderate.mul (left : Moderate y) (right : Moderate z) :
    Moderate (fun p => y p * z p) := by
  obtain ⟨b, bp, l, h⟩ := left
  obtain ⟨c, cp, k, g⟩ := right
  refine ⟨b*c, mul_pos bp cp, l++k, fun p => ?_⟩
  rw [abs_mul, append, mul_mul_mul_comm]
  exact mul_le_mul (h p) (g p) (abs_nonneg _) ((abs_nonneg _).trans (h p))

theorem Moderate.feature (P : Market Φ ℚ) (n : ℕ) (f : ExpressibleFeature Φ ℚ) :
    Moderate (fun p => f.eval (Function.update P n p)) := by
  induction f with
  | const c => exact .const c
  | price i j =>
    by_cases eq : i = n
    · refine ⟨1, one_pos, [j], fun p => ?_⟩
      simp [eq, ExpressibleFeature.eval, factor]
    simpa [eq, ExpressibleFeature.eval] using (Moderate.const (Φ := Φ) (P i j))
  | add _ _ left right => exact left.add right
  | mul _ _ left right => exact left.mul right
  | max f g left right =>
    refine left.pair right fun p => ?_
    rw [ExpressibleFeature.eval]
    rcases le_total (f.eval (Function.update P n p)) (g.eval (Function.update P n p)) with l | r
    · rw [max_eq_right l]
      exact le_add_of_nonneg_left (abs_nonneg _)
    rw [max_eq_left r]
    exact le_add_of_nonneg_right (abs_nonneg _)
  | safeInv f _ =>
    refine .bound 1 one_pos fun p => ?_
    rw [ExpressibleFeature.eval]
    have high := le_max_left (1 : ℚ) (f.eval (Function.update P n p))
    have pos := one_pos.trans_le high
    rw [abs_of_pos (one_div_pos.mpr pos)]
    exact (div_le_one pos).mpr high

theorem book (P : Market Φ ℚ) (n : ℕ) (d : DayStrategy Φ ℚ) :
    ∃ F : Finset Φ, (∀ p, (d.toPortfolio (Function.update P n p)).support ⊆ F) ∧
      ∀ j, Moderate (fun p => d.toPortfolio (Function.update P n p) j) := by
  classical
  obtain ⟨l⟩ := d
  induction l with
  | nil => exact ⟨∅, by simp [DayStrategy.toPortfolio], fun _ => .const 0⟩
  | cons a l ih =>
    obtain ⟨F, sub, coeff⟩ := ih
    refine ⟨insert a.1 F, fun p => ?_, fun j => ?_⟩
    · exact Finsupp.support_add.trans (union_subset
        (Finsupp.support_single_subset.trans (by simp)) ((sub p).trans (subset_insert ..)))
    simp only [DayStrategy.toPortfolio, List.foldr_cons, Finsupp.add_apply, Finsupp.single_apply]
    by_cases hit : a.1 = j
    · simp only [ite_eq_left hit]
      exact (Moderate.feature P n a.2).add (coeff j)
    simp only [ite_eq_right hit, zero_add]
    exact coeff j

end Scaled
end Panel

end Rati.LogicalInduction.Compact
