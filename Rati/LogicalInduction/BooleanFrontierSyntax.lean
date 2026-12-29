/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontier
import Rati.LogicalInduction.Propositional

/-!
# Adding conjunction can destroy unrestricted logical induction

With 0/1 atoms, extending the syntax by negation and conjunction preserves
the distinction between profiles. The extension does change the portfolios
available to traders. We give a countable symmetric incidence relation for
which each finite sample of worlds can already be labelled arbitrarily by
a single atom. Atoms alone admit fair prices against *every* schedule.
After closure under the connectives there is no such market.
-/

namespace Rati.LogicalInduction.BooleanFrontier

variable {Φ R : Type*} [Field R]

open Universal (Centered li_of_centered)

variable {World : Type*}

/-- Add negation and product conjunction. This includes the classical case. -/
def extend (v : Φ → R) : PropExpr Φ Unit → R :=
  PropExpr.fold v (1 - ·) (fun _ x y => x * y)

theorem extend_injective : Function.Injective (extend (Φ := Φ) (R := R)) := by
  intro u v h
  exact funext fun i => congrFun h (.atom i)

theorem extend_products (eval : World → Φ → R) (s : Set World) :
    Products ((extend ∘ eval) '' s) := by
  intro a b
  apply (Replicates.coord (.binary () a b)).congr
  rintro _ ⟨_, _, rfl⟩
  rfl

variable [LinearOrder R] [IsStrictOrderedRing R]

theorem extend_unit {v : Φ → R} (unit : ∀ i, 0 ≤ v i ∧ v i ≤ 1) (φ : PropExpr Φ Unit) :
    0 ≤ extend v φ ∧ extend v φ ≤ 1 := by
  refine PropExpr.invariant v _ _ (fun d => 0 ≤ d ∧ d ≤ 1) unit ?_ ?_ φ
  · exact fun _ h => ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩
  · intro _ x y hx hy
    exact ⟨mul_nonneg hx.1 hy.1, (mul_le_of_le_one_left hy.1 hx.2).trans hy.2⟩

/-- The finite side of the criterion can be tested entirely on atoms. -/
theorem extend_iff [Archimedean R] {eval : World → Φ → R} {W : WorldStream World}
    (unit : ∀ w ∈ W.atDay 0, ∀ i, 0 ≤ eval w i ∧ eval w i ≤ 1) :
    (∃ P, IsLogicalInductorStream W (extend ∘ eval) Set.univ P) ↔
      ∃ n, (eval '' W.atDay n).Finite := by
  rw [products_iff _ (extend_products eval (W.atDay 0))]
  · simp_rw [Set.image_comp, Set.finite_image_iff extend_injective.injOn]
  · intro φ
    refine ⟨1, fun w hw => ?_⟩
    obtain ⟨lo, hi⟩ := extend_unit (unit w hw) φ
    rwa [Function.comp_apply, abs_of_nonneg lo]

/-- Finite portfolios see only finite coordinate sets. For depth one,
reflections need only exist on those coordinates. -/
theorem centered_of_reflections {eval : World → Φ → R} {s : Set World} {p : Φ → R}
    (reflect : ∀ w ∈ s, ∀ t : Finset Φ, ∃ u ∈ s, ∀ φ ∈ t, eval u φ = 2 * p φ - eval w φ) :
    Centered s eval p 1 := by
  intro h risk w hw
  obtain ⟨u, hu, swap⟩ := reflect w hw h.support
  have e : portfolioProfit (fun _ => p) eval h u 0 =
      -portfolioProfit (fun _ => p) eval h w 0 := by
    simp only [portfolioProfit, Finsupp.sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i hi => by rw [swap i hi]; ring
  linarith [risk u hu]

namespace Patterns

private theorem codes (t : Finset ℕ) :
    ∃ n : ℕ, ∀ i, n.testBit i = true ↔ i ∈ t := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert i t _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨2 ^ i ||| n, fun j => ?_⟩
    simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
      hn, Finset.mem_insert, eq_comm (a := i)]

/-- Encode arbitrary finite incidence lists at arbitrarily large indices. -/
def bit (w i : ℕ) : ℚ :=
  if (Nat.unpair (max w i)).1.testBit (min w i) then 1 else 0

theorem symm (w i : ℕ) : bit w i = bit i w := by
  simp only [bit, min_comm w, max_comm w]

theorem unit (w i : ℕ) : 0 ≤ bit w i ∧ bit w i ≤ 1 := by
  unfold bit
  split <;> norm_num

/-- Any prescribed 0/1 pattern on a finite set of atoms occurs. -/
theorem rows (s t : Finset ℕ) : ∃ w, ∀ i ∈ s, bit w i = if i ∈ t then 1 else 0 := by
  obtain ⟨n, hn⟩ := codes t
  let w := Nat.pair n (s.sup id + 1)
  refine ⟨w, fun i hi => ?_⟩
  have le : i ≤ w :=
    (Finset.le_sup (f := id) hi).trans ((Nat.le_succ _).trans (Nat.right_le_pair ..))
  simp [bit, min_eq_right le, max_eq_left le, w, hn]

/-- Any prescribed 0/1 pattern on a finite set of worlds is a *single claim*. -/
theorem columns (s t : Finset ℕ) : ∃ i, ∀ w ∈ s, bit w i = if w ∈ t then 1 else 0 := by
  obtain ⟨i, hi⟩ := rows s t
  exact ⟨i, fun w hw => (symm w i).trans (hi w hw)⟩

theorem injective : Function.Injective bit := by
  intro u v eq
  by_contra h
  obtain ⟨i, hi⟩ := columns {u, v} {v}
  have a := hi u (by simp)
  have b := hi v (by simp)
  simp [eq, h, b] at a

theorem half : Centered Set.univ bit (fun _ => 1 / 2) 1 := by
  apply centered_of_reflections
  intro w _ t
  obtain ⟨u, hu⟩ := rows t (t.filter fun i => bit w i = 0)
  refine ⟨u, Set.mem_univ _, fun i hi => ?_⟩
  simp only [hu i hi, Finset.mem_filter, and_iff_right hi]
  unfold bit
  split <;> norm_num

theorem atom_market :
    IsLogicalInductorStream (.const Set.univ) bit Set.univ (fun _ _ => 1 / 2) :=
  li_of_centered half

theorem no_packing : ¬ Packs (Set.range bit) := by
  intro packed
  rw [← Set.image_univ] at packed
  exact Set.infinite_range_of_injective injective (by
    simpa only [Set.image_univ] using finite_of_centered half packed)

theorem no_extended_market :
    ¬ ∃ P, IsLogicalInductorStream (.const Set.univ) (extend ∘ bit) Set.univ P := by
  rw [extend_iff (fun w _ => unit w)]
  rintro ⟨n, hn⟩
  exact Set.infinite_range_of_injective injective (by
    simpa only [WorldStream.const, Set.image_univ] using hn)

end Patterns

end Rati.LogicalInduction.BooleanFrontier
