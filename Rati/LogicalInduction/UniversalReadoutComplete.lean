/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalReadout
import Rati.LogicalInduction.UniversalDensityDual

/-!
# The exact cost of an unobserved prediction

Over a complete price field, a lower bound on the spread left by every
combination of readings can be certified by one linear functional. It
annihilates the dictionary and is dominated by every spread bound.
The endpoint is included even if no approximating portfolio is optimal.
A small multiple can be added to any safe market without changing a
single dictionary price.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' p'' : Φ → R} {q : Portfolio Φ R}
  {K L d e ε B V : R} {i m n : ℕ} {g : ℕ → R}
  {r u v : ℕ → R} {s₀ a b c D G : R}
  {C E : QuoteCone Φ R}
  {ι : Type*} {books : ι → Portfolio Φ R}

namespace Dictionary

/-- A change of prices that costs zero on all the reports and at
most one spread on every bounded position, at every date. -/
def Annihilator (W : WorldStream World) (eval : World → Φ → R)
    (books : ι → Portfolio Φ R) (p : Φ → R) : Prop :=
  (∀ j, value p (books j) = 0) ∧ ∀ i, Within (W.atDay i) eval 0 p 1

omit [IsStrictOrderedRing R] in
/-- Every such price change is a lower bound on residual spread. -/
theorem Annihilator.bound (test : Annihilator W eval books p)
    (live : ∀ n, (W.atDay n).Nonempty) (u : Portfolio ι R)
    (width : Spread (W.atDay n) eval (q - Finsupp.linearCombination R books u) d) :
    |value p q| ≤ d := by
  obtain ⟨w, hw⟩ := live n
  have nn : 0 ≤ d := by simpa using width w hw w hw
  have zero : (fun j => value p (books j)) = 0 := funext test.1
  have h := test.2 n _ _ nn width
  rw [value_zero_left, zero_sub, abs_neg, sub_eq_add_neg, value_add, value_neg,
    value_combination, zero, value_zero_left, neg_zero, add_zero, one_mul] at h
  exact h

/-- Realize any common lower bound on the residual spread, even
when the best possible bound is never attained by a portfolio. -/
theorem annihilator_of_bound (lub : HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty)
    (width : Spread (W.atDay m) eval q d)
    (gap : ∀ n ≥ m, ∀ u t, Spread (W.atDay n) eval
      (q - Finsupp.linearCombination R books u) t → ε ≤ t) :
    ∃ p, Annihilator W eval books p ∧ ε ≤ value p q := by
  have room (t : R) (upper : (-q, -t) ∈ moduloBooks W eval books) : ε ≤ t := by
    obtain ⟨n, u, h⟩ := upper
    apply gap (max m n) (le_max_left ..) (-u)
    simp only [map_neg, sub_neg_eq_add]
    have small := h.neg.mono (W.anti (le_max_right m n))
    simpa only [neg_sub, sub_neg_eq_add, add_comm, neg_neg] using small
  obtain ⟨S, good, inc, demand⟩ := (coherent_moduloBooks live).adjoin room
  obtain ⟨C, sub, ok, tc⟩ := good.decide
  obtain ⟨p, quote⟩ := ok.price
  have exactBounds {z : Portfolio Φ R} {a b : R}
      (lo : (z, a) ∈ C) (hi : (-z, -b) ∈ C) : a ≤ value p z ∧ value p z ≤ b := by
    obtain ⟨x, mark⟩ := ok.has_mark tc lub lo hi
    rw [quote z x mark]
    exact ⟨mark.le ok lo, neg_le_neg_iff.mp (mark.neg.le ok hi)⟩
  have spread {i : ℕ} {z : Portfolio Φ R} {t : R} (small : Spread (W.atDay i) eval z t) :
      (z, -t) ∈ C := sub (inc ⟨i, 0, by simpa⟩)
  refine ⟨p, ⟨?_, ?_⟩, (exactBounds (sub demand) (spread width.neg)).1⟩
  · intro j
    have free' (u : Portfolio ι R) : (Finsupp.linearCombination R books u, 0) ∈ C :=
      sub (inc (free _ _ _ u))
    have lo : (books j, 0) ∈ C := by simpa using free' (Finsupp.single j 1)
    have hi : (-(books j), -(0 : R)) ∈ C := by simpa using free' (-Finsupp.single j 1)
    exact le_antisymm (exactBounds lo hi).2 (exactBounds lo hi).1
  intro i z t _ small
  rw [value_zero_left, zero_sub, abs_neg, one_mul, abs_le]
  exact exactBounds (spread small) (spread small.neg)

/-- Equality of lower bounds is a way of stating distance duality
without introducing a supremum or a norm on the language. -/
theorem residual_iff (lub : HasSuprema R) (live : ∀ i, (W.atDay i).Nonempty)
    (width : Spread (W.atDay m) eval q d) :
    (∀ n ≥ m, ∀ u t, Spread (W.atDay n) eval
      (q - Finsupp.linearCombination R books u) t → ε ≤ t) ↔
    ∃ p, Annihilator W eval books p ∧ ε ≤ value p q := by
  refine ⟨annihilator_of_bound lub live width, ?_⟩
  rintro ⟨p, test, gap⟩ n _ u t small
  exact gap.trans ((le_abs_self _).trans (test.bound live u small))

theorem Annihilator.direction (test : Annihilator W eval books p) :
    Direction W eval (fun _ => p) :=
  ⟨⟨0, 1, zero_le_one, fun i _ => test.2 i⟩, 0, 0, fun _ _ _ _ _ => by simp [tick]⟩

/-- A single constant displacement suffices to hide a persistent
disagreement from the observer, even on unbounded books. -/
theorem exact_challenge [Archimedean R] (lub : HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) (missing : ¬ Dense W eval books) :
    ∃ p, IsLogicalInductorStream W eval Set.univ (fun i => P i + p) ∧
      read P books = read (fun i => P i + p) books ∧
      ¬ Approaches W eval P (fun i => P i + p) := by
  unfold Dense at missing
  push Not at missing
  obtain ⟨m, q, d, nn, width, ε, pos, gap⟩ := missing
  obtain ⟨p, test, paid⟩ := annihilator_of_bound (books := books) (ε := ε) lub live width
    (fun i hi u _ small => le_of_not_gt fun lt =>
      gap i hi u (fun _ hw _ hv => (small _ hw _ hv).trans lt.le))
  obtain ⟨c, hc, tilted⟩ := test.direction.tilt safe
  refine ⟨c • p, tilted, ?_, ?_⟩
  · funext i j
    simp only [read, value_add_left, value_smul_left, test.1 j, mul_zero, add_zero]
  intro close
  have vanish := (approaches_tilt_iff (H := fun _ => p) hc.ne').mp close
  have ht : 0 < d + 1 := by positivity
  obtain ⟨n, h⟩ := vanish _ (div_pos pos ht)
  have lim := h (max m n) (le_max_right ..) q d nn (width.mono (W.anti (le_max_left ..)))
  simp only [Pi.zero_apply, value_zero_left, zero_sub, abs_neg] at lim
  have strict := mul_lt_mul_of_pos_left (lt_add_one d) (div_pos pos ht)
  rw [div_mul_cancel₀ _ ht.ne'] at strict
  exact strict.not_ge (paid.trans ((le_abs_self _).trans lim))

/-- Over a complete field, exact observation and identification
under vanishing errors have the same expressive power. -/
theorem exact_iff_dense [Archimedean R] (lub : HasSuprema R)
    (live : ∀ i, (W.atDay i).Nonempty)
    (safe : IsLogicalInductorStream W eval Set.univ P) :
    Exact W eval books ↔ Dense W eval books := by
  refine ⟨fun exactness => ?_, fun h => (h.determines live).exact live⟩
  by_contra missing
  obtain ⟨p, psafe, eq, apart⟩ := exact_challenge lub live safe missing
  apply apart
  refine exactness P _ safe psafe ⟨0, fun i _ _ => ?_⟩
  change Within _ _ (read P books i) (read (fun i => P i + p) books i) (0 : R)
  rw [eq]
  exact Within.refl _ _ _ le_rfl

end Dictionary
end Rati.LogicalInduction.Universal
