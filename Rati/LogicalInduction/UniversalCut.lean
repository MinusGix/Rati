/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalVariation
import Mathlib.Order.Zorn

/-!
# Consistent lower prices for finite portfolios

A pair `(q, b)` asks for a price of at least `b` for the portfolio `q`.
The only inconsistency is demanding positive money for zero shares after
adding demands and scaling them by nonnegative amounts. A consistent cone
of demands can always decide every comparison, including over the rationals.
This step does not assert that the resulting cuts have values in the field.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P : Market Φ R}

abbrev QuoteCone (Φ R : Type*) [Zero R] := Set (Portfolio Φ R × R)

/-- All cash bounds are correct and all consequences of addition and positive
scaling are included. -/
structure Coherent (C : QuoteCone Φ R) : Prop where
  cash : ∀ b : R, (0, b) ∈ C ↔ b ≤ 0
  add : ∀ {q r b t}, (q, b) ∈ C → (r, t) ∈ C → (q + r, b + t) ∈ C
  scale : ∀ {q b}, (q, b) ∈ C → ∀ a : R, 0 ≤ a → (a • q, a * b) ∈ C

/-- One of the two weak inequalities is available for every threshold. -/
def Decides (C : QuoteCone Φ R) : Prop :=
  ∀ q b, (q, b) ∈ C ∨ (-q, -b) ∈ C

variable {C : QuoteCone Φ R} {q : Portfolio Φ R} {b t : R}

theorem Coherent.weaken (h : Coherent C) (hq : (q, b) ∈ C) (ht : t ≤ b) :
    (q, t) ∈ C := by
  simpa using h.add hq ((h.cash (t-b)).mpr (sub_nonpos.mpr ht))

theorem Coherent.compare (h : Coherent C) (hq : (q, b) ∈ C) (ht : (-q, -t) ∈ C) :
    b ≤ t := by
  have eq := h.add hq ht
  rw [add_neg_cancel, h.cash, ← sub_eq_add_neg] at eq
  exact sub_nonpos.mp eq

/-- A demand can be adjoined up to every known upper bound, including equality. -/
theorem Coherent.adjoin (h : Coherent C)
    (room : ∀ t, (-q, -t) ∈ C → b ≤ t) :
    ∃ D : QuoteCone Φ R, Coherent D ∧ C ⊆ D ∧ (q, b) ∈ D := by
  let D : QuoteCone Φ R := {z | ∃ r t, (r, t) ∈ C ∧ ∃ a : R, 0 ≤ a ∧
    r + a • q = z.1 ∧ t + a * b = z.2}
  have inc : C ⊆ D := by
    rintro ⟨r, t⟩ hr
    exact ⟨r, t, hr, 0, le_rfl, by simp, by simp⟩
  refine ⟨D, ⟨?_, ?_, ?_⟩, inc, 0, 0, (h.cash 0).mpr le_rfl, 1, zero_le_one,
    by simp, by simp⟩
  · intro t
    refine ⟨?_, fun ht => inc ((h.cash t).mpr ht)⟩
    rintro ⟨r, u, hu, a, ha, er, eu⟩
    change r + a • q = 0 at er
    change u + a * b = t at eu
    rcases ha.eq_or_lt with e | pos
    · subst a
      simp only [zero_smul, add_zero, zero_mul] at er eu
      subst r t
      exact (h.cash _).mp hu
    by_contra! gt
    have lim := h.scale hu a⁻¹ (inv_nonneg.mpr pos.le)
    rw [eq_neg_of_add_eq_zero_left er, smul_neg, inv_smul_smul₀ pos.ne'] at lim
    have bound := room (-(a⁻¹ * u)) (by simpa using lim)
    rw [← div_eq_inv_mul] at bound
    have lim := (div_le_iff₀ pos).mp (show u / a ≤ -b by linarith)
    linarith
  · rintro _ _ _ _ ⟨r, u, hu, a, ha, er, eu⟩ ⟨s, v, hv, c, hc, es, ev⟩
    refine ⟨r+s, u+v, h.add hu hv, a+c, add_nonneg ha hc, ?_, ?_⟩
    · rw [add_smul, add_add_add_comm, er, es]
    · rw [add_mul, add_add_add_comm, eu, ev]
  · rintro _ _ ⟨r, u, hu, a, ha, er, eu⟩ c hc
    refine ⟨c • r, c*u, h.scale hu c hc, c*a, mul_nonneg hc ha, ?_, ?_⟩
    · rw [mul_smul, ← smul_add, er]
    · rw [mul_assoc, ← mul_add, eu]

/-- Adding a demand is safe whenever the opposite inequality is missing. -/
theorem Coherent.extend (h : Coherent C) (absent : (-q, -b) ∉ C) :
    ∃ D : QuoteCone Φ R, Coherent D ∧ C ⊆ D ∧ (q, b) ∈ D := by
  apply h.adjoin
  intro t hi
  by_contra! lt
  exact absent (h.weaken hi (neg_le_neg lt.le))

theorem Coherent.decide (h : Coherent C) :
    ∃ D : QuoteCone Φ R, C ⊆ D ∧ Coherent D ∧ Decides D := by
  let family := {D : QuoteCone Φ R | Coherent D}
  have upper (u) (sub : u ⊆ family) (chain : IsChain (· ⊆ ·) u) (live : u.Nonempty) :
      ∃ B ∈ family, ∀ A ∈ u, A ⊆ B := by
    refine ⟨⋃₀ u, ⟨?_, ?_, ?_⟩, fun _ hi => Set.subset_sUnion_of_mem hi⟩
    · intro t
      constructor
      · rintro ⟨A, ha, ht⟩
        exact ((sub ha : Coherent A).cash t).mp ht
      · obtain ⟨A, ha⟩ := live
        exact fun ht => ⟨A, ha, ((sub ha : Coherent A).cash t).mpr ht⟩
    · rintro _ _ _ _ ⟨A, ha, h₁⟩ ⟨B, hb, h₂⟩
      rcases chain.total ha hb with i | i
      · exact ⟨B, hb, (sub hb : Coherent B).add (i h₁) h₂⟩
      · exact ⟨A, ha, (sub ha : Coherent A).add h₁ (i h₂)⟩
    · rintro _ _ ⟨A, ha, h₁⟩ a pos
      exact ⟨A, ha, (sub ha : Coherent A).scale h₁ a pos⟩
  obtain ⟨D, inc, ok, maximal⟩ := zorn_subset_nonempty family upper C h
  refine ⟨D, inc, ok, fun q b => or_iff_not_imp_right.mpr fun hn => ?_⟩
  obtain ⟨E, he, sub, mem⟩ := (ok : Coherent D).extend hn
  exact maximal he sub mem

end Rati.LogicalInduction.Universal
