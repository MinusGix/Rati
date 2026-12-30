/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith

/-!
# How much can one reusable resource displace another?

Within one file, each request can use Direct, a definition or a lemma.
The two resources are paid for at most once each. The possible savings
on every request are given. This is a hindsight bound, before charging
for routing, with no coupling between the choices on different requests.
-/

@[expose] public section

namespace Rati.Bridge.AcquisitionSubstitution

variable {I : Type} [Fintype I] (e b : I → ℚ) (d c : ℚ)

/-- Signed value of paying the resource fee, using only profitable commands. -/
def alone (g : I → ℚ) (fee : ℚ) := (∑ i, max 0 (g i)) - fee

/-- Gross savings counted twice if one adds the two individual returns. -/
def overlap := ∑ i, min (max 0 (e i)) (max 0 (b i))

/-- Each resource is either available throughout this file or unavailable.
Direct is always available. When both are available take only one saving. -/
def account (expand buy : Bool) :=
  (∑ i, max (if expand then max 0 (e i) else 0) (if buy then max 0 (b i) else 0)) -
  (if expand then d else 0) - (if buy then c else 0)

def best := max (max 0 (alone e d)) (max (alone b c) (account e b d c true true))

theorem upper (expand buy : Bool) : account e b d c expand buy ≤ best e b d c := by
  cases expand <;> cases buy
  · simp only [account, Bool.false_eq_true, ↓reduceIte, max_self, Finset.sum_const_zero, sub_zero]
    exact (le_max_left _ _).trans (le_max_left _ _)
  · have h : account e b d c false true = alone b c := by simp [account, alone]
    rw [h]
    exact (le_max_left _ _).trans (le_max_right _ _)
  · have h : account e b d c true false = alone e d := by
      simp [account, alone]
    rw [h]
    exact (le_max_right _ _).trans (le_max_left _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem attained : ∃ expand buy, account e b d c expand buy = best e b d c := by
  unfold best
  rcases max_choice (max 0 (alone e d)) (max (alone b c) (account e b d c true true)) with h | h
  · rw [h]
    rcases max_choice 0 (alone e d) with s | s
    · exact ⟨false, false, by simp [s, account]⟩
    · exact ⟨true, false, by rw [s]; simp [account, alone]⟩
  · rw [h]
    rcases max_choice (alone b c) (account e b d c true true) with s | s
    · exact ⟨false, true, by rw [s]; simp [account, alone]⟩
    · exact ⟨true, true, s.symm⟩

theorem both :
    account e b d c true true = alone e d + alone b c - overlap e b := by
  have h : (∑ i, max (max 0 (e i)) (max 0 (b i))) + overlap e b =
      (∑ i, max 0 (e i)) + ∑ i, max 0 (b i) := by
    rw [overlap, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => max_add_min _ _
  simp only [account, alone, ↓reduceIte]
  linarith

/-- A lemma's advantage after a definition is available. The amount displaced
is capped by the cheap alternative's own net value, even when each is useful. -/
theorem incremental :
    best e b d c - max 0 (alone e d) =
      max 0 (alone b c - min (overlap e b) (max 0 (alone e d))) := by
  have ho : 0 ≤ overlap e b :=
    Finset.sum_nonneg fun _ _ => le_min (le_max_left _ _) (le_max_left _ _)
  rw [best, both]
  grind

/-- Paying for both is strictly better than every smaller menu precisely
when the shared savings fit inside the smaller individual net return. -/
theorem both_iff :
    max (max 0 (alone e d)) (alone b c) < account e b d c true true ↔
    overlap e b < min (alone e d) (alone b c) := by
  have ho : 0 ≤ overlap e b :=
    Finset.sum_nonneg fun _ _ => le_min (le_max_left _ _) (le_max_left _ _)
  rw [both, max_lt_iff, max_lt_iff, lt_min_iff]
  constructor
  · rintro ⟨⟨_, e'⟩, b'⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨e', b'⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith⟩

/-- The two gross totals and the amount saved twice can be recovered by
asking for the value at zero and two sufficiently high alternative fees. -/
def record := (alone e 0, alone b 0, overlap e b)

private theorem gross_nonneg (g : I → ℚ) : 0 ≤ alone g 0 := by
  rw [alone, sub_zero]
  exact Finset.sum_nonneg fun _ _ => le_max_left _ _

private theorem bounds : 0 ≤ overlap e b ∧ overlap e b ≤ alone e 0 ∧
    overlap e b ≤ alone b 0 := by
  simp only [alone, sub_zero, overlap]
  exact ⟨Finset.sum_nonneg fun _ _ => le_min (le_max_left _ _) (le_max_left _ _),
    Finset.sum_le_sum fun _ _ => min_le_left _ _,
    Finset.sum_le_sum fun _ _ => min_le_right _ _⟩

theorem quote :
    best e b d c = max (max 0 (alone e 0 - d))
      (max (alone b 0 - c) (alone e 0 - d + (alone b 0 - c) - overlap e b)) := by
  rw [best, both]
  simp [alone]

private theorem isolate_left (h : alone b 0 ≤ c) : best e b 0 c = alone e 0 := by
  have p := gross_nonneg e
  have o := (bounds e b).1
  rw [quote]
  grind

private theorem isolate_right (h : alone e 0 ≤ d) : best e b d 0 = alone b 0 := by
  have p := gross_nonneg b
  have o := (bounds e b).1
  rw [quote]
  grind

private theorem free : best e b 0 0 = alone e 0 + alone b 0 - overlap e b := by
  obtain ⟨_, hp, hq⟩ := bounds e b
  have h := gross_nonneg e
  rw [quote]
  grind

/-- Files of different lengths or types agree at every pair of
nonnegative fees exactly when their three-number records agree. -/
theorem record_iff {J : Type} [Fintype J] (e' b' : J → ℚ) :
    (∀ x y : ℚ, 0 ≤ x → 0 ≤ y → best e b x y = best e' b' x y) ↔
    record e b = record e' b' := by
  constructor
  · intro h
    have left := h 0 (max (alone b 0) (alone b' 0)) le_rfl
      ((gross_nonneg b).trans (le_max_left _ _))
    rw [isolate_left _ _ _ (le_max_left _ _), isolate_left _ _ _ (le_max_right _ _)] at left
    have right := h (max (alone e 0) (alone e' 0)) 0
      ((gross_nonneg e).trans (le_max_left _ _)) le_rfl
    rw [isolate_right _ _ _ (le_max_left _ _), isolate_right _ _ _ (le_max_right _ _)] at right
    have zero := h 0 0 le_rfl le_rfl
    rw [free, free] at zero
    have overlap_eq : overlap e b = overlap e' b' := by linarith
    rw [record, record, left, right, overlap_eq]
  · intro h x y _ _
    simp only [record, Prod.mk.injEq] at h
    rw [quote, quote, h.1, h.2.1, h.2.2]

end Rati.Bridge.AcquisitionSubstitution
