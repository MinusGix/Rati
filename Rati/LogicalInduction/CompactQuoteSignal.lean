/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementLawGrowth
import Rati.LogicalInduction.CompactAnnouncementCoverageConvex

/-!
# A price that can be read but whose claim cannot be held

One claim pays zero and has price x in the interval (0,1].
The other pays an arbitrary rational w and has price y at
least one. Compare free choices with the constraint x*y ≥ 1.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Signal

open Announcement Announcement.Laws Announcement.Coverage
open BooleanFrontier
open Announcement.Mixtures (gain)
open Universal (FiniteUpside)

variable {x y t u : ℚ} {p : Bool → ℚ} {a : Gamble Bool ℚ} {q : Portfolio Bool ℚ}

def row (x y : ℚ) (i : Bool) := if i then y else x

def pay (w : ℚ) := row 0 w

def worlds : WorldStream ℚ := .const Set.univ

def separate : Set (Bool → ℚ) := {p | 0 < p false ∧ p false ≤ 1 ∧ 1 ≤ p true}

def linked : Set (Bool → ℚ) := {p | p ∈ separate ∧ 1 ≤ p false * p true}

theorem reciprocal (pos : 0 < x) (le : x ≤ 1) : row x x⁻¹ ∈ linked :=
  ⟨⟨pos, le, (one_le_inv₀ pos).mpr le⟩, (mul_inv_cancel₀ pos.ne').ge⟩

theorem match_x (fit : p ∈ separate) : ∃ r ∈ linked, r false = p false :=
  ⟨_, reciprocal fit.1 fit.2.1, rfl⟩

theorem match_y (fit : p ∈ separate) : ∃ r ∈ linked, r true = p true :=
  ⟨row 1 (p true), ⟨⟨one_pos, le_rfl, fit.2.2⟩, fit.2.2.trans_eq (one_mul (p true)).symm⟩, rfl⟩

theorem same (j : Bool) : (fun p : Bool → ℚ => p j) '' linked =
    (fun p : Bool → ℚ => p j) '' separate := by
  refine Set.Subset.antisymm (Set.image_mono (fun _ hp => hp.1)) ?_
  rintro _ ⟨p, hp, rfl⟩
  cases j
  · exact match_x hp
  exact match_y hp

theorem amount (p : Bool → ℚ) (q : Portfolio Bool ℚ) :
    Universal.value p q = q true * p true + q false * p false := by
  have h : Universal.value p q = ∑ j, q j * p j :=
    Finsupp.sum_of_support_subset _ (subset_univ _)
      (fun j a => a * p j) (fun _ _ => zero_mul _)
  rw [h, Fintype.sum_bool]

theorem actual (w : ℚ) (q : Portfolio Bool ℚ) :
    Universal.value (pay w) q = q true * w := by simp [amount, pay, row]

theorem no_holding (h : UnitStake.Floor Set.univ pay q) : q true = 0 := by
  obtain ⟨b, low⟩ := h
  by_contra ne
  have bad := low ((b-1) / q true) trivial
  rw [actual, mul_div_cancel₀ _ ne] at bad
  linarith only [bad]

theorem known_iff : Known Set.univ pay q ↔ q true = 0 := by
  constructor
  · intro law
    simpa only [actual, mul_one, mul_zero] using law 1 trivial 0 trivial
  intro eq v _ w _
  simp only [actual, eq, zero_mul]

theorem rigid : Rigid Set.univ pay :=
  fun _ low => known_iff.mpr (no_holding low)

theorem book (p : Bool → ℚ) (a : Gamble Bool ℚ) :
    value a p = a.1 + (a.2 true * p true + a.2 false * p false) :=
  congrArg (a.1 + ·) (amount p a.2)

theorem inactive (low : ∀ w ∈ Set.univ, 0 ≤ value a (pay w)) : a.2 true = 0 := by
  apply no_holding
  exact ⟨-a.1, fun w hw => neg_le_iff_add_nonneg'.mpr (low w hw)⟩

theorem same_books (fit : p ∈ separate) :
    ∃ r ∈ linked, ∀ a : Gamble Bool ℚ, (∀ w ∈ Set.univ, 0 ≤ value a (pay w)) →
      value a p = value a r := by
  obtain ⟨r, hr, eq⟩ := match_x fit
  exact ⟨r, hr, fun a low => by simp only [book, inactive low, zero_mul, eq]⟩

open Rati.Math.Sperner (InSimplex)

theorem lower_average {k : ℕ} {α f : Fin (k + 1) → ℚ} (dist : InSimplex α)
    (low : ∀ i, t ≤ f i) : t ≤ ∑ i, α i * f i := by
  have h := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (low i) (dist.1 i)
  rwa [← sum_mul, dist.2, one_mul] at h

theorem separate_convex : Mixes separate := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  obtain ⟨i, _, least⟩ := exists_min_image univ (fun j => f j false) univ_nonempty
  exact ⟨(fit i).1.trans_le (lower_average (f := fun j => f j false)
      dist (fun j => least j (mem_univ j))),
    Mixtures.bounded_average (x := fun j => f j false) dist (fun j => (fit j).2.1),
    lower_average (f := fun j => f j true) dist (fun j => (fit j).2.2)⟩

theorem tangent (fit : p ∈ linked) (t : ℚ) :
    2*t ≤ p false * t^2 + p true := by
  apply le_of_mul_le_mul_left _ fit.1.1
  linarith only [fit.2, sq_nonneg (p false * t - 1)]

theorem linked_convex : Mixes linked := by
  rintro _ ⟨k, f, α, fit, dist, rfl⟩
  let p := Mixtures.mean f α
  have base : p ∈ separate :=
    separate_convex ⟨k, f, α, fun i => (fit i).1, dist, rfl⟩
  have lower (t : ℚ) : 2*t ≤ p false * t^2 + p true := by
    have h := lower_average (f := fun i => f i false * t^2 + f i true)
      dist (fun i => tangent (fit i) t)
    simp only [mul_add, ← mul_assoc, sum_add_distrib, ← sum_mul] at h
    exact h
  refine ⟨base, ?_⟩
  change 1 ≤ p false * p true
  have pos : 0 < p false := base.1
  have bound := lower (p false)⁻¹
  field_simp at bound
  linarith only [bound]

end Signal

end Rati.LogicalInduction.Compact
