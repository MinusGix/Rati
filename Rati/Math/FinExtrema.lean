/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Prod

/-!
# Finite Extrema over Linearly Ordered Types

Domain-independent helpers for finite maxima (`finMax`) and minima (`finMin`) over nonempty finite
types `α` taking values in a linearly ordered type `R` (completely `ℝ`-free).

## Main definitions & results

* `finMax`, `finMin`: Finite maximum and minimum of `f : α → R` over `Finset.univ`.
* Characterizations & witness existence: `le_finMax`, `finMax_le_iff`, `finMax_exists`,
  `finMin_le`, `le_finMin_iff`, `finMin_exists`, `finMin_le_finMax`.
* Structural properties: monotonicity (`finMax_mono`, `finMin_mono`), constant evaluation
  (`finMax_const`, `finMin_const`), surjection invariance (`finMax_comp_surj`, `finMin_comp_surj`),
  translation (`finMax_add_const`, `finMax_const_add`, `finMin_add_const`, `finMin_const_add`),
  nonnegative scaling (`finMax_mul_nonneg`, `finMin_mul_nonneg`), and separable product additivity
  (`finMax_prod_add`, `finMin_prod_add`).
* `finMax_sub_finMax_bounds` & `abs_finMax_sub_le`: Algebraic `ℝ`-free difference and Lipschitz
  bounds for `finMax`.
-/

namespace Rati.Math

section FinExtrema

variable {α R : Type*} [Fintype α] [Nonempty α]

/-- Finite maximum `Finset.univ.sup' Finset.univ_nonempty f` for readability. -/
def finMax [LinearOrder R] (f : α → R) : R :=
  Finset.univ.sup' Finset.univ_nonempty f

/-- Finite minimum `Finset.univ.inf' Finset.univ_nonempty f` for readability. -/
def finMin [LinearOrder R] (f : α → R) : R :=
  Finset.univ.inf' Finset.univ_nonempty f

variable [LinearOrder R]

theorem le_finMax (f : α → R) (a : α) : f a ≤ finMax f :=
  Finset.le_sup' f (Finset.mem_univ a)

theorem finMax_le_iff {f : α → R} {c : R} : finMax f ≤ c ↔ ∀ a, f a ≤ c := by
  simp [finMax]

theorem finMax_exists (f : α → R) : ∃ a : α, finMax f = f a := by
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty f with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem finMin_le (f : α → R) (a : α) : finMin f ≤ f a :=
  Finset.inf'_le f (Finset.mem_univ a)

theorem le_finMin_iff {f : α → R} {c : R} : c ≤ finMin f ↔ ∀ a, c ≤ f a := by
  simp [finMin]

theorem finMin_exists (f : α → R) : ∃ a : α, finMin f = f a := by
  rcases Finset.exists_mem_eq_inf' Finset.univ_nonempty f with ⟨a, _, ha⟩
  exact ⟨a, ha⟩

theorem finMin_le_finMax (f : α → R) : finMin f ≤ finMax f :=
  le_trans (finMin_le f (Classical.arbitrary α)) (le_finMax f (Classical.arbitrary α))

theorem finMax_mono {f g : α → R} (h : ∀ a, f a ≤ g a) : finMax f ≤ finMax g :=
  finMax_le_iff.mpr fun a => le_trans (h a) (le_finMax g a)

theorem finMin_mono {f g : α → R} (h : ∀ a, f a ≤ g a) : finMin f ≤ finMin g :=
  le_finMin_iff.mpr fun a => le_trans (finMin_le f a) (h a)

theorem finMax_const (c : R) : finMax (fun _ : α => c) = c :=
  le_antisymm (finMax_le_iff.mpr fun _ => le_rfl)
    (le_finMax (fun _ : α => c) (Classical.arbitrary α))

theorem finMin_const (c : R) : finMin (fun _ : α => c) = c :=
  le_antisymm (finMin_le (fun _ : α => c) (Classical.arbitrary α))
    (le_finMin_iff.mpr fun _ => le_rfl)

theorem finMax_comp_surj {β : Type*} [Fintype β] [Nonempty β]
    (f : α → R) {g : β → α} (hg : Function.Surjective g) :
    finMax (fun b => f (g b)) = finMax f := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => le_finMax f (g b)
  · refine finMax_le_iff.mpr fun a => ?_
    rcases hg a with ⟨b, rfl⟩
    exact le_finMax (fun b => f (g b)) b

theorem finMin_comp_surj {β : Type*} [Fintype β] [Nonempty β]
    (f : α → R) {g : β → α} (hg : Function.Surjective g) :
    finMin (fun b => f (g b)) = finMin f := by
  apply le_antisymm
  · refine le_finMin_iff.mpr fun a => ?_
    rcases hg a with ⟨b, rfl⟩
    exact finMin_le (fun b => f (g b)) b
  · exact le_finMin_iff.mpr fun b => finMin_le f (g b)

theorem finMax_add_const [AddCommGroup R] [IsOrderedAddMonoid R] (f : α → R) (c : R) :
    finMax (fun a => f a + c) = finMax f + c := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => add_le_add (le_finMax f a) le_rfl
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    exact le_finMax (fun x => f x + c) a

theorem finMax_const_add [AddCommGroup R] [IsOrderedAddMonoid R] (c : R) (f : α → R) :
    finMax (fun a => c + f a) = c + finMax f := by
  have h : (fun a => c + f a) = (fun a => f a + c) := by funext a; exact add_comm c (f a)
  rw [h, finMax_add_const, add_comm]

theorem finMin_add_const [AddCommGroup R] [IsOrderedAddMonoid R] (f : α → R) (c : R) :
    finMin (fun a => f a + c) = finMin f + c := by
  apply le_antisymm
  · rcases finMin_exists f with ⟨a, ha⟩
    rw [ha]
    exact finMin_le (fun x => f x + c) a
  · exact le_finMin_iff.mpr fun a => add_le_add (finMin_le f a) le_rfl

theorem finMin_const_add [AddCommGroup R] [IsOrderedAddMonoid R] (c : R) (f : α → R) :
    finMin (fun a => c + f a) = c + finMin f := by
  have h : (fun a => c + f a) = (fun a => f a + c) := by funext a; exact add_comm c (f a)
  rw [h, finMin_add_const, add_comm]

theorem finMax_mul_nonneg [Field R] [IsStrictOrderedRing R]
    {d : R} (hd : 0 ≤ d) (f : α → R) :
    finMax (fun a => d * f a) = d * finMax f := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => mul_le_mul_of_nonneg_left (le_finMax f a) hd
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    exact le_finMax (fun x => d * f x) a

theorem finMin_mul_nonneg [Field R] [IsStrictOrderedRing R]
    {d : R} (hd : 0 ≤ d) (f : α → R) :
    finMin (fun a => d * f a) = d * finMin f := by
  apply le_antisymm
  · rcases finMin_exists f with ⟨a, ha⟩
    rw [ha]
    exact finMin_le (fun x => d * f x) a
  · exact le_finMin_iff.mpr fun a => mul_le_mul_of_nonneg_left (finMin_le f a) hd

theorem finMax_prod_add [AddCommGroup R] [IsOrderedAddMonoid R]
    {β : Type*} [Fintype β] [Nonempty β] (f : α → R) (g : β → R) :
    finMax (fun p : α × β => f p.1 + g p.2) = finMax f + finMax g := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun p => add_le_add (le_finMax f p.1) (le_finMax g p.2)
  · rcases finMax_exists f with ⟨a, ha⟩
    rcases finMax_exists g with ⟨b, hb⟩
    rw [ha, hb]
    exact le_finMax (fun p : α × β => f p.1 + g p.2) (a, b)

theorem finMin_prod_add [AddCommGroup R] [IsOrderedAddMonoid R]
    {β : Type*} [Fintype β] [Nonempty β] (f : α → R) (g : β → R) :
    finMin (fun p : α × β => f p.1 + g p.2) = finMin f + finMin g := by
  apply le_antisymm
  · rcases finMin_exists f with ⟨a, ha⟩
    rcases finMin_exists g with ⟨b, hb⟩
    rw [ha, hb]
    exact finMin_le (fun p : α × β => f p.1 + g p.2) (a, b)
  · exact le_finMin_iff.mpr fun p => add_le_add (finMin_le f p.1) (finMin_le g p.2)

/-- Key max-difference bound: `finMin (f - g) ≤ finMax f - finMax g ≤ finMax (f - g)`. -/
theorem finMax_sub_finMax_bounds [AddCommGroup R] [IsOrderedAddMonoid R] (f g : α → R) :
    finMin (fun a => f a - g a) ≤ finMax f - finMax g ∧
    finMax f - finMax g ≤ finMax (fun a => f a - g a) := by
  constructor
  · rcases finMax_exists g with ⟨a, ha⟩
    rw [ha]
    have h1 : f a - g a ≤ finMax f - g a := sub_le_sub_right (le_finMax f a) (g a)
    exact le_trans (finMin_le (fun x => f x - g x) a) h1
  · rcases finMax_exists f with ⟨a, ha⟩
    rw [ha]
    have h1 : f a - finMax g ≤ f a - g a := sub_le_sub_left (le_finMax g a) (f a)
    exact le_trans h1 (le_finMax (fun x => f x - g x) a)

/-- Lipschitz bound for `finMax`: `|finMax f - finMax g| ≤ ε` whenever `∀ a, |f a - g a| ≤ ε`. -/
theorem abs_finMax_sub_le [AddCommGroup R] [IsOrderedAddMonoid R]
    {f g : α → R} {ε : R} (h : ∀ a, |f a - g a| ≤ ε) :
    |finMax f - finMax g| ≤ ε := by
  rw [abs_le]
  have hb := finMax_sub_finMax_bounds f g
  constructor
  · have hmin : -ε ≤ finMin (fun a => f a - g a) :=
      le_finMin_iff.mpr fun a => (abs_le.mp (h a)).1
    exact le_trans hmin hb.1
  · have hmax : finMax (fun a => f a - g a) ≤ ε :=
      finMax_le_iff.mpr fun a => (abs_le.mp (h a)).2
    exact le_trans hb.2 hmax

/-! ### Small index types, products, and constant subtraction -/

/-- Over a subsingleton index type the maximum is the single value. -/
theorem finMax_of_subsingleton [Subsingleton α] (f : α → R) (a₀ : α) : finMax f = f a₀ := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun a => by rw [Subsingleton.elim a a₀]
  · exact le_finMax f a₀

/-- Over a subsingleton index type the minimum is the single value. -/
theorem finMin_of_subsingleton [Subsingleton α] (f : α → R) (a₀ : α) : finMin f = f a₀ := by
  apply le_antisymm
  · exact finMin_le f a₀
  · exact le_finMin_iff.mpr fun a => by rw [Subsingleton.elim a a₀]

theorem finMax_bool (f : Bool → R) : finMax f = max (f true) (f false) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun b => by cases b <;> simp
  · exact max_le (le_finMax f true) (le_finMax f false)

theorem finMin_bool (f : Bool → R) : finMin f = min (f true) (f false) := by
  apply le_antisymm
  · exact le_min (finMin_le f true) (finMin_le f false)
  · exact le_finMin_iff.mpr fun b => by cases b <;> simp

/-- A maximum over a product is an iterated maximum. -/
theorem finMax_curry {β : Type*} [Fintype β] [Nonempty β] (h : α → β → R) :
    finMax (fun x : α × β => h x.1 x.2) = finMax (fun a => finMax (fun b => h a b)) := by
  apply le_antisymm
  · exact finMax_le_iff.mpr fun x =>
      le_trans (le_finMax (fun b => h x.1 b) x.2)
        (le_finMax (fun a => finMax (fun b => h a b)) x.1)
  · exact finMax_le_iff.mpr fun a => finMax_le_iff.mpr fun b =>
      le_finMax (fun x : α × β => h x.1 x.2) (a, b)

theorem finMax_sub_const [AddCommGroup R] [IsOrderedAddMonoid R] (f : α → R) (c : R) :
    finMax (fun a => f a - c) = finMax f - c := by
  simpa [sub_eq_add_neg] using finMax_add_const f (-c)

end FinExtrema

end Rati.Math
