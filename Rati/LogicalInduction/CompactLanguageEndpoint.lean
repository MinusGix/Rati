/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactLanguagePolicy
import Rati.LogicalInduction.CompactRiskComplete

/-!
# Different settlement values, directions and units

The sign of the multiplier specifies which side of the settlement
value is relevant. Its magnitude specifies units. No common choice
of direction, scale or deadline is required. The two languages
need not be inverses for the general transport theorem.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Language

open Universal Adaptive

variable {Φ Ψ World C V : Type*}
  {W : WorldStream World} {eval : World → Φ → ℚ} {v : World → Ψ → ℚ}
  {D : ℕ → Φ → Set ℚ} {E : ℕ → Ψ → Set ℚ}
  {n : ℕ} {w : World} {P : Market Φ ℚ}
  {k : ℚ}

theorem reinterpret [Nonempty (C → V)] {test : Prop} {r : Recipe Φ Ψ} {s : Recipe Ψ Φ}
    (forward : r.Realizes W eval v) (admit : r.Permits D E)
    (backward : s.Realizes W v eval) (read : s.Permits E D)
    (result : Risk.Classifies C V W v E test) : Risk.Classifies C V W eval D test := by
  apply Risk.classify (fun ok => Recipe.select backward read (result.2.2.1.mpr ok))
  intro bad
  obtain ⟨q, fund, win⟩ := result.2.2.2.mpr bad
  exact ⟨r.strategy q, Recipe.backed forward fund, Recipe.forces forward admit win⟩

open Risk (Classifies Priceable)

namespace Endpoint

variable {a t : Φ → ℚ} {j : Φ}

def adjust (t a : Φ → ℚ) (j : Φ) (p : ℚ) := 1 - a j * (t j - p)

def convert (t a : Φ → ℚ) : Recipe Φ Φ where
  cash _ j := 1 - a j * t j
  legs _ j := [(j, a j)]

def undo (t a : Φ → ℚ) : Recipe Φ Φ where
  cash _ j := t j - 1 / a j
  legs _ j := [(j, 1 / a j)]

def score (eval : World → Φ → ℚ) (t a : Φ → ℚ) (w : World) (j : Φ) := adjust t a j (eval w j)

def menu (D : ℕ → Φ → Set ℚ) (t a : Φ → ℚ) (n : ℕ) (j : Φ) := adjust t a j '' D n j

theorem convert_row (n : ℕ) (p t a : Φ → ℚ) (j : Φ) :
    (convert t a).row n p j = adjust t a j (p j) := by
  simp [Recipe.row, amount, adjust, convert]
  ring

theorem undo_row (n : ℕ) (p : Φ → ℚ) (ne : a j ≠ 0) {z : ℚ}
    (eq : adjust t a j z = p j) : (undo t a).row n p j = z := by
  simp only [Recipe.row, undo, amount, ← eq, adjust]
  field_simp
  ring

/-- Price selection and funded attacks both transfer. All day-zero
positions are allowed to be unbounded in one direction. The priceability
test itself detects when that prevents a market. -/
theorem transport [Nonempty (C → V)] {test : Prop} (ne : ∀ j, a j ≠ 0)
    (result : Classifies C V W (score eval t a) (menu D t a) test) :
    Classifies C V W eval D test := by
  apply reinterpret (r := convert t a) (s := undo t a) _ _ _ _ result
  · exact fun n w _ j => (convert_row n (eval w) t a j).symm
  · exact fun P fit n j => ⟨P n j, fit n j, (convert_row n (P n) t a j).symm⟩
  · exact fun n w _ j => (undo_row n _ (ne j) (by rfl)).symm
  intro P fit n j
  obtain ⟨p, inside, eq⟩ := fit n j
  change (undo t a).row n (P n) j ∈ D n j
  rwa [undo_row n _ (ne j) eq]

/-- The unit change needs only convergence in the direction of
the chosen endpoint, with no speed requirement across claims. -/
theorem criterion_of_fades [Nonempty (C → V)] (ne : ∀ j, a j ≠ 0)
    (side : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ a j * (t j - eval w j))
    (fade : ∀ j, ∀ ε : ℚ, 0 < ε → ∃ n, ∀ w ∈ W.atDay n, |t j - eval w j| ≤ ε) :
    Classifies C V W eval D (Priceable W (score eval t a) (menu D t a)) := by
  apply transport ne
  apply Risk.complete_of_fades (fun w hw j => sub_le_self _ (side w hw j))
  intro j ε pos
  have ap := abs_pos.mpr (ne j)
  obtain ⟨n, small⟩ := fade j (ε / |a j|) (div_pos pos ap)
  refine ⟨n, fun w hw => ?_⟩
  change 1 - (1 - a j * (t j - eval w j)) ≤ ε
  rw [sub_sub_cancel]
  exact (le_abs_self _).trans (by
    rw [abs_mul]
    exact (le_div_iff₀' ap).mp (small w hw))

theorem criterion [Nonempty (C → V)] (ne : ∀ j, a j ≠ 0)
    (side : ∀ w ∈ W.atDay 0, ∀ j, 0 ≤ a j * (t j - eval w j))
    (done : ∀ j, ∃ n, ∀ w ∈ W.atDay n, eval w j = t j) :
    Classifies C V W eval D (Priceable W (score eval t a) (menu D t a)) := by
  apply transport ne
  apply Risk.complete (fun w hw j => sub_le_self _ (side w hw j))
  intro j
  obtain ⟨n, known⟩ := done j
  exact ⟨n, fun w hw => by simp [known w hw]⟩

end Endpoint

end Language

end Rati.LogicalInduction.Compact
