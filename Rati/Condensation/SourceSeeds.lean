/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteInterpolation
import Rati.Condensation.SourceUniform
import Rati.Condensation.SourceGroups
import Rati.Condensation.TableSeeds

/-!
# Short seeds from the arithmetic conditions

The common divisor for the grid is independent of the inspection
order. The mixed ideal pays for either a fixed uniform radix or the
selector between two coprime radices.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E D : Type} [Fintype E] [Fintype D] {κ : Law D} {σ : Law E}

theorem Mixed.short (h : Mixed σ) (a : Draws σ κ) (c : Compares σ κ.p.prob) :
    ShortSeeds σ κ := by
  obtain ⟨K,_,⟨P⟩⟩ := c.spectrum (κ := κ)
  obtain ⟨g,l,e,t⟩ := a.product_grid c P
  have w (N : ℕ) (n : 1 < N) (d : g ∣ N) := Table.short n (t N n d)
  rcases (show g = 1 ∨ 1 < g by omega) with rfl|k
  · obtain ⟨_,x,_,_,u⟩ := h.groups
    exact Table.ShortTables.mixed x u (w 2 (by decide) (one_dvd _)) (w 3 (by decide) (one_dvd _))
  let : NeZero g := ⟨l.ne'⟩
  exact (w g k dvd_rfl).direct (Table.hidden_draw (h.uniform l e))

theorem letter_lt_one [Nontrivial D] (κ : Law D) (d : D) : κ.p d < 1 := by
  classical
  obtain ⟨i,w⟩ := exists_ne d
  have a : κ.p i + κ.p d ≤ 1 := by
    have b := sum_le_sum_of_subset_of_nonneg (subset_univ ({i,d} : Finset D))
      (fun j _ _ => (κ.pos j).le)
    simpa [w,κ.p.sum_eq_one] using b
  exact lt_of_lt_of_le (lt_add_of_pos_left _ (κ.pos i)) a

/-- A test using a single ordinary draw and one integral comparison,
with no quantification over inspection orders. -/
def Admits (σ : Law E) (κ : Law D) :=
  Subsingleton D ∨ (Mixed σ ∧ Draws σ κ ∧ Compares σ κ.p.prob)

theorem Admits.of_isolated (a : ∀ r, ∃ (n : ℕ) (f : (Fin n → E) → D),
    IsolatedDraw σ κ r f) : Admits σ κ := by
  rcases subsingleton_or_nontrivial D with u|u
  · exact Or.inl u
  obtain ⟨d⟩ := κ.nonempty
  obtain ⟨n,f,w⟩ := a 0
  have t := recurring_of_draws a
  exact Or.inr ⟨(t d).mixed (κ.pos d).ne' (letter_lt_one κ d).ne,
    ⟨_,_,w.push⟩,Compares.of_recurring t⟩

end Rati.Condensation.Law.Marginal.Arithmetic
