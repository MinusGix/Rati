/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelCriterion

/-!
# Finite menus and linked prices

When coordinate menus are finite and membership in a permitted row
is closed under finite agreement, one allowed quote vector can serve
all finite panels at once. The criterion then supplies a single market
safe against every schedule, independent of the family of policies.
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

structure Grid (A : Set (Φ → ℚ)) : Prop where
  prices : ∀ j, ((fun p : Φ → ℚ => p j) '' A).Finite
  closed : ∀ p, (∀ F : Finset Φ, ∃ z ∈ A, ∀ j ∈ F, z j = p j) → p ∈ A

theorem product_grid {M : ℕ → Φ → Set ℚ} (finite : ∀ j, (M n j).Finite) :
    Grid (product M n) where
  prices j := (finite j).subset (by
    rintro _ ⟨p, fit, rfl⟩
    exact fit j)
  closed p agree j := by
    obtain ⟨z, inside, eq⟩ := agree {j}
    rw [← eq j (mem_singleton_self _)]
    exact inside j

theorem Grid.finite (finite : A.Finite) : Grid A := by
  classical
  refine ⟨fun j => finite.image _, fun p agree => ?_⟩
  by_contra absent
  have diff (z) (hz : z ∈ A) : ∃ j, z j ≠ p j := by
    by_contra! same
    exact absent ((funext same : z = p) ▸ hz)
  by_cases empty : A = ∅
  · obtain ⟨z, hit, _⟩ := agree ∅
    exact (empty ▸ hit : z ∈ (∅ : Set (Φ → ℚ))).elim
  obtain ⟨z, hit⟩ := Set.nonempty_iff_ne_empty.mpr empty
  have : Nonempty Φ := (diff z hit).nonempty
  choose! j miss using diff
  obtain ⟨z, hit, ok⟩ := agree (finite.toFinset.image j)
  exact miss z hit (ok _ (mem_image_of_mem j (finite.mem_toFinset.mpr hit)))

theorem Grid.settle_row (grid : Grid A) {u : Ultrafilter (Φ → ℚ)} (fit : ∀ᶠ p in u, p ∈ A) :
    ∃ p ∈ A, ∀ F : Finset Φ, ∀ᶠ z : Φ → ℚ in u, ∀ j ∈ F, z j = p j := by
  have per (j : Φ) : ∃ x, ∀ᶠ z : Φ → ℚ in u, z j = x := by
    obtain ⟨x, _, fixed⟩ := settle (u := u) (f := fun z => z j)
      (s := (grid.prices j).toFinset) (fit.mono fun z hz =>
        (grid.prices j).mem_toFinset.mpr ⟨z, hz, rfl⟩)
    exact ⟨x, fixed⟩
  choose p same using per
  have localEq (F : Finset Φ) : ∀ᶠ z : Φ → ℚ in u, ∀ j ∈ F, z j = p j :=
    (eventually_all_finset F).mpr fun j _ => same j
  exact ⟨p, grid.closed p (fun F => (fit.and (localEq F)).exists), localEq⟩

theorem test_iff (grid : Grid A) (nn : 0 ≤ a) :
    Test s eval r A a ↔ ∃ p ∈ A, Within s eval r p a := by
  refine ⟨fun ok => ?_, fun ⟨p, fit, near⟩ => Test.of_within fit near⟩
  obtain ⟨u, fit, trials⟩ := ok.filter
  obtain ⟨p, inside, agree⟩ := grid.settle_row fit
  refine ⟨p, inside, Within.symm ?_⟩
  intro q d nonneg wide
  have pos (b) (bp : 0 < b) (le : d ≤ b) : |value p q - value r q| ≤ a * b := by
    have width : Spread s eval q b :=
      fun w hw v hv => (wide w hw v hv).trans le
    obtain ⟨z, same, pass⟩ := ((agree q.support).and (trials.price bp width)).exists
    rwa [value_congr same] at pass
  rcases nonneg.eq_or_lt with rfl | dp
  · rw [mul_zero]
    by_contra! big
    let x := |value p q - value r q|
    have delta : 0 < x / (a+1) := div_pos big (by positivity)
    have less := mul_lt_mul_of_pos_right (lt_add_one a) delta
    rw [mul_div_cancel₀ _ (by positivity : a + 1 ≠ 0)] at less
    exact less.not_ge (pos _ delta delta.le)
  exact pos d dp le_rfl

theorem budget_iff_close (grid : ∀ᶠ n in atTop, Grid (D n)) :
    Budget W eval Q D ↔ ∃ P, Fits D P ∧ Close W eval Q P := by
  refine ⟨?_, fun ⟨_, fit, near⟩ => Budget.of_close fit near⟩
  rintro ⟨filled, b, e, cost, pass⟩
  obtain ⟨t, after⟩ := eventually_atTop.1 grid
  let m := max t b
  have per (n) : ∃ p ∈ D n, m ≤ n → Within (W.atDay n) eval (Q n) p (e n) := by
    by_cases late : m ≤ n
    · obtain ⟨p, inside, near⟩ := (test_iff (after n ((le_max_left ..).trans late))
        (cost.1 n)).mp (pass n ((le_max_right ..).trans late))
      exact ⟨p, inside, fun _ => near⟩
    obtain ⟨p, fit⟩ := filled n
    exact ⟨p, fit, fun le => (late le).elim⟩
  choose P fit near using per
  exact ⟨P, fit, m, e, cost, near⟩

theorem Budget.safe_market (grid : ∀ᶠ n in atTop, Grid (D n))
    (safe : IsLogicalInductorStream W eval Set.univ Q)
    (ok : Budget W eval Q D) :
    ∃ P, Fits D P ∧ IsLogicalInductorStream W eval Set.univ P := by
  obtain ⟨P, fit, near⟩ := (budget_iff_close grid).mp ok
  exact ⟨P, fit, near.safe_iff.mp safe⟩

end Panel

end Rati.LogicalInduction.Compact
