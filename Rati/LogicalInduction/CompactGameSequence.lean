/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameEndpoints

/-!
# A menu with one missing limit

If a sequence of quotes converges numerically, completing any
tail can add at most its limit. There is just one further test.
Every finite set of reports must give the answers at that limit
for arbitrarily late terms.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

theorem Viable.enlarge {U : ℕ → Set (Φ → ℚ)} (ok : Viable W eval D)
    (wider : ∀ i, D i ⊆ U i) : Viable W eval U := by
  apply causal_exact.mp
  intro f act
  obtain ⟨P, fit, safe⟩ := ok.causal f act
  exact ⟨P, fun i => wider i (fit i), safe⟩

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

variable {s : ℕ → Φ → ℚ} {z : Φ → ℚ}

def tails (s : ℕ → Φ → ℚ) (n : ℕ) := {p | ∃ j ≥ n, p = s j}

def Approximates (s : ℕ → Φ → ℚ) (z : Φ → ℚ) :=
  ∀ i, ∀ ε : ℚ, 0 < ε → ∀ᶠ j in atTop, |z i - s j i| ≤ ε

def Repeats (R : Reports Φ I X) (s : ℕ → Φ → ℚ) (z : Φ → ℚ) :=
  ∀ J : Finset I, ∀ n, ∃ j ≥ n, s j ∈ R.agree z J

theorem Repeats.mem (again : R.Repeats s z) (lim : Approximates s z) (n : ℕ) :
    z ∈ R.rows (tails s) n := by
  apply neighborhood.mpr
  intro J F ε pos
  have near : ∀ᶠ j in atTop, ∀ i ∈ F, |z i - s j i| ≤ ε :=
    (eventually_all_finset F).mpr fun i _ => lim i ε pos
  obtain ⟨m, ok⟩ := eventually_atTop.mp near
  obtain ⟨j, late, same⟩ := again J (max m n)
  exact ⟨s j, ⟨⟨j, le_of_max_le_right late, rfl⟩, same⟩, ok j (le_of_max_le_left late)⟩

theorem avoid_row (lim : Approaches u p) {q : Φ → ℚ} (ne : p ≠ q) :
    ∀ᶠ r in u, r ≠ q := by
  obtain ⟨i, different⟩ := Function.ne_iff.mp ne
  have pos := half_pos (abs_pos.mpr (sub_ne_zero.mpr different))
  have small : ∀ᶠ (r : Φ → ℚ) in u, |p i - r i| ≤ |p i - q i| / 2 := by
    simpa only [Universal.value_single, one_mul] using lim.affine (Finsupp.single i 1) pos
  exact small.mono fun r near eq => by rw [eq] at near; linarith only [pos, near]

theorem on_tail (lim : Approaches u p) (fit : ∀ᶠ r in u, r ∈ tails s n)
    (miss : p ∉ tails s n) (m : ℕ) : ∀ᶠ r in u, r ∈ tails s m := by
  have avoid : ∀ᶠ r in u, ∀ j ∈ range m, n ≤ j → r ≠ s j := by
    apply (eventually_all_finset _).mpr
    intro j _
    by_cases le : n ≤ j
    · exact (avoid_row lim (q := s j) (fun eq => miss ⟨j, le, eq⟩)).mono fun _ h _ => h
    exact Eventually.of_forall fun _ h => (le h).elim
  refine (fit.and avoid).mono ?_
  rintro _ ⟨⟨j, le, rfl⟩, skip⟩
  exact ⟨j, le_of_not_gt fun early => skip j (mem_range.mpr early) le rfl, rfl⟩

theorem tail_iff (lim : Approximates s z) :
    p ∈ R.rows (tails s) n ↔ p ∈ tails s n ∨ p = z ∧ R.Repeats s z := by
  refine ⟨fun inside => ?_, ?_⟩
  · by_cases fit : p ∈ tails s n
    · exact .inl fit
    obtain ⟨v, close, seen⟩ := closure_iff.mp inside
    have late := on_tail close.2 seen fit
    have eq : p = z := by
      funext i
      by_contra bad
      have small : 0 < |p i - z i| / 3 := by
        exact div_pos (abs_pos.mpr (sub_ne_zero.mpr bad)) (by norm_num)
      have first : ∀ᶠ (r : Φ → ℚ) in v, |p i - r i| ≤ |p i - z i| / 3 := by
        simpa only [Universal.value_single, one_mul] using
          close.2.affine (Finsupp.single i 1) small
      obtain ⟨m, last⟩ := eventually_atTop.mp (lim i _ small)
      obtain ⟨_, ⟨j, le, rfl⟩, hit⟩ := ((late m).and first).exists
      linarith only [hit, small, last j le, abs_sub_le (p i) (s j i) (z i),
        abs_sub_comm (s j i) (z i)]
    subst p
    refine .inr ⟨rfl, fun J m => ?_⟩
    have report : ∀ᶠ r in v, r ∈ R.agree z J :=
      (eventually_all_finset J).mpr fun i _ => close.1 i
    obtain ⟨_, ⟨j, le, rfl⟩, hit⟩ := ((late m).and report).exists
    exact ⟨j, le, hit⟩
  rintro (fit | ⟨rfl, again⟩)
  · exact R.include_rows fit
  exact again.mem lim n

theorem unchanged (lim : Approximates s z) (once : ¬ R.Repeats s z) :
    R.rows (tails s) = tails s := by
  funext n
  ext p
  simp [tail_iff lim, once]

theorem extended (lim : Approximates s z) (again : R.Repeats s z) :
    R.rows (tails s) = fun i => insert z (tails s i) := by
  funext n
  ext p
  simp [tail_iff lim, again, or_comm]

theorem sequence_test [Countable Φ] (lim : Approximates s z) :
    R.Joint W eval (tails s) ↔ Viable W eval (tails s) ∨
      R.Repeats s z ∧ Viable W eval (fun i => insert z (tails s i)) := by
  rw [joint_iff]
  by_cases again : R.Repeats s z
  · rw [extended lim again]
    refine ⟨fun h => .inr ⟨again, h⟩, ?_⟩
    exact fun h => h.elim (fun ok => ok.enlarge (fun _ => Set.subset_insert ..)) And.right
  simp [unchanged lim again, again]

theorem sequence_iff [Countable Φ] (lim : Approximates s z)
    (bad : ¬ Viable W eval (tails s))
    (safe : IsLogicalInductorStream W eval Set.univ (fun _ => z)) :
    R.Joint W eval (tails s) ↔ R.Repeats s z := by
  rw [sequence_test lim, or_iff_right bad]
  refine and_iff_left ?_
  apply causal_exact.mp
  intro f _
  exact ⟨fun _ => z, fun _ => Set.mem_insert _ _,
    protects_iff.mpr fun _ => safe _ trivial⟩

end Reports

end Game

end Rati.LogicalInduction.Compact
