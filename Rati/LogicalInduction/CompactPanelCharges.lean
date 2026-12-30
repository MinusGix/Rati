/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanel
import Rati.LogicalInduction.UniversalWeights

/-!
# A dual description of a summable budget

On each date one may select a failed tolerance up to one, or take
zero. Every such choice has bounded partial sums precisely when a
single budget passes all sufficiently late tests. No supremum in
the rationals has to exist.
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

def Charge (W : WorldStream World) (eval : World → Φ → ℚ)
    (Q : Market Φ ℚ) (D : ℕ → Set (Φ → ℚ)) (e : ℕ → ℚ) :=
  ∀ n, e n = 0 ∨ 0 < e n ∧ e n ≤ 1 ∧ ¬ Test (W.atDay n) eval (Q n) (D n) (e n)

theorem Charge.nonneg (h : Charge W eval Q D e) (n) : 0 ≤ e n :=
  (h n).elim (fun eq => eq.ge) (fun ok => ok.1.le)

theorem Budget.pays (ok : Budget W eval Q D) (charge : Charge W eval Q D e) :
    FiniteCost e := by
  obtain ⟨_, m, g, cost, pass⟩ := ok
  refine cost.of_eventually_le charge.nonneg ⟨m, fun n hn => ?_⟩
  rcases charge n with zero | ⟨_, _, fail⟩
  · exact zero.trans_le (cost.1 n)
  exact le_of_not_ge fun le => fail ((pass n hn).mono le)

private theorem rate (checks : ℚ → Prop) (pos : 0 < ε) :
    ∃ b : ℚ, (b = 0 ∨ 0 < b ∧ b ≤ 1 ∧ ¬ checks b) ∧
      (b + ε ≤ 1 → checks (b + ε)) := by
  let F := {x : ℚ | x = 0 ∨ 0 < x ∧ x ≤ 1 ∧ ¬ checks x}
  have cap : BddAbove F := by
    refine ⟨1, ?_⟩
    rintro x (rfl | hx)
    · exact zero_le_one
    exact hx.2.1
  obtain ⟨b, hb, best⟩ := near_max (S := F) ⟨0, .inl rfl⟩ cap (half_pos pos)
  have nn : 0 ≤ b := hb.elim (fun eq => eq.ge) (fun ok => ok.1.le)
  refine ⟨b, hb, fun le => ?_⟩
  by_contra miss
  have wrong := best (b + ε) (.inr ⟨add_pos_of_nonneg_of_pos nn pos, le, miss⟩)
  linarith

/-- Monotonicity is unnecessary for producing a single budget
from bounds on every sequence of failed tests. -/
theorem afford {checks : ℕ → ℚ → Prop}
    (pay : ∀ e : ℕ → ℚ, (∀ n, e n = 0 ∨ 0 < e n ∧ e n ≤ 1 ∧ ¬ checks n (e n)) →
      FiniteCost e) :
    ∃ m e, FiniteCost e ∧ ∀ n ≥ m, checks n (e n) := by
  choose e charge pass using fun n => rate (checks n)
    (show 0 < (1 / 2 : ℚ)^n by positivity)
  have cost := (pay _ charge).add Effective.Moving.mesh_cost
  obtain ⟨m, _, small⟩ := cost.small 0 one_pos
  exact ⟨m, _, cost, fun n le => pass n (small n le)⟩

theorem budget_iff :
    Budget W eval Q D ↔ (∀ n, (D n).Nonempty) ∧
      ∀ e, Charge W eval Q D e → FiniteCost e := by
  refine ⟨fun ok => ⟨ok.1, fun _ => ok.pays⟩, ?_⟩
  rintro ⟨filled, pay⟩
  exact ⟨filled, afford (checks := fun n => Test (W.atDay n) eval (Q n) (D n)) pay⟩

theorem divergent (filled : ∀ n, (D n).Nonempty) (bad : ¬ Budget W eval Q D) (m : ℕ) :
    ∃ e, Charge W eval Q D e ∧ (∀ i < m, e i = 0) ∧ ¬ FiniteCost e := by
  rw [budget_iff, and_iff_right filled] at bad
  push Not at bad
  obtain ⟨g, charge, large⟩ := bad
  let e (n : ℕ) := if m ≤ n then g n else 0
  have selected : Charge W eval Q D e := by
    intro n
    by_cases le : m ≤ n
    · simpa only [e, ite_eq_left le] using charge n
    exact .inl (ite_eq_right le)
  exact ⟨e, selected, fun i hi => ite_eq_right hi.not_ge, fun cost =>
    large (cost.of_eventually_le charge.nonneg ⟨m, fun i hi => (ite_eq_left hi).ge⟩)⟩

end Panel

end Rati.LogicalInduction.Compact
