/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelClearing

/-!
# When are the extra checks redundant?

Either bounded payoffs or bounded permitted quotes, separately
for each coordinate, make the extra tests free. In particular,
the old and amplified criteria coincide on grids.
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
open Universal

variable {u : Ultrafilter (Φ → ℚ)} {F : Finset Φ}
  {H : (Φ → ℚ) → Portfolio Φ ℚ} {y z : (Φ → ℚ) → ℚ}

namespace Scaled


def LocallyBounded (s : Set World) (eval : World → Φ → ℚ) (A : Set (Φ → ℚ)) :=
  ∀ j, (∃ K, ∀ w ∈ s, |eval w j| ≤ K) ∨ (∃ K, ∀ p ∈ A, |p j| ≤ K)

theorem factors (box : ∀ j, LocalBound u (fun p => p j)) (l : List Φ) :
    LocalBound u (fun p => factor p l) := by
  induction l with
  | nil => exact .const 1
  | cons j l ih =>
    have entry : LocalBound u (fun p => max 1 |p j|) := by
      obtain ⟨K, pos, cap⟩ := box j
      refine ⟨max 1 K, lt_max_of_lt_left one_pos, cap.mono fun p hp => ?_⟩
      rw [abs_of_nonneg (zero_le_one.trans (le_max_left ..))]
      exact max_le_max le_rfl hp
    exact entry.mul ih

theorem exact_of_box (trials : Trials u s eval r a) (box : ∀ j, LocalBound u (fun p => p j)) :
    Exact u s eval r := by
  intro x
  by_cases flat : Spread s eval x.1 0
  case neg => exact Eventually.of_forall fun _ ok => (flat ok).elim
  obtain ⟨b, bp, cap⟩ := factors box x.2
  let d := 1 / (b * (|a| + 1))
  have pos : 0 < d := by unfold d; positivity
  have wide : Spread s eval x.1 d :=
    fun w hw v hv => (flat w hw v hv).trans pos.le
  refine (cap.and (trials.price pos wide)).mono fun p ok _ => ?_
  rw [abs_mul, edge, abs_sub_comm]
  refine (mul_le_mul ok.1 ok.2 (abs_nonneg _) bp.le).trans ?_
  rw [← mul_assoc]
  unfold d
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < b * (|a| + 1)), one_mul]
  exact mul_le_mul_of_nonneg_left ((le_abs_self a).trans (le_add_of_nonneg_right zero_le_one)) bp.le

theorem test_iff (box : LocallyBounded s eval A) :
    Test s eval r A a ↔ Panel.Test s eval r A a := by
  refine ⟨Test.plain, fun h E F => ?_⟩
  obtain ⟨u, fit, trials⟩ := h.filter
  have coord (j) : LocalBound u (fun p => p j) := by
    rcases box j with ⟨K, low⟩ | ⟨K, low⟩
    · exact trials.bounded_at ⟨K, low⟩
    exact ⟨|K|+1, by positivity, fit.mono fun p hp =>
      (low p hp).trans ((le_abs_self K).trans (le_add_of_nonneg_right zero_le_one))⟩
  have all : ∀ᶠ p in u, ∀ x ∈ E, Pass s eval r p x :=
    (eventually_all_finset E).mpr fun x _ => exact_of_box trials coord x
  have plain : ∀ᶠ p in u, ∀ q ∈ F, Spread s eval q 1 → value r q - value p q ≤ a := by
    refine (eventually_all_finset F).mpr fun q _ => ?_
    by_cases wide : Spread s eval q 1
    · exact (trials q wide).mono fun _ pass _ => pass
    exact Eventually.of_forall fun _ ok => (wide ok).elim
  obtain ⟨p, ⟨inside, precise⟩, accept⟩ := ((fit.and all).and plain).exists
  exact ⟨p, ⟨inside, precise⟩, accept⟩

theorem budget_iff (box : ∀ᶠ n in atTop, LocallyBounded (W.atDay n) eval (D n)) :
    Budget W eval Q D ↔ Panel.Budget W eval Q D := by
  refine ⟨Budget.plain, ?_⟩
  rintro ⟨filled, m, e, cost, pass⟩
  obtain ⟨k, per⟩ := eventually_atTop.1 box
  exact ⟨filled, max m k, e, cost, fun n hn =>
    (test_iff (per n ((le_max_right ..).trans hn))).mpr (pass n ((le_max_left ..).trans hn))⟩

end Scaled
end Panel

end Rati.LogicalInduction.Compact
