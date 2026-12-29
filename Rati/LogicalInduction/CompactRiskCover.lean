/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskCoverFinite

/-!
# A common daily payment schedule for all finite samples

Each change of interval starts a fresh mixture. Its total weight
is fixed in advance and decreases geometrically. The dated worlds
in the mixture may depend on all the requested cells, while the
fees are exactly the same for every finite sample.
-/

namespace Rati.LogicalInduction.Compact.Risk

open Finset Universal Universal.Effective
open Load (Schedule)
open Moving.Gate (mesh mesh_pos)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {c : ℚ}

namespace Covering

/-- Use interval zero even before its guaranteed start. The first
window obligations only apply from `start 0` onward. -/
private theorem blocking (start : ℕ → ℕ) :
    ∃ index : ℕ → ℕ, Monotone index ∧ ∀ n ≥ start 0, start (index n) ≤ n := by
  let cut : ℕ → ℕ := Nat.rec (start 0) fun k prev => max (start (k + 1)) (prev + 1)
  have le (k) : start k ≤ cut k := by
    cases k with
    | zero => exact le_rfl
    | succ k => exact le_max_left _ _
  have inc : StrictMono cut := strictMono_nat_of_lt_succ fun k =>
    Nat.lt_of_succ_le (le_max_right _ _)
  obtain ⟨block, spec⟩ := Groups.intervals inc
  have mono : Monotone block := fun i j hij => (spec i _).mpr (hij.trans_lt
    ((spec j _).mp le_rfl))
  refine ⟨fun n => block n - 1, fun _ _ hij => Nat.sub_le_sub_right (mono hij) 1,
    fun n late => (le _).trans ?_⟩
  have pos : 0 < block n := lt_of_not_ge fun early => late.not_gt ((spec n 0).mp early)
  exact le_of_not_gt fun early => (Nat.sub_lt pos zero_lt_one).not_ge ((spec n _).mpr early)

/-- At a given width, the tail bounds alone supply the common budget.
There is no countability assumption on claims or worlds. -/
theorem of_tails (h : Cube W eval) (pos : 0 < c)
    (cheap : ∀ ε : ℚ, 0 < ε → ∃ m, Cap W eval D c m ε) :
    ∃ m a, FiniteCost a ∧ Covered W eval D c m a := by
  have positive (k) : 0 < c / 16 * mesh k := mul_pos (by positivity) (mesh_pos k)
  choose start cap using fun k => cheap _ (positive k)
  have slack (k) : 4 * (c / 16 * mesh k) < c / 2 * mesh k := by
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (by linarith) (mesh_pos k)
  choose b total fit using fun (S : Finset (ℕ × Φ)) k =>
    Cap.cover h (cap k) (positive k).le (slack k) S
  have paid (S) : FiniteCost (fun k => (b S k).total) := by
    simp_rw [total]
    exact Moving.mesh_cost.scale (half_pos pos).le
  obtain ⟨index, mono, after⟩ := blocking start
  let z (S) := Schedule.byInterval (b S) index mono (paid S)
  refine ⟨start 0, (z ∅).fee, (z ∅).budget, fun S => ⟨z S, ?_, ?_, ?_⟩⟩
  · rintro (_ | n) <;> simp [z, Schedule.byInterval, Schedule.charge, total]
  · intro n
    apply ((b S (index n)).mass_le n).trans
    rw [total]
    exact mul_le_of_le_one_right (half_pos pos).le (pow_le_one₀ (by norm_num) (by norm_num))
  intro i hi late active
  exact fit S (index i.1) i hi (after i.1 late) active

end Covering

theorem Cheap.covered (h : Cube W eval) (cheap : Cheap W eval D) :
    ∃ c, 0 < c ∧ c ≤ 1 ∧ ∃ m a, FiniteCost a ∧ Covered W eval D c m a := by
  obtain ⟨c, pos, le, tails⟩ := cheap
  exact ⟨c, pos, le, Covering.of_tails h pos tails⟩

end Rati.LogicalInduction.Compact.Risk
