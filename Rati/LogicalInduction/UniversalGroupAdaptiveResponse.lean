/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupAdaptiveWorlds

/-!
# Preserving one scalar answer when a coordinate is retired

If the final order has weights `x` and `z` with `|x| ≤ |z|`, retire
the first coordinate. Replace its partner's forecast `d` by
`d * (1 + x/z)`. The order still costs `d * (x + z)` and the new
forecast has magnitude at most `2d` for positive `d`. When both weights
vanish the scalar answer is already zero.
-/

namespace Rati.LogicalInduction.Universal.Groups.Program.Diagonal

open Nat.Partrec (Code)
open Encodable (encode)
open Finset

variable {a i s : ℕ}

def pair (a j : ℕ) : ℚ := if j / 2 = a then 1 else 0

theorem baseline_eq (a : ℕ) : baseline a = (job a).2.2 • pair a := by
  funext j
  simp only [baseline, Pi.smul_apply, smul_eq_mul, pair]
  split <;> simp

def survivor (a s : ℕ) := if retire a s = left a then right a else left a

theorem sides (a s : ℕ) :
    (retire a s = left a ∧ survivor a s = right a) ∨
      (retire a s = right a ∧ survivor a s = left a) := by
  have diff : right a ≠ left a := Nat.succ_ne_self _
  unfold survivor retire
  split <;> simp [diff]

theorem retired (hit : Fires a s) (w) (hw : w ∈ worlds.atDay (day a s)) :
    w (retire a s) = 0 := by
  have row : retire a s / 2 = a := by
    rcases sides a s with h | h <;> rw [h.1] <;> first | unfold left; omega | unfold right; omega
  obtain ⟨_, F, ⟨_, possible⟩, off⟩ := hw
  exact off _ fun hj => possible _ hj s (by unfold Excludes; rw [row]; exact ⟨hit, le_rfl, rfl⟩)

private theorem live_single (i k : ℕ) {x : ℚ} (bound : |x| ≤ 1)
    (possible : ∀ u, ¬ Excludes i k u) : Pi.single k x ∈ worlds.atDay i := by
  refine ⟨fun j => ?_, {k}, ⟨by simp, fun j h => (mem_singleton.mp h).symm ▸ possible⟩,
    fun j hj => Pi.single_eq_of_ne (mt mem_singleton.mpr hj) _⟩
  by_cases eq : j = k
  · simpa [eq] using bound
  simp [Pi.single_eq_of_ne eq]

/-- The two-coordinate quote uses the difference of two singleton
worlds. No world ever needs to support both coordinates together. -/
theorem near_pair (a i : ℕ) (early : ∀ s, Fires a s → i < day a s)
    {d : ℚ} (pos : 0 ≤ d) : Within (worlds.atDay i) eval 0 (d • pair a) d := by
  have openAt (j : ℕ) (row : j / 2 = a) (s) : ¬ Excludes i j s := by
    unfold Excludes
    rw [row]
    exact fun h => (early s h.1).not_ge h.2.1
  have l := live_single i (left a) (x := 1) (by norm_num) (openAt _ (by unfold left; omega))
  have r := live_single i (right a) (x := -1) (by norm_num) (openAt _ (by unfold right; omega))
  have eq : pair a = Pi.single (left a) 1 - Pi.single (right a) (-1) := by
    funext j
    have diff : left a ≠ right a := Nat.ne_of_lt (Nat.lt_succ_self _)
    by_cases hl : j = left a
    · subst j
      simp [pair, show left a / 2 = a by unfold left; omega, diff]
    by_cases hr : j = right a
    · subst j
      simp [pair, show right a / 2 = a by unfold right; omega, diff.symm]
    have out : j / 2 ≠ a := by unfold left right at *; omega
    simp [pair, out, hl, hr]
  rw [eq]
  simpa only [eval, id_eq, zero_add] using within_shift (eval := eval) (p := 0) l r pos

theorem survivor_live (hit : Fires a s) {x : ℚ} (bound : |x| ≤ 1) :
    Pi.single (survivor a s) x ∈ worlds.atDay (day a s) := by
  have row : survivor a s / 2 = a := by
    rcases sides a s with h | h <;> rw [h.2] <;> first | unfold left; omega | unfold right; omega
  have distinct : retire a s ≠ survivor a s := by
    rcases sides a s with h | h <;> rw [h.1, h.2] <;> unfold left right <;> omega
  apply live_single _ _ bound
  intro u gone
  unfold Excludes at gone
  rw [row] at gone
  have eq := gone.2.2
  rw [← hit.unique gone.1] at eq
  exact distinct eq

private theorem compare_squares (q : ℕ → ℚ) (a : ℕ) :
    let j := if q (left a) ^ 2 ≤ q (right a) ^ 2 then left a else right a
    |q j| ≤ |q (if j = left a then right a else left a)| := by
  have diff : right a ≠ left a := Nat.succ_ne_self _
  dsimp only
  split
  · next h => simpa using sq_le_sq.mp h
  · next h => simpa [diff] using sq_le_sq.mp (lt_of_not_ge h).le

private theorem smaller (a s : ℕ) :
    |shares (order s) (retire a s)| ≤ |shares (order s) (survivor a s)| := by
  unfold survivor retire
  simp only [coefficient_eq, ← pow_two]
  exact compare_squares _ _

/-- The replacement vector has one possible coordinate. Its magnitudes
are normalized so the vector itself belongs to the signed unit box. -/
noncomputable def response (a s : ℕ) : ℕ → ℚ :=
  let q := shares (order s)
  Pi.single (survivor a s) ((1 + q (retire a s) / q (survivor a s)) / 2)

theorem response_live (hit : Fires a s) : response a s ∈ worlds.atDay (day a s) := by
  let q := shares (order s)
  have bounded : |q (retire a s) / q (survivor a s)| ≤ 1 := by
    by_cases eq : q (survivor a s) = 0
    · simp [eq]
    rw [abs_div, div_le_one (abs_pos.mpr eq)]
    exact smaller a s
  apply survivor_live hit
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℚ) < 2), div_le_one (by norm_num)]
  exact (abs_add_le ..).trans (by rw [abs_one]; linarith only [bounded])

noncomputable def adjusted (a s : ℕ) : ℕ → ℚ := (2 * (job a).2.2) • response a s

private theorem split_baseline (a s : ℕ) :
    baseline a = Pi.single (retire a s) (job a).2.2 + Pi.single (survivor a s) (job a).2.2 := by
  have split : baseline a = Pi.single (left a) (job a).2.2 + Pi.single (right a) (job a).2.2 := by
    funext j
    have diff : left a ≠ right a := Nat.ne_of_lt (Nat.lt_succ_self _)
    by_cases l : j = left a
    · subst j
      simp [baseline_left, Pi.single_eq_of_ne diff]
    by_cases r : j = right a
    · subst j
      simp [baseline_right, Pi.single_eq_of_ne diff.symm]
    have out : j / 2 ≠ a := by unfold left right at *; omega
    simp [baseline, out, Pi.single_eq_of_ne l, Pi.single_eq_of_ne r]
  rcases sides a s with h | h <;> rw [h.1, h.2, split]
  exact add_comm ..

theorem same_answer (a s : ℕ) :
    value (adjusted a s) (shares (order s)) = value (baseline a) (shares (order s)) := by
  rw [adjusted, value_smul_left, response, split_baseline a s, value_add_left]
  simp only [value_single_left]
  by_cases eq : shares (order s) (survivor a s) = 0
  · have gone := smaller a s
    rw [eq, abs_zero, abs_nonpos_iff] at gone
    simp [eq, gone]
  field_simp
  ring

end Rati.LogicalInduction.Universal.Groups.Program.Diagonal
