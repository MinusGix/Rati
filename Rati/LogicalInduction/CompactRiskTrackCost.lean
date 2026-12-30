/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRiskTrack

/-!
# The single-observation cost as a special case

A price menu gives a signal with a common answer for allowed
quotes and a separate answer for every other quote. The exact
window condition for this signal is the bound on the value of
all feasible finite positions in the designated cells.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Risk

open Universal Universal.Effective
open Adaptive (Policy)

variable {Φ World : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Φ → Set ℚ} {S : Finset (ℕ × Φ)} {x d : ℕ × Φ → ℚ}
  {m n : ℕ} {c B : ℚ} {A : Set ℚ}

namespace Track

variable {q : ℕ → Φ} {M : ℕ → Set ℚ} {a y : ℕ → ℚ} {T : Finset ℕ}
  {i : ℕ × Φ}

theorem affordable (h : Ceiling W eval) (days : Load.OpenDays W (pay eval q))
    (win : Load.Windows W (pay eval q) (Band.test M)) :
    Affordable W eval (menus q M) := by
  obtain ⟨c, pos, le, a, ⟨nn, B, bound⟩, room⟩ := win
  refine ⟨c, pos, le, 0, B, fun S x d good => ?_⟩
  have line (i) (hi : i ∈ S) : cell q i.1 = i := by
    obtain ⟨_, _, hole⟩ := (good.2 i hi).2
    exact on_track hole
  have price (i) (hi : i ∈ S) : d i ≤ a i.1 := by
    obtain ⟨w, hw, r, _, lt, small, miss⟩ := (good.2 i hi).2
    have eq : q i.1 = i.2 := congrArg Prod.snd (line i hi)
    have low := (days.unit _ w hw).1
    unfold pay at low
    rw [eq] at low
    have hi' : r < c :=
      small.trans_le (mul_le_of_le_one_right pos.le (sub_le_self _ low))
    by_contra! cheap
    obtain ⟨p, fit, left, right⟩ := Band.dense_iff.mp (room i.1) _ _ cheap lt hi'
    exact right.not_ge (miss p (fun _ => fit) left)
  apply le_trans (sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (price i hi) (good.1.1 i hi))
  rw [read_sum q a S x line]
  exact bound _ (extend h good.1 q) _

private theorem approx (A : Set ℚ) (c : ℚ) :
    ∃ d : ℚ, 0 ≤ d ∧ (0 < d → Hole A c d) ∧ Band.Window A (2 * d) c := by
  have pick : ∃ d, 0 ≤ d ∧ (0 < d → Hole A c d) ∧ ∀ l, Hole A c l → l ≤ 2 * d := by
    by_cases hit : ∃ d, Hole A c d
    · obtain ⟨d, good, best⟩ := Covering.representative hit
      exact ⟨d, good.choose_spec.1.le, fun _ => good, best⟩
    exact ⟨0, le_rfl, fun pos => (lt_irrefl _ pos).elim,
      fun l hole => (hit ⟨l, hole⟩).elim⟩
  obtain ⟨d, nn, gap, best⟩ := pick
  refine ⟨d, nn, gap, fun l r above lt below => ?_⟩
  by_contra miss
  exact above.not_ge (best l ⟨r, by linarith, lt, below,
    fun p fit low => le_of_not_gt fun high => miss ⟨p, fit, low, high⟩⟩)

theorem windows (days : Load.OpenDays W (pay eval q))
    (ok : Affordable W eval (menus q M)) :
    Load.Windows W (pay eval q) (Band.test M) := by
  classical
  obtain ⟨c, pos, le, m, B, cap⟩ := ok
  choose a nn gap room using fun n => approx (M n) c
  let z (i : ℕ) := if m ≤ i then a i else 0
  have cost : Load.Cost W (pay eval q) z := by
    refine ⟨fun i => ?_, B, fun y fit n => ?_⟩
    · unfold z
      split
      · exact nn i
      exact le_rfl
    let T := (range n).filter fun i => m ≤ i ∧ 0 < a i
    have feasible := project days fit T
    have good : RelativePosition W eval (menus q M) c m (T.image (cell q))
        (fun i => y i.1) (fun i => a i.1) := by
      refine ⟨feasible, fun i hi => ?_⟩
      obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
      obtain ⟨late, positive⟩ := (mem_filter.mp hk).2
      obtain ⟨w, live, zero⟩ := days.zero k
      change eval w (q k) = 0 at zero
      refine ⟨late, w, live, ?_⟩
      simpa only [cell, here, zero, sub_zero, mul_one] using gap k positive
    have price := cap _ _ _ good
    rw [sum_image (inj q).injOn] at price
    apply le_trans _ price
    unfold T
    rw [sum_filter]
    refine sum_le_sum fun i _ => ?_
    by_cases late : m ≤ i
    · by_cases positive : 0 < a i
      · simp [cell, z, late, positive]
      simp [z, late, le_antisymm (not_lt.mp positive) (nn i)]
    simp [z, late]
  have paid : Load.Cost W (pay eval q) a :=
    cost.of_eventually_le days nn ⟨m, fun i hi => (ite_eq_left hi).ge⟩
  exact ⟨c, pos, le, _, paid.scale (show (0 : ℚ) ≤ 2 by norm_num), fun i =>
    Band.dense_iff.mpr (room i)⟩

theorem admissible_iff (h : Ceiling W eval) (days : Load.OpenDays W (pay eval q)) :
    Admissible W eval (menus q M) ↔
      (∀ n, (M n).Nonempty) ∧ Load.Windows W (pay eval q) (Band.test M) := by
  refine ⟨fun ok => ⟨fun n => ?_, windows days ok.2.2⟩, ?_⟩
  · simpa only [here] using ok.1 n (q n)
  rintro ⟨filled, win⟩
  refine ⟨fun n j => ?_, ⟨0, fun n _ j known ε pos => ?_⟩, affordable h days win⟩
  · obtain ⟨p, fit⟩ := filled n
    exact ⟨p, fun _ => fit⟩
  refine ⟨1, fun eq => ?_, by simpa using pos.le⟩
  obtain ⟨w, live, zero⟩ := days.zero n
  subst j
  exact (zero_ne_one (zero.symm.trans (known w live))).elim

theorem criterion (h : Ceiling W eval) (days : Load.OpenDays W (pay eval q)) :
    Joint W eval (menus q M) ↔
      (∀ n, (M n).Nonempty) ∧ Load.Windows W (pay eval q) (Band.test M) :=
  (joint_iff h).trans (admissible_iff h days)

end Track
end Risk

end Rati.LogicalInduction.Compact
