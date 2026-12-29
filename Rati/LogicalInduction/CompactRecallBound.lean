/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecallPairs

/-!
# What finite recall rules out

When the opening price is never remembered, a one-unit loss budget
on the permitted histories bounds profit by seven on every one of
them. When only finitely many openings are remembered, every history
still has bounded gains if each has bounded losses. The loss bounds
may differ across histories.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

def profit (z : Strategy Unit) (t : ℕ) (P : Market Unit ℚ) (w : Bool) :=
  worldProfit P pay (z P) w t

theorem cumulative (z : Strategy Unit) (P Q R S : Market Unit ℚ) (t : ℕ) :
    mix P Q R S (profit z t) = ∑ i ∈ range (t+1), mix P Q R S (day z i) := by
  simp only [mix, profit, worldProfit, day, sum_add_distrib, mul_sum]

theorem estimate (memory : FiniteRecall z n) (hp : Panel.Fits menus P)
    (hq : Panel.Fits menus Q) (hr : Panel.Fits menus R) (hs : Panel.Fits menus S)
    (paths : Pair P Q R S n) (t : ℕ) :
    mix P Q R S (profit z t) ≤ ∑ i ∈ range (2 * n), |mix P Q R S (day z i)| := by
  rw [cumulative]
  let f i := mix P Q R S (day z i)
  let m := min (t+1) (2 * n)
  have eq : ∑ i ∈ range m, f i = ∑ i ∈ range (t+1), f i := by
    refine sum_subset (range_mono (min_le_left ..)) fun i hi miss => ?_
    have late : 2 * n ≤ i := by
      simp only [m, mem_range] at miss hi
      omega
    exact cancels memory hp hq hr hs paths late
  change (∑ i ∈ range (t+1), f i) ≤ _
  rw [← eq]
  exact (sum_le_sum (s := range m) fun i _ => le_abs_self (f i)).trans
    (sum_le_sum_of_subset_of_nonneg (range_mono (min_le_right ..)) (fun _ _ _ => abs_nonneg _))

theorem gains {a b c d K : ℚ} {g : Market Unit ℚ → Bool → ℚ}
    (h : mix P Q R S g ≤ K) (p : ∀ w, -a ≤ g P w) (q : ∀ w, -b ≤ g Q w)
    (r : -c ≤ g R false) (s : -d ≤ g S true) (w) :
    g P w ≤ K + a + 2*b + 2*c + 2*d := by
  unfold mix at h
  cases w <;> linarith only [h, p false, p true, q false, q true, r, s]

theorem seven (memory : FiniteRecall z 0)
    (backed : ∀ P, Panel.Fits menus P → ∀ t w, -1 ≤ profit z t P w)
    (hp : Panel.Fits menus P) (t w) : profit z t P w ≤ 7 := by
  obtain ⟨Q, R, S, hq, hr, hs, paths⟩ := partners hp 0
  have cap : mix P Q R S (profit z t) ≤ 0 := by
    simpa using estimate memory hp hq hr hs paths t
  convert gains cap (backed P hp t) (backed Q hq t) (backed R hr t _) (backed S hs t _) w using 1
  norm_num

theorem bounded (memory : FiniteRecall z n)
    (safe : ∀ P, Panel.Fits menus P → BoundedBelowStream worlds pay P (z P))
    (hp : Panel.Fits menus P) : ¬ ExploitsStream worlds pay P (z P) := by
  obtain ⟨Q, R, S, hq, hr, hs, paths⟩ := partners hp n
  obtain ⟨a, p⟩ := safe P hp
  obtain ⟨b, q⟩ := safe Q hq
  obtain ⟨c, r⟩ := safe R hr
  obtain ⟨d, s⟩ := safe S hs
  let K := ∑ i ∈ range (2 * n), |mix P Q R S (day z i)|
  intro hit
  obtain ⟨t, w, _, high⟩ := hit.2 (K + a + 2*b + 2*c + 2*d)
  exact high.not_ge (gains (estimate memory hp hq hr hs paths t)
    (fun w => p t w trivial) (fun w => q t w trivial) (r t false trivial) (s t true trivial) w)

theorem full (t : ℕ) : (menus t).Nonempty := by
  rcases parity t with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, opened.mpr (.inl rfl)⟩
  exact ⟨_, closed.mpr rfl⟩

theorem answer (memory : FiniteRecall z n) :
    ∃ P, Panel.Fits menus P ∧ ¬ ExploitsStream worlds pay P (z P) := by
  by_contra! bad
  choose P fit using full
  exact bounded memory (fun _ h => (bad _ h).1) fit (bad P fit)

end Recall

end Rati.LogicalInduction.Compact
