/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScoreWindows

/-! # Disjoint clock intervals starting at repeated triggers

When a trigger is observed outside the current interval, start
a fresh trial. Its label changes before the next observation.
An arbitrary infinite set of trial numbers then gives arbitrarily
late starting times whenever triggers recur and the clock diverges.
-/

noncomputable section
namespace Rati.Learning.Trials
open Set Filter
open scoped Topology

variable {T : ℕ → ℝ} {E : ℕ → Prop} {t u d C w : ℝ} {i j k n : ℕ}

structure State where
  label : ℕ
  finish : ℝ

namespace State

variable {s : State}

open Classical in
def update (s : State) (C t : ℝ) (e : Prop) :=
  if s.finish < t ∧ e then (⟨s.label + 1, t + C⟩ : State) else s

def selected (s : State) (j : ℕ) (t : ℝ) := s.label = j + 1 ∧ t ≤ s.finish

theorem next_label (s : State) (C t : ℝ) (e : Prop) :
    s.label ≤ (s.update C t e).label := by
  rw [update]
  split <;> simp

/-- Invariant for the weight spent on trial j up to the current node. -/
structure Budget (s : State) (j : ℕ) (C t w : ℝ) : Prop where
  cap : w ≤ C + 1
  wait : s.label ≤ j → w = 0
  current : s.label = j + 1 → w ≤ t + C - s.finish

theorem initial (j : ℕ) (hc : 0 ≤ C) (t : ℝ) : Budget ⟨0, 0⟩ j C t 0 :=
  ⟨by linarith only [hc], fun _ => rfl, fun h => by simp at h⟩

theorem Budget.open_interval (h : Budget s j C t w) (e : Prop) :
    Budget (s.update C t e) j C t w := by
  rw [update]
  split
  · refine ⟨h.cap, fun hh => h.wait (Nat.le_of_succ_le hh), fun hh => ?_⟩
    change s.label + 1 = j + 1 at hh
    rw [h.wait (Nat.succ.inj hh).le]
    exact (sub_self _).symm.le
  exact h

theorem Budget.idle (h : Budget s j C t w) (hu : t ≤ u) : Budget s j C u w :=
  ⟨h.cap, h.wait, fun he => (h.current he).trans
    (sub_le_sub (add_le_add_left hu _) le_rfl)⟩

theorem Budget.spend (h : Budget s j C t w) (he : s.selected j t) (hd : d ≤ 1) :
    Budget s j C (t + d) (w + d) := by
  have hh := h.current he.1
  refine ⟨by linarith only [he.2, hh, hd], fun hl => ?_, fun _ => by linarith only [hh]⟩
  exact ((Nat.not_succ_le_self j) (he.1.symm.le.trans hl)).elim

end State

variable {M : ℕ → State}

structure Schedule (T : ℕ → ℝ) (E : ℕ → Prop) (C : ℝ) (M : ℕ → State) : Prop where
  step : ∀ n, M (n + 1) = (M n).update C (T n) (E n)

def Start (T : ℕ → ℝ) (E : ℕ → Prop) (C : ℝ) (M : ℕ → State) (i j : ℕ) :=
  E i ∧ (M i).label = j ∧ M (i + 1) = ⟨j + 1, T i + C⟩

namespace Schedule
variable (h : Schedule T E C M)
include h

theorem mono : Monotone (fun i => (M i).label) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [h.step]
  exact State.next_label _ _ _ _

theorem next (ht : Tendsto T atTop atTop) (he : ∃ᶠ n in atTop, E n) (k : ℕ) :
    ∃ i ≥ k, Start T E C M i (M k).label := by
  by_contra! hn
  have same (i) (hi : k ≤ i) : M i = M k := by
    induction i, hi using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      rw [h.step, ih, State.update]
      split
      · next hh =>
        apply (hn i hi).elim
        exact ⟨hh.2, by rw [ih], by rw [h.step, ih, State.update, ite_eq_left hh]⟩
      rfl
  obtain ⟨i, hi, hk, ht'⟩ := (he.and_eventually ((eventually_ge_atTop k).and
    (ht.eventually (eventually_gt_atTop (M k).finish)))).exists
  have hu := same (i + 1) (Nat.le_succ_of_le hk)
  rw [h.step, same i hk, State.update, ite_eq_left ⟨ht', hi⟩] at hu
  exact (Nat.succ_ne_self _ (congrArg State.label hu)).elim

theorem start (ht : Tendsto T atTop atTop) (he : ∃ᶠ n in atTop, E n)
    (hj : (M k).label ≤ j) : ∃ i ≥ k, Start T E C M i j := by
  induction j, hj using Nat.le_induction with
  | base => exact h.next ht he k
  | succ j _ ih =>
    obtain ⟨i, hi, hs⟩ := ih
    obtain ⟨n, hn, h'⟩ := h.next ht he (i + 1)
    rw [hs.2.2] at h'
    exact ⟨n, hi.trans (Nat.le_of_succ_le hn), h'⟩

theorem frequent {P : ℕ → Prop} (ht : Tendsto T atTop atTop) (he : ∃ᶠ n in atTop, E n)
    (hp : ∃ᶠ j in atTop, P j) :
    ∃ᶠ i in atTop, ∃ j, Start T E C M i j ∧ P j := by
  refine frequently_atTop.mpr fun k => ?_
  obtain ⟨j, hj, hk⟩ := (hp.and_eventually (eventually_ge_atTop (M k).label)).exists
  obtain ⟨i, hi, hh⟩ := h.start ht he hk
  exact ⟨i, hi, j, hh, hj⟩

theorem during (ht : Monotone T) (hs : Start T E C M i j) (hi : i ≤ n) (hn : T n ≤ T i + C) :
    (M (n + 1)).selected j (T n) := by
  suffices M (n + 1) = ⟨j + 1, T i + C⟩ by rw [this]; exact ⟨rfl, hn⟩
  induction n, hi using Nat.le_induction with
  | base => exact hs.2.2
  | succ n _ ih =>
    rw [h.step, ih ((ht (Nat.le_succ n)).trans hn), State.update, ite_eq_right]
    exact fun hh => hn.not_gt hh.1

end Schedule
end Rati.Learning.Trials
