/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.AdaptiveQuote
import Rati.LogicalInduction.QuoteHull

/-!
# An adaptive test for the entire convex hull of a moving panel

A panel and all its linear tests are chosen from the strictly earlier
history. Only the stakes of those tests see today's prices. Trading them
together as one policy covers even a violation that moves between tests.
The list is finite each day but may be very large.
-/

namespace Rati.LogicalInduction.AdaptiveHull

open AdaptiveQuote QuoteHull MovingClaims

variable {Φ World : Type*}

/-- A preselected description of the panel. The subsequent test list
does not depend on today's quote. -/
def tests (q : Panel Φ) (b : Bank q.pay) : List (Test Φ) :=
  b.faces.map (fun f => q.test f.h f.upper)

theorem valid (q : Panel Φ) (b : Bank q.pay) (v : Φ → ℚ) (fits : q.distance v ≤ q.tolerance)
    (t : Test Φ) (mem : t ∈ tests q b) :
    t.quote v ≤ t.upper := by
  obtain ⟨f, hf, rfl⟩ := List.mem_map.mp mem
  have le := (le_max_right _ _).trans ((b.excess_le hf (q.read v)).trans fits)
  rw [Panel.quote]
  exact sub_le_iff_le_add'.mp le

private theorem attained (l : List ℚ) :
    l.foldr max 0 = 0 ∨ l.foldr max 0 ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons a l ih =>
    rw [List.foldr_cons]
    rcases le_total a (l.foldr max 0) with ha | ha
    · rw [max_eq_right ha]
      exact ih.imp id (List.mem_cons_of_mem _)
    · rw [max_eq_left ha]
      exact .inr (by simp)

/-- Charge covers the squared distance beyond tolerance, even if the
maximizing face cannot be chosen as a function of the current quote. -/
theorem detects (q : Panel Φ) (b : Bank q.pay) (v : Φ → ℚ) :
    (max 0 (q.distance v - q.tolerance)) ^ 2 ≤ AdaptiveBatch.charge (tests q b) v := by
  rw [Panel.distance, ← b.maximum_eq]
  rcases attained (b.faces.map (fun f => f.excess (q.read v))) with hz | hm
  · change b.maximum (q.read v) = 0 at hz
    rw [hz, max_eq_left (sub_nonpos.mpr q.nonneg), zero_pow (by decide : 2 ≠ 0)]
    exact AdaptiveBatch.nonneg _ _
  obtain ⟨f, hf, he⟩ := List.mem_map.mp hm
  have mem : q.test f.h f.upper ∈ tests q b := List.mem_map_of_mem hf
  apply le_trans _ (AdaptiveBatch.loss_le mem v)
  change f.excess (q.read v) = b.maximum (q.read v) at he
  rw [← he, Test.loss, show (q.test f.h f.upper).weight = 1 from rfl, one_mul,
    Test.excess, Panel.quote]
  apply pow_le_pow_left₀ (le_max_left _ _)
  simp only [Face.excess, Panel.test, ← sub_sub]
  rcases le_total ((∑ j, f.h j * q.read v j) - f.upper) 0 with lo | hi
  · rw [max_eq_left lo, max_eq_left (sub_nonpos.mpr q.nonneg)]
    exact le_max_left _ _
  · rw [max_eq_right hi]

abbrev Schedule (Φ : Type*) := (n : ℕ) → (Fin n → Φ → ℚ) → Panel Φ

def current (pick : Schedule Φ) (P : Market Φ ℚ) (n : ℕ) := pick n (fun i => P i.val)

/-- Existence construction. No efficiency bound or executable oracle for
computing the faces is required. -/
noncomputable def allTests (pick : Schedule Φ) : AdaptiveBatch.Schedule Φ := fun n h =>
  tests (pick n h) (bank (pick n h).pay)

noncomputable def critic (pick : Schedule Φ) := AdaptiveBatch.policy (allTests pick)

/-- One registered trader per moving panel schedule. The claim language
and world type can both be infinite. Coverage only needs to hold along
the published history. -/
theorem bounded {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}
    (pick : Schedule Φ) (live : ∀ n, (W.atDay n).Nonempty)
    (cover : ∀ n, ∀ w ∈ W.atDay n, let q := current pick P n
      q.distance (eval w) ≤ q.tolerance)
    (safe : ¬ExploitsStream W eval P ((critic pick).toTrader P)) :
    ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1),
      (let q := current pick P n
       (max 0 (q.distance (P n) - q.tolerance)) ^ 2) ≤ C := by
  obtain ⟨C, h⟩ := AdaptiveBatch.bounded (allTests pick) live (eval := eval) (P := P)
    (fun n w hw => valid (current pick P n) (bank _) (eval w) (cover n w hw)) safe
  exact ⟨C, fun N => (Finset.sum_le_sum fun n _ =>
    detects (current pick P n) (bank _) (P n)).trans (h N)⟩

/-! ## Uniform decision guarantees -/

/-- An affine score on one panel. The offset can include a known setup cost.
The normalization limits exposure to uncertainty in the panel prices. -/
structure Action (q : Panel Φ) where
  h : Fin (q.width + 1) → ℚ
  cash : ℚ
  norm : ∑ j, |h j| ≤ 1

namespace Action

variable {q : Panel Φ}

/-- Value in a published or projected price vector. -/
def score (a : Action q) (v : Fin (q.width + 1) → ℚ) := a.cash + ∑ j, a.h j * v j

/-- One common mixture for all actions. It is selected independently of
the menu and the action taken. -/
noncomputable def projected (q : Panel Φ) (v : Φ → ℚ) := fun j =>
  ∑ i, (QuoteDistance.optimal q.pay (q.read v)).w i * q.pay i j

/-- A bound on every coordinate suffices for an action chosen later. -/
theorem close_to (a : Action q) (v : Φ → ℚ) {z : Fin (q.width + 1) → ℚ} {d : ℚ}
    (err : ∀ j, |q.read v j - z j| ≤ d) :
    |a.score (q.read v) - a.score z| ≤ d := by
  simpa only [score, add_sub_add_left_eq_sub, mul_sub, Finset.sum_sub_distrib] using
    QuoteDistance.exposure_le a.norm err

theorem regret_to (a b : Action q) (v : Φ → ℚ) {z : Fin (q.width + 1) → ℚ} {d : ℚ}
    (err : ∀ j, |q.read v j - z j| ≤ d)
    (chosen : b.score (q.read v) ≤ a.score (q.read v)) :
    b.score z - a.score z ≤ 2 * d := by
  linarith only [chosen, (abs_le.mp (a.close_to v err)).2, (abs_le.mp (b.close_to v err)).1]

theorem close (a : Action q) (v : Φ → ℚ) :
    |a.score (q.read v) - a.score (projected q v)| ≤ q.distance v :=
  a.close_to v (QuoteDistance.optimal q.pay (q.read v)).error

/-- Price of following the quoted winner, evaluated under the same
nearest mixture for both options. It gives no bound on error relative
to a particular world. -/
theorem regret (a b : Action q) (v : Φ → ℚ)
    (chosen : b.score (q.read v) ≤ a.score (q.read v)) :
    b.score (projected q v) - a.score (projected q v) ≤ 2 * q.distance v :=
  a.regret_to b v (QuoteDistance.optimal q.pay (q.read v)).error chosen

end Action

/-- One prefix bound applies simultaneously to every sequence of
comparisons, even comparisons selected *after* publication. All the
comparisons on a given date use the same reference prices. -/
def RegretAt (pick : Schedule Φ) (P : Market Φ ℚ)
    (z : (n : ℕ) → Fin ((current pick P n).width + 1) → ℚ) : Prop :=
    ∃ C : ℚ, ∀ (N : ℕ) (a b : (n : ℕ) → Action (current pick P n)),
      (∀ n ≤ N, let q := current pick P n
        (b n).score (q.read (P n)) ≤ (a n).score (q.read (P n))) →
      ∑ n ∈ Finset.range (N + 1),
        (let q := current pick P n
         (max 0 ((b n).score (z n) - (a n).score (z n) - 2 * q.tolerance)) ^ 2) ≤ C

theorem regret_of_error (pick : Schedule Φ) (P : Market Φ ℚ)
    (z : (n : ℕ) → Fin ((current pick P n).width + 1) → ℚ)
    (d : ℕ → ℚ) (err : ∀ n j, |(current pick P n).read (P n) j - z n j| ≤ d n)
    (budget : ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1),
      (max 0 (d n - (current pick P n).tolerance)) ^ 2 ≤ C) :
    RegretAt pick P z := by
  obtain ⟨C, bound⟩ := budget
  refine ⟨4 * C, fun N a b h => ?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_left (bound N) (show (0 : ℚ) ≤ 4 by decide))
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro n hn
  have le := (a n).regret_to (b n) (P n) (err n)
    (h n (Nat.le_of_lt_succ (Finset.mem_range.mp hn)))
  let r := d n - (current pick P n).tolerance
  change _ ≤ 4 * (max 0 r) ^ 2
  rw [show (4 : ℚ) = 2^2 by decide, ← mul_pow]
  apply pow_le_pow_left₀ (le_max_left _ _)
  apply max_le (mul_nonneg (by decide) (le_max_left _ _))
  linarith only [le, le_max_right 0 r]

/-- Use the same closest rational mixture for all comparisons on a date.
The actual trader still commits its tests before publication. -/
def RegretBudget (pick : Schedule Φ) (P : Market Φ ℚ) : Prop :=
  RegretAt pick P fun n => Action.projected (current pick P n) (P n)

theorem regret_of_distance (pick : Schedule Φ) (P : Market Φ ℚ)
    (budget : ∃ C : ℚ, ∀ N, ∑ n ∈ Finset.range (N + 1),
      (let q := current pick P n
       (max 0 (q.distance (P n) - q.tolerance)) ^ 2) ≤ C) :
    RegretBudget pick P :=
  regret_of_error pick P _ (fun n => (current pick P n).distance (P n))
    (fun _ => (QuoteDistance.optimal _ _).error) budget

theorem bounded_regret {W : WorldStream World} {eval : World → Φ → ℚ} {P : Market Φ ℚ}
    (pick : Schedule Φ) (live : ∀ n, (W.atDay n).Nonempty)
    (cover : ∀ n, ∀ w ∈ W.atDay n, let q := current pick P n
      q.distance (eval w) ≤ q.tolerance)
    (safe : ¬ExploitsStream W eval P ((critic pick).toTrader P)) :
    RegretBudget pick P :=
  regret_of_distance pick P (bounded pick live cover safe)

end Rati.LogicalInduction.AdaptiveHull
