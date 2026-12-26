/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.Inverse

/-! # Iterating the inverse coverage test

Extract one finite sublist with a response at every index. The same
list is used at every level. See docs/PARITY_RECURSION.md.
-/

noncomputable section
namespace Rati.Condensation.Recursion
open Finset Real

section Core
variable {ι : Type} [DecidableEq ι]

/-- The excess over c times the Poisson coverage curve. -/
def excess (p : ι → ℝ) (u : Finset ι → ℝ) (c : ℝ) (s : Finset ι) : ℝ :=
  u s - c * (1 - exp (-(∑ i ∈ s, p i)))

/-- If deletion does not help, the probability of no rival given a hit
exceeds the ordinary no-rival probability by at least c - 1 - p. -/
theorem deletion {c m p u v : ℝ} (hc : 0 ≤ c) (hp : 0 < p)
    (cap : u - v ≤ p)
    (positive : 0 < u - c * (1 - exp (-m)))
    (best : v - c * (1 - exp (-(m - p))) ≤ u - c * (1 - exp (-m))) :
    c - 1 - p < (u - v) / p - (1 - v) := by
  rw [show -(m - p) = -m + p by ring, Real.exp_add] at best
  have l := mul_le_mul_of_nonneg_left (Real.add_one_le_exp p)
    (mul_nonneg hc (Real.exp_pos (-m)).le)
  have t : c * exp (-m) ≤ (u - v) / p := by
    apply (le_div_iff₀ hp).mpr
    linarith only [l, best]
  linarith only [t, positive, cap]

/-- A uniform response for every member of the same nonempty core.
For a list with coverage u the quotient is its conditional unique-hit rate. -/
theorem exists_core (p : ι → ℝ) (u : Finset ι → ℝ) (c : ℝ) (s : Finset ι)
    (hc : 0 ≤ c) (pos : ∀ i ∈ s, 0 < p i) (empty : u ∅ = 0)
    (cap : ∀ t ⊆ s, ∀ i ∈ t, u t - u (t.erase i) ≤ p i)
    (gap : 0 < excess p u c s) :
    ∃ t ⊆ s, t.Nonempty ∧ 0 < excess p u c t ∧
      ∀ i ∈ t, c - 1 - p i < (u t - u (t.erase i)) / p i - (1 - u (t.erase i)) := by
  obtain ⟨t, ht, best⟩ := exists_max_image s.powerset (excess p u c)
    ⟨s, mem_powerset.mpr (by exact Subset.rfl)⟩
  have sub := mem_powerset.mp ht
  have good := gap.trans_le (best s (mem_powerset.mpr Subset.rfl))
  refine ⟨t, sub, ?_, good, ?_⟩
  · apply nonempty_iff_ne_empty.mpr
    intro h
    simp [h, excess, empty] at good
  intro i hi
  apply deletion hc (pos i (sub hi)) (cap t sub i hi) good
  have e := best (t.erase i) (mem_powerset.mpr ((erase_subset i t).trans sub))
  unfold excess at e
  rwa [sum_erase_eq_sub hi] at e

/-- Filter rivals at any depth. The fresh mass lost bounds how much
the positive absence advantage can decrease, with no conditional error. -/
theorem filter_response {a b x y gap loss : ℝ}
    (base : gap < a - b) (keep : a ≤ x) (fresh : y ≤ b + loss) :
    gap - loss < x - y := by linarith

/-- On a cloud, a core hit fails to be the unique selected core hit
only if at least one candidate was left unselected. -/
theorem unique_selected (s t : Finset ι) (ht : t ⊆ s) (i : ι) :
    (if t.Nonempty then (1 : ℝ) else 0) - (s.card - (if i ∈ s then 1 else 0)) ≤
      if t = {i} then 1 else 0 := by
  by_cases hit : t.Nonempty
  · have hs := card_pos.mpr (hit.mono ht)
    by_cases one : s.card = 1
    · obtain ⟨j, rfl⟩ := card_eq_one.mp one
      have eq : t = {j} := by
        apply Subset.antisymm ht
        obtain ⟨k, hk⟩ := hit
        have h := mem_singleton.mp (ht hk)
        exact singleton_subset_iff.mpr (h ▸ hk)
      by_cases e : i = j <;> simp [eq, e, Ne.symm]
    have large : (2 : ℝ) ≤ s.card := by exact_mod_cast (show 2 ≤ s.card by omega)
    split_ifs <;> linarith
  · have h := not_nonempty_iff_eq_empty.mp hit
    by_cases hi : i ∈ s
    · have le : (1 : ℝ) ≤ s.card := by exact_mod_cast card_pos.mpr (show s.Nonempty from ⟨i, hi⟩)
      simp [h, hi, le]
    simp [h, hi]

end Core

/-- One cell of an iterated binary partition. -/
theorem cell_bounds {m : ℕ} {z : ℕ → ℝ} {l u : ℝ}
    (hl : 0 ≤ l) (hu : 0 ≤ u)
    (steps : ∀ i < m, l * z i ≤ z (i + 1) ∧ z (i + 1) ≤ u * z i) :
    l ^ m * z 0 ≤ z m ∧ z m ≤ u ^ m * z 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨a, b⟩ := ih fun i hi => steps i (by omega)
    obtain ⟨c, d⟩ := steps m (by omega)
    rw [pow_succ', pow_succ' u, mul_assoc, mul_assoc]
    exact ⟨(mul_le_mul_of_nonneg_left a hl).trans c,
      d.trans (mul_le_mul_of_nonneg_left b hu)⟩

/-- A nested sequence retaining the distinguished index until its
own step decodes the step exactly when that index is the sole hit. -/
theorem read_depth {ι : Type} (T : ℕ → Set ι) (hits : Set ι)
    (nested : Antitone T) {k : ℕ} {i : ι}
    (before : i ∈ T k) (after : i ∉ T (k + 1))
    (unique : hits ∩ T 0 = {i}) (l : ℕ) :
    (hits ∩ T l).Nonempty ↔ l ≤ k := by
  constructor
  · rintro ⟨j, h, hj⟩
    have ji : j = i := by
      have mem : j ∈ hits ∩ T 0 := ⟨h, nested (Nat.zero_le l) hj⟩
      simpa [unique] using mem
    by_contra! gt
    exact after (nested (show k + 1 ≤ l by omega) (ji ▸ hj))
  · intro le
    have mem : i ∈ hits ∩ T 0 := by simp [unique]
    exact ⟨i, mem.1, nested le before⟩

/-- Finite signed-measure form of the contraction step. On each fiber
of the first answer, every output event has oscillation at most d.
Take w = P - t Q for t at least one, or interchange P and Q. -/
theorem event_contraction {ι : Type} (s : Finset ι) (w h : ι → ℝ)
    {d : ℝ} (mass : ∑ i ∈ s, w i ≤ 0)
    (pos : ∀ i ∈ s, 0 ≤ h i)
    (osc : ∀ i ∈ s, ∀ j ∈ s, h i - h j ≤ d) :
    (∑ i ∈ s, w i * h i) ≤ d * ∑ i ∈ s, max (w i) 0 := by
  rcases s.eq_empty_or_nonempty with e | ne
  · simp [e]
  obtain ⟨j, hj, minj⟩ := exists_min_image s h ne
  have step (i : ι) (hi : i ∈ s) :
      w i * h i ≤ d * max (w i) 0 + w i * h j := by
    rcases le_total 0 (w i) with p | p
    · rw [max_eq_left p]
      linarith only [mul_le_mul_of_nonneg_right (osc i hi j hj) p]
    rw [max_eq_right p]
    linarith only [mul_le_mul_of_nonpos_left (minj i hi) p]
  have a := sum_le_sum step
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at a
  linarith only [a, mul_nonpos_of_nonneg_of_nonpos (pos j hj) mass]

/-- A fixed amount of successful decoding transfers through a bounded
conditional information cost. The logarithm bound is checked separately. -/
theorem transfer {a q : ℝ} (mass : 39 / 10000 ≤ a) (hq : 0 < q)
    (budget : -a * log q ≤ 219 / 1000 + a * (1 - log a))
    (num : -(56 / 10) ≤ log (39 / 10000)) :
    exp (-63) < q := by
  have ha : 0 < a := by linarith
  have low := num.trans (log_le_log (by norm_num) mass)
  rw [← Real.lt_log_iff_exp_lt hq]
  apply lt_of_mul_lt_mul_left _ ha.le
  linarith only [budget, mass, mul_le_mul_of_nonneg_left low ha.le]

end Rati.Condensation.Recursion
