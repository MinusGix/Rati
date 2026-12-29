/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRadius
import Rati.LogicalInduction.UniversalSums

/-!
# Necessary cost of unrestricted quote robustness

Test the displacement budget with two markets. One shifts the even dates
and the other shifts the odd dates. Each shift is chosen against the next
unperturbed price, so the overnight change recovers the cost up to an
arbitrarily small proportional loss. The two markets can have unrelated
variation bounds, on different tails.

A date with no bounded nonconstant portfolio costs nothing. This applies
also to empty days and to systems whose nonconstant payoffs are unbounded.
-/

namespace Rati.LogicalInduction.Universal

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R} {P Q : Market Φ R}
  {s : Set World} {p p' : Φ → R} {c d e : R} {i m n : ℕ} {g : ℕ → R}

/-- At least one finite portfolio has bounded, nonconstant payoff. -/
def Moves (s : Set World) (eval : World → Φ → R) : Prop :=
  ∃ q, Spread s eval q 1 ∧ ∃ v ∈ s, ∃ w ∈ s, value (eval v) q ≠ value (eval w) q

/-- Only days on which some bounded portfolio can change value count. -/
noncomputable def effectiveCost (W : WorldStream World) (eval : World → Φ → R)
    (g : ℕ → R) (i : ℕ) : R := by
  classical
  exact if Moves (W.atDay i) eval then g i else 0

omit [IsStrictOrderedRing R] in
theorem effectiveCost_of_moves (h : Moves (W.atDay i) eval) :
    effectiveCost W eval g i = g i := by simp [effectiveCost, h]

omit [IsStrictOrderedRing R] in
theorem effectiveCost_of_static (h : ¬ Moves (W.atDay i) eval) :
    effectiveCost W eval g i = 0 := by simp [effectiveCost, h]

omit [IsStrictOrderedRing R] in
theorem effectiveCost_nonneg (W : WorldStream World) (eval : World → Φ → R)
    (nn : ∀ i, 0 ≤ g i) (i : ℕ) : 0 ≤ effectiveCost W eval g i := by
  unfold effectiveCost
  split
  · exact nn i
  · exact le_rfl

/-- With no bounded nonconstant payoff the perturbation test only sees
portfolios of spread zero. The allowed price changes are independent of
the nonnegative tolerance. -/
theorem Within.static (h : Within s eval p p' e) (still : ¬ Moves s eval) :
    Within s eval p p' 0 := by
  intro q d hd test
  have flat : Spread s eval q 0 := by
    rcases hd.eq_or_lt with rfl | pos
    · exact test
    intro v hv w hw
    by_contra! lt
    apply still
    refine ⟨_, test.normalize pos, v, hv, w, hw, ?_⟩
    rw [value_smul, value_smul]
    exact ne_of_gt (mul_lt_mul_of_pos_left (sub_pos.mp lt) (inv_pos.mpr pos))
  simpa using h _ 0 le_rfl flat

theorem within_effective_iff (nn : 0 ≤ g i) :
    Within (W.atDay i) eval p p' (effectiveCost W eval g i) ↔
      Within (W.atDay i) eval p p' (g i) := by
  by_cases h : Moves (W.atDay i) eval
  · rw [effectiveCost_of_moves h]
  rw [effectiveCost_of_static h]
  exact ⟨fun near => near.mono nn, fun near => near.static h⟩

/-- Normalize the payoff range to within any prescribed precision
without taking suprema and without assuming that either extreme is attained. -/
theorem Moves.realize [Archimedean R] (h : Moves s eval) (hc : c < 1) :
    ∃ q, Spread s eval q 1 ∧ ∃ v ∈ s, ∃ w ∈ s, c < value (eval v) q - value (eval w) q := by
  obtain ⟨q, test, v, hv, w, hw, diff⟩ := h
  let A := {r | ∃ x ∈ s, ∃ y ∈ s, r = value (eval x) q - value (eval y) q}
  obtain ⟨a, ha, pos⟩ : ∃ a ∈ A, 0 < a := by
    rcases diff.lt_or_gt with lt | gt
    · exact ⟨_, ⟨w, hw, v, hv, rfl⟩, sub_pos.mpr lt⟩
    · exact ⟨_, ⟨v, hv, w, hw, rfl⟩, sub_pos.mpr gt⟩
  have cap : BddAbove A := by
    refine ⟨1, ?_⟩
    rintro _ ⟨x, hx, y, hy, rfl⟩
    exact test x hx y hy
  let ε := (1 - c) * a / 2
  have small : 0 < ε := half_pos (mul_pos (sub_pos.mpr hc) pos)
  obtain ⟨r, ⟨x, hx, y, hy, eq⟩, best⟩ := near_max ⟨a, ha⟩ cap small
  have le := best a ha
  have width : Spread s eval q (r + ε) := fun u hu t ht => best _ ⟨u, hu, t, ht, rfl⟩
  have good := pos.trans_le le
  refine ⟨_, width.normalize good, x, hx, y, hy, ?_⟩
  rw [value_smul, value_smul, ← mul_sub, ← eq, inv_mul_eq_div, lt_div_iff₀ good]
  have cost : 2 * ε ≤ (1 - c) * (r + ε) := by
    rw [show 2 * ε = (1 - c) * a by unfold ε; ring]
    exact mul_le_mul_of_nonneg_left le (sub_pos.mpr hc).le
  linarith

/-- Whichever way the original market was about to move, one of the two
signs of the shift reinforces that displacement. -/
theorem Moves.shift_against [Archimedean R] (h : Moves s eval) (hc : c < 1) (nn : 0 ≤ e)
    (p next : Φ → R) :
    ∃ p' q, Within s eval p p' e ∧ Spread s eval q 1 ∧
      c * e ≤ |value next q - value p' q| := by
  obtain ⟨q, width, v, hv, w, hw, big⟩ := h.realize hc
  have le := mul_le_mul_of_nonneg_left big.le nn
  rcases le_total (value p q) (value next q) with up | down
  · refine ⟨_, q, within_shift hw hv nn, width, ?_⟩
    rw [value_add_left, value_smul_left, value_sub_left]
    refine le_trans ?_ (le_abs_self _)
    linarith
  · refine ⟨_, q, within_shift hv hw nn, width, ?_⟩
    rw [value_add_left, value_smul_left, value_sub_left, abs_sub_comm]
    refine le_trans ?_ (le_abs_self _)
    linarith

/-- Two fixed markets suffice to witness the whole variable error budget.
On each date one of them shifts the quote and leaves the following morning
unchanged. The same sequence of test portfolios works for both markets. -/
theorem adversary_pair [Archimedean R] (W : WorldStream World) (eval : World → Φ → R)
    (P : Market Φ R) (nn : ∀ i, 0 ≤ g i) (hc : c < 1) :
    ∃ (Q U : Market Φ R) (H : Trader Φ R),
      (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) ∧
      (∀ i, Within (W.atDay i) eval (P i) (U i) (g i)) ∧
      (∀ i, Spread (W.atDay i) eval (H i) 1) ∧
      ∀ i, c * effectiveCost W eval g i ≤ |tick Q i (H i)| + |tick U i (H i)| := by
  have one (i : ℕ) : ∃ p q, Within (W.atDay i) eval (P i) p (g i) ∧
      Spread (W.atDay i) eval q 1 ∧
      c * effectiveCost W eval g i ≤ |value (P (i + 1)) q - value p q| := by
    by_cases h : Moves (W.atDay i) eval
    · rw [effectiveCost_of_moves h]
      exact h.shift_against hc (nn i) _ _
    · rw [effectiveCost_of_static h]
      exact ⟨_, 0, Within.refl _ _ _ (nn i), fun _ _ _ _ => by simp, by simp⟩
  choose Q H test using one
  let alt (b : ℕ) : Market Φ R := fun i => if i % 2 = b then Q i else P i
  have near (b i : ℕ) : Within (W.atDay i) eval (P i) (alt b i) (g i) := by
    unfold alt
    split
    · exact (test i).1
    · exact Within.refl _ _ _ (nn i)
  have hit (i b : ℕ) (parity : i % 2 = b) :
      c * effectiveCost W eval g i ≤ |tick (alt b) i (H i)| := by
    have next : (i + 1) % 2 ≠ b := by omega
    simp only [tick, alt, ite_eq_right next, ite_eq_left parity]
    exact (test i).2.2
  refine ⟨alt 0, alt 1, H, near 0, near 1, fun i => (test i).2.1, fun i => ?_⟩
  by_cases even : i % 2 = 0
  · exact le_add_of_le_of_nonneg (hit i 0 even) (abs_nonneg _)
  · exact le_add_of_nonneg_of_le (abs_nonneg _) (hit i 1 (by omega))

/-- Robust finite variation alone is enough. Its bounds need not be
uniform across markets. There is no permanent-survivor assumption. -/
theorem effective_cost_of_robust_variation [Archimedean R] (nn : ∀ i, 0 ≤ g i)
    (robust : ∀ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) →
      FiniteVariation W eval Q) : FiniteCost (effectiveCost W eval g) := by
  have nonneg := effectiveCost_nonneg W eval nn
  by_cases live : ∀ n, (W.atDay n).Nonempty
  · obtain ⟨Q, U, H, nearQ, nearU, width, hit⟩ :=
      adversary_pair W eval P nn (by norm_num : (1 / 2 : R) < 1)
    obtain ⟨a, B, capQ⟩ := robust Q nearQ
    obtain ⟨b, C, capU⟩ := robust U nearU
    apply FiniteCost.of_tail (m := max a b) (d := 2 * (B + C)) nonneg
    intro n hn
    have q := capQ.later (le_max_left a b) n hn (live n) H (fun i _ => width i)
    have u := capU.later (le_max_right a b) n hn (live n) H (fun i _ => width i)
    have le := Finset.sum_le_sum (s := Finset.Ico (max a b) n) (fun i _ => hit i)
    rw [← Finset.mul_sum, Finset.sum_add_distrib] at le
    linarith
  obtain ⟨m, empty⟩ := not_forall.mp live
  apply FiniteCost.of_tail (m := m) (d := 0) nonneg
  intro n _
  apply le_of_eq
  refine Finset.sum_eq_zero fun i hi => effectiveCost_of_static ?_
  rintro ⟨_, _, v, hv, _⟩
  exact empty ⟨v, W.anti (Finset.mem_Ico.mp hi).1 hv⟩

/-- Robust unrestricted safety forces finite total tolerance on all
dates with a bounded nonconstant payoff. -/
theorem effective_cost_of_robust [Archimedean R] (nn : ∀ i, 0 ≤ g i)
    (robust : ∀ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) →
      IsLogicalInductorStream W eval Set.univ Q) : FiniteCost (effectiveCost W eval g) :=
  effective_cost_of_robust_variation nn fun Q near => variation_of_li (robust Q near)

/-- On a stream admitting a bounded nonconstant portfolio every day,
the entire tolerance budget must be finite. -/
theorem cost_of_robust [Archimedean R] (moves : ∀ i, Moves (W.atDay i) eval)
    (nn : ∀ i, 0 ≤ g i)
    (robust : ∀ Q, (∀ i, Within (W.atDay i) eval (P i) (Q i) (g i)) →
      IsLogicalInductorStream W eval Set.univ Q) : FiniteCost g := by
  have eq : effectiveCost W eval g = g := funext fun i => effectiveCost_of_moves (moves i)
  simpa only [eq] using effective_cost_of_robust nn robust

end Rati.LogicalInduction.Universal
