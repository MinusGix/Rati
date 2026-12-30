/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BooleanFrontierApproxMean

/-!
# A fixed positive product error never suffices

For every positive rational error, a countable Boolean language with
infinitely many distinct payoff profiles can replicate every pairwise
product to that error on the whole support and still protect against
every schedule at a constant price. The depth bound is linear in the
reciprocal accuracy parameter.

The proof chooses a separate coupled ensemble for each finite portfolio.
In this ensemble each long position moves down and each short position
moves up by at least 2/(63d) in expectation relative to the common quote.
A unit risk constraint then controls the total size of the portfolio.
-/

namespace Rati.LogicalInduction.BooleanFrontier.Approx

open Finset
open Universal (Centered li_of_centered)

variable {d : ℕ} [NeZero d]

private theorem expected_floor (h : Portfolio (Atom d) ℚ)
    (risk : ∀ w, -1 ≤ portfolioProfit (fun _ => quote none) eval h w 0)
    (p : Policy d) : -1 ≤ ∑ i ∈ h.support, h i * (quote p i - quote none i) := by
  let n := h.support.sup fun i => i.1 + 1
  calc
    _ = mean (d := d) n (fun _ => -1) := (mean_const ..).symm
    _ ≤ mean n (fun s => portfolioProfit (fun _ => quote none) eval h (p, s) 0) :=
      mean_mono fun _ => risk _
    _ = _ := by
      simp only [portfolioProfit, Finsupp.sum, mean_sum, mean_mul, mean_sub, mean_const]
      exact sum_congr rfl fun i hi => by
        rw [quote_stable p i (Finset.le_sup (f := fun j => j.1 + 1) hi)]

/-- Choose all target directions against the holdings, including directions
for both a parent and its dependent claims. -/
theorem centered (d : ℕ) [NeZero d] :
    Centered Set.univ (eval (d := d)) (quote none) (63 * d / 2) := by
  intro h risk w _
  let a := fun i => decide (h i < 0)
  let M := 7 * size d / 2
  have pos : 0 < M := half_pos (mul_pos (by norm_num) (size_pos d))
  have against (i : Atom d) : h i * (eval w i - quote none i) ≤
      -M * (h i * (quote (some a) i - quote none i)) := by
    have gap := (div_le_iff₀' pos).mp (quote_gap a i)
    have unit := bit_unit (truth w i)
    have price := quote_unit (none : Policy d) i
    rw [mul_left_comm (-M)]
    unfold eval
    by_cases neg : h i < 0
    · simp only [a, neg, decide_true, ↓reduceIte] at gap
      exact mul_le_mul_of_nonpos_left (by linarith [unit.1, price.2]) neg.le
    · simp only [a, neg, decide_false, Bool.false_eq_true, ↓reduceIte] at gap
      exact mul_le_mul_of_nonneg_left (by linarith [unit.2, price.1]) (le_of_not_gt neg)
  calc
    _ ≤ ∑ i ∈ h.support, -M * (h i * (quote (some a) i - quote none i)) :=
      sum_le_sum (fun i _ => against i)
    _ = -M * ∑ i ∈ h.support, h i * (quote (some a) i - quote none i) := (mul_sum ..).symm
    _ ≤ -M * -1 := mul_le_mul_of_nonpos_left
      (expected_floor h (fun v => risk v trivial) (some a)) (neg_nonpos.mpr pos.le)
    _ = _ := by unfold M size; ring

theorem safe (d : ℕ) [NeZero d] :
    IsLogicalInductorStream (.const Set.univ) (eval (d := d)) Set.univ (fun _ => quote none) :=
  li_of_centered (centered d)

/-- Every requested tolerance holds simultaneously for every pair on all
worlds of one language. The language may depend on the tolerance. -/
theorem counterexample {ε : ℚ} (pos : 0 < ε) :
    ∃ (Φ H : Type) (v : H → Φ → ℚ) (p : Φ → ℚ), Countable Φ ∧
      (∀ w i, v w i = 0 ∨ v w i = 1) ∧ (Set.range v).Infinite ∧
      ApproxProducts (Set.range v) ε ∧
      Centered Set.univ v p (63 * (⌈1 / (2 * ε)⌉₊ : ℚ) / 2) ∧
      IsLogicalInductorStream (.const Set.univ) v Set.univ (fun _ => p) := by
  let n := ⌈1 / (2 * ε)⌉₊
  have hn : 0 < n := Nat.ceil_pos.mpr (by positivity)
  have : NeZero n := ⟨hn.ne'⟩
  refine ⟨Atom n, World n, eval, quote none, inferInstance, boolean, infinite n, ?_,
    centered n, safe n⟩
  intro i j
  obtain ⟨g, close⟩ := products (d := n) i j
  have nf : 0 < (n : ℚ) := by exact_mod_cast hn
  have le : 1 / (2 * n : ℚ) ≤ ε := by
    have h : 1 / (2 * ε) ≤ (n : ℚ) := Nat.le_ceil _
    apply (div_le_iff₀ (by positivity : 0 < (2 * n : ℚ))).mpr
    linarith only [(div_le_iff₀ (by positivity : 0 < 2 * ε)).mp h]
  exact ⟨g, fun v hv => (close v hv).trans le⟩

end Rati.LogicalInduction.BooleanFrontier.Approx
