/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPanelScaled

/-!
# Clearing a finite book on unbounded payoffs

Remove a constant-payoff direction whenever one exists. The
amplified tests control the price of the eliminated position, and
the remaining book has exactly the same spread as before. When
there are no such directions left, ordinary tests suffice.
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


theorem controls (trials : Trials u s eval r a) (exactly : Exact u s eval r)
    (small : ∀ p, (H p).support ⊆ F)
    (coeff : ∀ j, Moderate (fun p => H p j)) (pos : 0 < ε) :
    ∀ᶠ p in u, Slippage s eval p r (a + ε) (H p) := by
  classical
  induction F using Finset.strongInductionOn generalizing H ε with
  | _ F ih =>
    by_cases free : ∀ q : Portfolio Φ ℚ, q.support ⊆ F → Spread s eval q 0 → q = 0
    · exact trials.free small free pos
    push Not at free
    obtain ⟨h, sub, flat, ne⟩ := free
    obtain ⟨j, hit⟩ := Finsupp.support_nonempty_iff.mpr ne
    let y (p) := H p j * (h j)⁻¹
    let G (p) := trim (H p) h j
    have inside (p) : (G p).support ⊆ F.erase j :=
      trim_support (small p) sub (Finsupp.mem_support_iff.mp hit)
    have amp : Moderate y := (coeff j).mul (.const _)
    have size (k) : Moderate (fun p => G p k) := by
      simpa only [G, trim, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
        neg_mul, sub_eq_add_neg, y] using (coeff k).sub (amp.mul (.const (h k)))
    have rest := ih _ (erase_ssubset (sub hit)) inside size (half_pos pos)
    have cheap := exactly.scaled flat amp (half_pos pos)
    refine (rest.and cheap).mono fun p pass d dp wide => ?_
    have width : Spread s eval (G p) d := by
      intro w hw v hv
      simp only [G, trim_value, flat_eq flat hw hv, sub_sub_sub_cancel_right]
      exact wide w hw v hv
    have eq : value p (H p) - value r (H p) =
        value p (G p) - value r (G p) - y p * edge r p h := by
      simp only [G, trim_value, y, edge]
      ring
    rw [eq, sub_eq_add_neg (value p (G p) - _)]
    refine (abs_add_le ..).trans ?_
    rw [abs_neg]
    exact (add_le_add (pass.1 d dp width) pass.2).trans
      (by linarith only [mul_pos dp pos])

theorem Test.clear (ok : Test s eval r A a)
    (n : ℕ) (past : Market Φ ℚ) (L : Fin (n + 1) → DayStrategy Φ ℚ)
    (pos : 0 < ε) :
    ∃ p ∈ A, ∀ k, Slippage s eval p r (a + ε)
      ((L k).toPortfolio (Function.update past n p)) := by
  obtain ⟨u, fit, trials, exactly⟩ := ok.filter
  have all : ∀ᶠ p in u, ∀ k ∈ univ, Slippage s eval p r (a + ε)
      ((L k).toPortfolio (Function.update past n p)) := by
    refine (eventually_all_finset univ).mpr fun k _ => ?_
    obtain ⟨_, small, coeff⟩ := book past n (L k)
    exact controls trials exactly small coeff pos
  obtain ⟨p, good, run⟩ := (fit.and all).exists
  exact ⟨p, good, fun k => run k (mem_univ _)⟩

end Scaled
end Panel

end Rati.LogicalInduction.Compact
