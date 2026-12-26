/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.CommonPart
import Rati.LogicalInduction.Market

/-!
# What would a market have to learn about a reusable concept?

The semantic partition of possible worlds changes under deduction.
Separately, when a moving portfolio expresses a relation between claims,
a trader can enforce a price constraint. The portfolio, the error certificate
and the admissibility of the trader are inputs, not learned by this theorem.
-/

namespace Rati.Condensation.Market

open Rati.LogicalInduction

variable {E I Φ R : Type} {X : I → Type}

/-- A fact common at an earlier stage remains common on the surviving worlds.
Two previously separate cells may disappear, but cannot merge. -/
theorem persists (W : WorldStream E) (obs : (i : I) → E → X i) (A : Finset I)
    {m n : ℕ} (hmn : m ≤ n) :
    Function.FactorsThrough
      (fun w : W.atDay n => part (fun i (v : W.atDay m) => obs i v.val) A
        ⟨w.val, W.anti hmn w.property⟩)
      (part (fun i (w : W.atDay n) => obs i w.val) A) :=
  restrict (fun i (v : W.atDay m) => obs i v.val) A
    (fun w : W.atDay n => ⟨w.val, W.anti hmn w.property⟩)

variable [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Evaluate the same linear combination at prices or at a world. -/
def quote (p : Portfolio Φ R) (v : Φ → R) := p.sum fun φ q => q * v φ

/-- Trade only when the price violates the certified error band by at least ε. -/
noncomputable def test (p : ℕ → Portfolio Φ R) (δ : ℕ → R) (ε : R)
    (P : LogicalInduction.Market Φ R) : Trader Φ R := fun n =>
  if δ n + ε ≤ quote (p n) (P n) then -(p n)
  else if quote (p n) (P n) ≤ -(δ n + ε) then p n else 0

omit [IsStrictOrderedRing R] in
theorem causal (p : ℕ → Portfolio Φ R) (δ : ℕ → R) (ε : R) :
    IsCausal (test p δ ε) := by
  intro P Q n h
  simp only [test, h n le_rfl]

/-- A relation can change with the query each day. It suffices that the trader
is admitted and that the relation holds uniformly at the time of trading. -/
theorem learns_relation [Archimedean R] {W : WorldStream E} {eval : E → Φ → R}
    {P : LogicalInduction.Market Φ R} {traders : Set (Trader Φ R)}
    (li : IsLogicalInductorStream W eval traders P) (survives : W.limit.Nonempty)
    (p : ℕ → Portfolio Φ R) (δ : ℕ → R)
    (valid : ∀ n, ∀ w ∈ W.atDay n, |quote (p n) (eval w)| ≤ δ n)
    {ε : R} (pos : 0 < ε) (allowed : test p δ ε P ∈ traders) :
    ∃ N, ∀ n ≥ N, |quote (p n) (P n)| < δ n + ε := by
  obtain ⟨w, hw⟩ := survives
  by_contra! often
  apply li _ allowed
  apply exploitsStream_of_nonneg_and_inf_gain hw pos
  · intro n v hv
    obtain ⟨low, high⟩ := abs_le.mp (valid n v hv)
    unfold dayProfit test
    split
    · rw [portfolioProfit_neg, portfolioProfit_eq_sub]
      unfold quote at *
      linarith
    · split
      · rw [portfolioProfit_eq_sub]
        unfold quote at *
        linarith
      · simp
  · intro N
    obtain ⟨n, late, big⟩ := often N
    refine ⟨n, late, ?_⟩
    obtain ⟨low, high⟩ := abs_le.mp (valid n w (W.limit_subset n hw))
    unfold dayProfit test
    split
    · rw [portfolioProfit_neg, portfolioProfit_eq_sub]
      unfold quote at *
      linarith
    · split
      · rw [portfolioProfit_eq_sub]
        unfold quote at *
        linarith
      · exact (big.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)).elim

/-- For a residual payoff readable in each view, a single witness in each
component suffices to certify the price relation. Each day's views may differ. -/
theorem learns_from_cells [Archimedean R] {W : WorldStream E} {eval : E → Φ → R}
    {P : LogicalInduction.Market Φ R} {traders : Set (Trader Φ R)}
    (li : IsLogicalInductorStream W eval traders P) (survives : W.limit.Nonempty)
    (p : ℕ → Portfolio Φ R) (δ : ℕ → R)
    (obs : (n : ℕ) → (i : I) → W.atDay n → X i) (A : Finset I)
    (readable : ∀ n, ∀ i ∈ A, Function.FactorsThrough
      (fun w : W.atDay n => quote (p n) (eval w.val)) (obs n i))
    (witness : ∀ n, ∀ w : W.atDay n, ∃ v : W.atDay n,
      Linked (obs n) A w v ∧ |quote (p n) (eval v.val)| ≤ δ n)
    {ε : R} (pos : 0 < ε) (allowed : test p δ ε P ∈ traders) :
    ∃ N, ∀ n ≥ N, |quote (p n) (P n)| < δ n + ε := by
  refine learns_relation li survives p δ ?_ pos allowed
  intro n w hw
  obtain ⟨v, path, bound⟩ := witness n ⟨w, hw⟩
  have eq : quote (p n) (eval w) = quote (p n) (eval v.val) :=
    constant_on_paths (obs n) A (readable n) path
  exact eq.symm ▸ bound

end Rati.Condensation.Market
