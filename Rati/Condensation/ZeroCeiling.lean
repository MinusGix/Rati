/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FreeOrders

/-!
# A single high-order test suffices on rational tables
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Allocation
variable {E F J X D Y : Type} [Fintype E] [Fintype F] [Fintype J] [Fintype D]
    {μ : Law E} {ν : Law F} {σ : Law J}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {j : E → J} {K : Channel E D ℝ} {y : Bool → F → Y}
    {N Q b : ℕ} {W : J → ℕ} {a : J}

theorem ExactCode.row_bound (h : ExactCode μ x K n r 0) (l : 0 < n) (i : 1 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (m : ∀ y, (W y : ℝ) = N * σ.p y)
    (o : Nat.Coprime b (W a)) (v : ∀ y, y ≠ a → b ∣ W y)
    {e : E} {d : D} {k : ℕ} (t : 0 < k) (w : k < Q) (p : (k : ℝ) = Q * K e d) :
    b^r < Q := by
  have g := (direct_zero_iff.mp (direct_shared read common)).2.symm.trans
    (direct_zero_iff.mp (h.zero_direct l i)).2
  obtain ⟨U,_,τ,f,rfl⟩ := shared_rule μ j g
  have z := (labelMap_iff (μ.prod_fst τ) u g read common
    (fun _ _ _ e => e) le_rfl).mp (exact_on_id.mpr h)
  apply z.order_bound (x := j e) (y := d) l m o v t w
  change (Q : ℝ) * (μ.prod τ).mass (fun w => (j w.1,f (j w.1,w.2))) (j e,d) =
    (k : ℝ) * (μ.prod τ).mass (j ∘ Prod.fst) (j e)
  rw [shared_rule_joint u,(μ.prod_fst τ).mass,u,p,shared_rule_row]
  ring

private theorem whole_row {p : ProbDist D ℝ} (l : 0 < Q)
    (s : HasDenominator Q p) (w : ∀ d (k : ℕ), 0 < k → k < Q → (k : ℝ) = Q * p d → False) :
    HasDenominator 1 p := by
  intro d
  obtain ⟨k,e⟩ := s d
  have t : k ≤ Q := by
    rw [← Nat.cast_le (α := ℝ),e]
    exact mul_le_of_le_one_right (by positivity) (p.le_one _)
  have v : k = 0 ∨ k = Q := by
    by_contra! a
    exact w d k (by omega) (by omega) e
  have h : (Q : ℝ) ≠ 0 := by positivity
  rcases v with rfl|rfl
  · refine ⟨0,?_⟩
    rw [Nat.cast_zero] at e
    simp [(mul_eq_zero.mp e.symm).resolve_left h]
  refine ⟨1,?_⟩
  have y : p d = 1 := mul_left_cancel₀ h (by rw [← e,mul_one])
  simp [y]

/-- One zero-cost test of order at least log base two of the
row denominator forces a positive fraction. -/
theorem ExactCode.zero_fraction (h : ExactCode μ x K n r 0) (l : 0 < n) (i : 1 ≤ r)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    (m : ∀ y, (W y : ℝ) = N * σ.p y) (c : Primitive W) (s : 0 < N)
    (q : ∀ e, HasDenominator Q (K e)) (t : 0 < Q) (w : Q ≤ 2 ^ r) :
    FreeFraction (ExactCode μ x K) := by
  classical
  by_cases z : TwoWeights W
  · apply (two_weights_one_iff u read common m s z).mpr
    cases n with
    | zero => omega
    | succ n => exact ⟨n,h.mono le_rfl i⟩
  obtain ⟨b,a,p,y,v⟩ := exceptional_weight c z
  refine (rational_fraction_iff u read common m s c).mpr ⟨h.zero_direct l i,0,fun e => ?_⟩
  rw [pow_zero]
  exact whole_row t (q e) fun d k A B H =>
    (h.row_bound l i u read common m (p.coprime_iff_not_dvd.mpr y) v A B H).not_ge
      (w.trans (Nat.pow_le_pow_left p.two_le _))

end Rati.Condensation.TwoReader.Experiment
