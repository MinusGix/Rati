/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FilterStep
import Rati.Condensation.RadicalRows

/-!
# Simultaneous power estimates for iterated square roots of a half
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal

/-- All powers through t have dyadic estimators on one block of
linear length. Each estimator has exact mean on every face obtained
by fixing up to t inputs, and pointwise error at most 2^(-t). -/
theorem radical_grid {a : ℕ} {σ : Law Bool} (e : σ.p true ^ (2 ^ a) = 1 / 2) :
    PowerGrid σ (σ.p true) := by
  induction a generalizing σ with
  | zero =>
    rw [pow_zero,pow_one] at e
    rw [e]
    exact PowerGrid.half σ
  | succ a ih =>
    obtain ⟨τ,f,h,b⟩ := power_draw σ (b := 2) (by decide)
    have v : τ.p true ^ (2 ^ a) = 1 / 2 := by
      rw [b,← pow_mul,← pow_succ']
      exact e
    have g := (ih v).from_draw h
    rw [b] at g
    let d := 2 ^ a - 1
    have k : 2 ^ (a + 1) = (2*d+1) + 1 := by
      have z : 0 < 2 ^ a := by positivity
      rw [pow_succ]
      unfold d
      omega
    apply PowerGrid.square_root (d := 2*d+1) ⟨d,rfl⟩ _ g
    rw [← pow_succ,← k,e]

end Rati.Condensation.TwoReader.Experiment
