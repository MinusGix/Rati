/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitRowDraw
import Rati.Condensation.RowOrder

/-!
# Which experiments work at order two?
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Polynomial BitPoly
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ}
    {Q R : ℤ[X]} {n r : ℕ} {q : ℝ}

/-- With unit endpoints, pairs are decided by the value and the
derivative at the bias, one row entry at a time. -/
theorem bit_pair_rows_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n 2 0) ↔
      directPrice μ x K = 0 ∧ ∀ e d, FlatValue Q (σ.p true) (K e d) := by
  constructor
  · rintro ⟨n,b,a⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero b.ne'
    exact ⟨a.zero_direct b (by decide),fun e d =>
      event_flat_value Q (a.row_event u read common e d)⟩
  rintro ⟨v,h⟩
  exact (order_iff_rows (r := 1) u read common).mpr
    ⟨v,flat_rows i z l r (q := fun e => K e) (fun e => (K e).sum_eq_one) h⟩

/-- In particular, an arbitrary law on the extra track has an
arithmetic pair test even when the original bit fails to copy itself. -/
theorem bit_pair_tag_iff {κ : Law D}
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ κ n 2) ↔ ∀ d, FlatValue Q (σ.p true) (κ.p d) := by
  constructor
  · rintro ⟨n,l,a⟩
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
    exact fun d => event_flat_value Q (a.isolated d)
  intro h
  obtain ⟨m,f,g⟩ := flat_rows i z l r (q := fun _ : Unit => κ.p)
    (fun _ => κ.p.sum_eq_one) (fun _ => h) |>.imp (fun _ s => s ())
  exact (supply_order_iff (r := 1)).mpr ⟨m,f,g⟩

end Rati.Condensation.TwoReader.Experiment
