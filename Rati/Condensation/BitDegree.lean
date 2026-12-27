/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LineDegree

/-!
# A second copy of a bit with transcendental bias
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E X D : Type} [Fintype E] [Fintype D] {μ : Law E} {σ : Law Bool}
    {x : Bool → E → X} {j : E → Bool} {K : Channel E D ℝ} {n r : ℕ}

/-- Write the bias as the distance along the line from the opposite point mass. -/
theorem bit_line {R : Type} [CommRing R] (φ : R →+* ℝ) (σ : Law Bool) (u : Bool) :
    σ.OnLine φ (!u) (fun w => if w = u then 1 else -1) (σ.p u) := by
  have b : σ.p false + σ.p true = 1 := by simpa [Fintype.sum_bool, add_comm] using σ.p.sum_eq_one
  constructor
  · cases u <;> simp
  intro w
  cases u <;> cases w <;> simp <;> linarith only [b]

theorem bit_inside (σ : Law Bool) (u : Bool) : σ.p u ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨σ.pos u, ?_⟩
  have b := σ.p.sum_eq_one
  rw [Fintype.sum_bool] at b
  cases u <;> linarith only [b, σ.pos false, σ.pos true]

theorem transcendental_bit_iff (l : 0 < n) (i : 2 ≤ r)
    (v : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j)
    {u : Bool} (z : Transcendental ℚ (σ.p u)) :
    ExactCode μ x K n r 0 ↔ ExactCode μ x K 1 1 0 :=
  transcendental_pair_iff l i v read common (bit_line _ σ u) z

theorem Supplies.isolated {κ : Law D} (h : Supplies μ κ (n + 1) (r + 1)) (d : D) :
    μ.IsolatedEvent n r (κ.p d) := by
  obtain ⟨y, a⟩ := h
  obtain ⟨w⟩ := μ.nonempty
  apply (Tuples.isolated (j := Prod.fst) (t := Prod.snd) (d := y) a (x := w) (y := d))
  change (μ.prod κ).mass id (w, d) = _
  rw [Law.push_id, Law.prod_apply, μ.prod_fst κ, mul_comm]

theorem copy_degree (h : ExactCode σ (fun _ => id) (withTag σ id σ) n r 0)
    (l : 0 < n) (i : 2 ≤ r) (u : Bool) :
    IsAlgebraic ℚ (σ.p u) ∧ (r - 1) * (minpoly ℚ (σ.p u)).natDegree + 2 ≤ n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero l.ne'
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  have a := ((tag_iff.mp h).isolated u).degree
    (bit_line (algebraMap ℚ ℝ) σ u) (bit_inside σ u) (by omega)
  exact ⟨a.1, by simpa only [Nat.succ_sub_one] using Nat.succ_le_succ a.2⟩

theorem transcendental_copy_iff {u : Bool} (p : Transcendental ℚ (σ.p u)) (l : 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n r 0 ↔ r ≤ 1 :=
  ⟨fun h => le_of_not_gt fun i => p (copy_degree h (by omega) i u).1,
    fun h => (tag_iff.mpr (Supplies.one σ l)).mono le_rfl h⟩

end Rati.Condensation.TwoReader.Experiment
