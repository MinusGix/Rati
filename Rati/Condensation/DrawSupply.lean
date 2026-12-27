/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.JointDraws
import Rati.Condensation.SharedTags

/-!
# Recover an isolated draw from simultaneous supply
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal
variable {E D : Type} [Fintype E] [Fintype D]
    {μ : Law E} {κ : Law D} {n m k r : ℕ}

theorem head_draw {d : (Fin (m + 1) → E) → Fin (m + 1) → D}
    (a : Tuples (μ.iid (m + 1)) (fun w i => (w i, d w i)) (μ.prod κ) id (r + 1)) (x : E) :
    IsolatedDraw μ κ r (fun w => d (prepend E m (w, x)) 0) := by
  intro y
  apply (Tuples.centered_head (j := Prod.fst) (t := Prod.snd) (d := d) a (x := x) (y := y))
  change (μ.prod κ).mass id (x, y) = _
  rw [Law.push_id, Law.prod_apply, μ.prod_fst κ, mul_comm]

/-- From a simultaneous supply, keep one output with its
own input fixed. The same draw realizes every label. -/
theorem Supplies.draw (u : Supplies μ κ (m + 1) (r + 1)) :
    ∃ f : (Fin m → E) → D, IsolatedDraw μ κ r f := by
  obtain ⟨d, a⟩ := u
  obtain ⟨x⟩ := μ.nonempty
  exact ⟨_,head_draw a x⟩

end Rati.Condensation.TwoReader.Experiment
