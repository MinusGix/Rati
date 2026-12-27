/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SquareSix
import Rati.Condensation.RepeatOrders
import Rati.Condensation.BitDegree

/-!
# An irrational shared bit with unbounded free copying order
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Marginal Quadratic
variable {σ : Law Bool} {n d : ℕ}

/-- On seven by seven positions, use each of the other six
points on the assigned line as one input to the finite rule. -/
theorem square_pair (p : σ.p true ^ 2 = 1 / 2) :
    ExactCode σ (fun _ => id) (withTag σ id σ) 49 2 0 := by
  obtain ⟨b⟩ := Arrangement.prime (m := 6) (n := 49) (p := 7)
    (by decide) (by decide) (by decide)
  exact tag_iff.mpr ⟨_, (square_six p).spread b⟩

theorem square_copy (p : σ.p true ^ 2 = 1 / 2) (l : (2 * (6 ^ d + 1)) ^ 2 ≤ n) :
    ExactCode σ (fun _ => id) (withTag σ id σ) n (2 ^ d) 0 :=
  tag_iff.mpr (copy_supply (square_six p) d l)

theorem square_orders (p : σ.p true ^ 2 = 1 / 2) :
    FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) :=
  copy_orders_iff.mpr ⟨49, by decide, tag_iff.mp (square_pair p)⟩

theorem square_irrational (p : σ.p true ^ 2 = 1 / 2) : Irrational (σ.p true) := by
  have s : √2 = 2 * σ.p true := by
    nlinarith only [sq_sqrt (by norm_num : (0:ℝ) ≤ 2), sqrt_nonneg 2, σ.pos true, p]
  rintro ⟨x, h⟩
  exact irrational_sqrt_two ⟨2*x, by rw [s, Rat.cast_mul, h]; norm_num⟩

theorem irrational_orders :
    ∃ σ : Law Bool, Irrational (σ.p true) ∧
      FreeOrders (ExactCode σ (fun _ => id) (withTag σ id σ)) := by
  let q : ℝ := √(1 / 2)
  have a : q ^ 2 = 1 / 2 := sq_sqrt (by norm_num)
  have l : q ∈ Ioo (0 : ℝ) 1 := ⟨by unfold q; positivity, by nlinarith only [a]⟩
  have e : (toss q l).p true ^ 2 = 1 / 2 := a
  exact ⟨_, square_irrational e, square_orders e⟩

end Rati.Condensation.TwoReader.Experiment
