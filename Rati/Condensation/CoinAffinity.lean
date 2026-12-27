/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BiasInterior
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Telling apart finitely many interior biases

The overlap of two product laws is bounded by a power of the
single-coin Hellinger affinity. This avoids choosing neighborhoods
or measuring an empirical bias.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial Real Filter Topology
variable {Q : ℤ[X]} {p : ℝ} {n : ℕ}

def affinity (z w : ℂ) : ℝ := √(‖z‖ * ‖w‖) + √(‖1-z‖ * ‖1-w‖)

theorem affinity_pow (z w : ℂ) (n : ℕ) :
    ∑ x : Input n, √(‖mass z x‖ * ‖mass w x‖) = affinity z w ^ n := by
  simp only [mass,norm_prod,← prod_mul_distrib,
    Real.sqrt_prod _ (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun b => √(‖coin z b‖ * ‖coin w b‖))]
  simp [coin,affinity]

theorem affinity_lt {i j : Interior Q} (b : i ≠ j) :
    affinity (point Q i.val) (point Q j.val) < 1 := by
  set z := point Q i.val
  set w := point Q j.val
  have a : ‖z‖ ≠ ‖w‖ := by
    unfold z w
    rw [← i.property.1,← j.property.1,Complex.norm_of_nonneg i.property.2.1.le,
      Complex.norm_of_nonneg j.property.2.1.le]
    intro t
    exact b (Subtype.ext (node_inj Q (i.property.1.symm.trans
      ((congrArg Complex.ofReal t).trans j.property.1))))
  have l : √(‖z‖ * ‖w‖) < (‖z‖ + ‖w‖)/2 :=
    (Real.sqrt_lt (by positivity) (by positivity)).mpr
      (by nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr a)])
  have d : √(‖1-z‖ * ‖1-w‖) ≤ (‖1-z‖ + ‖1-w‖)/2 :=
    Real.sqrt_le_iff.mpr ⟨by positivity,by nlinarith [sq_nonneg (‖1-z‖ - ‖1-w‖)]⟩
  have f : ‖z‖ + ‖1-z‖ = 1 := i.property.gain_eq
  have g : ‖w‖ + ‖1-w‖ = 1 := j.property.gain_eq
  unfold affinity
  linarith

theorem affinity_row (i : Interior Q) :
    Tendsto (fun n : ℕ => ∑ j ∈ univ.erase i,
      affinity (point Q i.val) (point Q j.val) ^ n) atTop (𝓝 0) := by
  have a (j : Interior Q) (l : j ∈ univ.erase i) :
      Tendsto (fun n : ℕ => affinity (point Q i.val) (point Q j.val) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by unfold affinity; positivity)
      (affinity_lt (ne_of_mem_erase l).symm)
  simpa only [sum_const_zero] using tendsto_finsetSum _ a

theorem Bias.selector (h : Bias Q p) (n : ℕ) :
    ∃ f : Input n → Interior Q, ∀ x i,
      ‖mass (point Q (i : Interior Q).val) x‖ ≤ ‖mass (point Q (f x).val) x‖ := by
  let : Nonempty (Interior Q) := ⟨h.center⟩
  choose f _ t using fun x : Input n =>
    univ.exists_max_image (fun i : Interior Q => ‖mass (point Q i.val) x‖) univ_nonempty
  exact ⟨f,fun x i => t x i (mem_univ _)⟩

end Rati.Condensation.Law.Marginal.Consensus
