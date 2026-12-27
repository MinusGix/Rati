/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.GridCoins
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Rounding real parts on a common grid
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Filter Topology

def snap (N : ℕ) (z : ℂ) : ℂ := ↑((⌊(N:ℝ) * z.re⌋ : ℝ) / N)

variable {N : ℕ}

theorem snap_grid (a : 0 < N) (z : ℂ) : Mesh N (snap N z) := by
  refine ⟨⌊(N:ℝ)*z.re⌋,?_⟩
  rw [snap,Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_intCast,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr a.ne')]

theorem snap_error (a : 0 < N) (z : ℂ) : ‖snap N z - (z.re : ℂ)‖ ≤ (N : ℝ)⁻¹ := by
  have c : 0 < (N : ℝ) := by exact_mod_cast a
  rw [snap,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr ((div_le_iff₀' c).mpr (Int.floor_le _))),
    ← one_div,sub_le_iff_le_add,← add_div,le_div_iff₀' c,add_comm]
  exact (Int.lt_floor_add_one _).le

theorem snap_tendsto (h : 1 < N) {z : ℂ} (l : (z.re : ℂ) = z) :
    Tendsto (fun b : ℕ => snap (N^b) z) atTop (𝓝 z) := by
  refine Metric.tendsto_nhds.mpr fun ε a => ?_
  have g := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (N:ℝ)⁻¹)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast h))).eventually (gt_mem_nhds a)
  filter_upwards [g] with b w
  rw [dist_eq_norm]
  have c := snap_error (pow_pos (Nat.zero_lt_of_lt h) b) z
  rw [l,Nat.cast_pow,← inv_pow] at c
  exact c.trans_lt w

end Rati.Condensation.Law.Marginal.Consensus
