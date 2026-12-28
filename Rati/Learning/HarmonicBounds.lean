/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Rati.Learning.GaussianSeries

/-! # A two-sided harmonic approximation to the Euler–Mascheroni constant

Correcting H_n - log n through the quadratic term gives an upper bound.
Subtracting 1/(120 n⁴) then gives a lower bound. The proof uses the sign of
the derivative of a single increment as a function of 1/n.
-/

noncomputable section
namespace Rati.Learning.HarmonicBounds
open Real Filter Set
open scoped Topology

private def correction (c x : ℝ) := x / 2 - x ^ 2 / 12 + c * x ^ 4

private def increment (c x : ℝ) :=
  log (1 + x) - x / (1 + x) - correction c x + correction c (x / (1 + x))

private theorem correction_deriv (c x : ℝ) :
    HasDerivAt (correction c) (1 / 2 - x / 6 + 4 * c * x ^ 3) x := by
  have h := hasDerivAt_id' x
  convert ((h.div_const 2).sub ((h.pow 2).div_const 12)).add
    ((h.pow 4).const_mul c) using 1
  · rfl
  norm_num
  ring

private theorem increment_deriv (c x : ℝ) (hx : 0 ≤ x) :
    HasDerivAt (increment c) (x ^ 4 / (6 * (1 + x) ^ 3) -
      4 * c * x ^ 4 * (x ^ 4 + 5 * x ^ 3 + 10 * x ^ 2 + 10 * x + 5) / (1 + x) ^ 5) x := by
  have hp : 0 < 1 + x := by positivity
  have ht := (hasDerivAt_id' x).const_add 1
  have hd := (hasDerivAt_id' x).div ht hp.ne'
  convert (((ht.log hp.ne').sub hd).sub (correction_deriv c x)).add
    ((correction_deriv c _).comp x hd) using 1
  · rfl
  simp only [Pi.div_apply]
  field_simp
  ring

private theorem increment_lower (x : ℝ) (hx : 0 ≤ x) : 0 ≤ increment 0 x := by
  refine GaussianSeries.nonneg_of_deriv (by norm_num [increment, correction]) ?_ hx
  intro y hy
  refine ⟨_, increment_deriv 0 y hy, ?_⟩
  rw [mul_zero, zero_mul, zero_mul, zero_div, sub_zero]
  positivity

private theorem increment_upper (x : ℝ) (hx : 0 ≤ x) : increment (1 / 120) x ≤ 0 := by
  apply neg_nonneg.mp
  refine GaussianSeries.nonneg_of_deriv (F := fun t => -increment (1 / 120) t)
    (by norm_num [increment, correction]) ?_ hx
  intro y hy
  refine ⟨y ^ 6 * (y ^ 2 + 5 * y + 5) / (30 * (1 + y) ^ 5), ?_, by positivity⟩
  convert (increment_deriv (1 / 120) y hy).neg using 1
  field_simp
  ring

private def corrected (c : ℝ) (n : ℕ) : ℝ :=
  harmonic n - log n - correction c (n : ℝ)⁻¹

private theorem forward (c : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    corrected c n - corrected c (n + 1) = increment c (n : ℝ)⁻¹ := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
  have he : (n : ℝ)⁻¹ / (1 + (n : ℝ)⁻¹) = ((n : ℝ) + 1)⁻¹ := by field_simp
  have hh : 1 + (n : ℝ)⁻¹ = ((n : ℝ) + 1) / (n : ℝ) := by field_simp
  unfold corrected increment
  rw [harmonic_succ, he, hh, log_div (by positivity) hp.ne']
  push_cast
  ring

private theorem limit_corrected (c : ℝ) :
    Tendsto (corrected c) atTop (𝓝 eulerMascheroniConstant) := by
  have h : Continuous (correction c) := by unfold correction; fun_prop
  have ht : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  unfold corrected
  simpa [correction, Function.comp_def] using
    tendsto_harmonic_sub_log.sub ((h.tendsto 0).comp ht)

def approx (n : ℕ) : ℝ :=
  harmonic n - log n - (1 / (2 * n) - 1 / (12 * (n : ℝ) ^ 2))

theorem bounds {n : ℕ} (hn : 1 ≤ n) :
    eulerMascheroniConstant ∈ Icc (approx n - 1 / (120 * (n : ℝ) ^ 4)) (approx n) := by
  have hp : 0 < (n : ℝ) := by exact_mod_cast Nat.lt_of_succ_le hn
  have ha : AntitoneOn (corrected 0) (Ici 1) := by
    apply antitoneOn_nat_Ici_of_succ_le
    intro k hk
    rw [← sub_nonneg, forward _ hk]
    exact increment_lower _ (by positivity)
  have hm : MonotoneOn (corrected (1 / 120)) (Ici 1) := by
    apply monotoneOn_nat_Ici_of_le_succ
    intro k hk
    rw [← sub_nonpos, forward _ hk]
    exact increment_upper _ (by positivity)
  have hu := le_of_tendsto (limit_corrected 0) <| (eventually_ge_atTop n).mono
    fun _ h => ha hn (hn.trans h) h
  have hl := ge_of_tendsto (limit_corrected (1 / 120)) <| (eventually_ge_atTop n).mono
    fun _ h => hm hn (hn.trans h) h
  refine ⟨le_trans (le_of_eq ?_) hl, le_trans hu (le_of_eq ?_)⟩ <;>
    unfold approx corrected correction <;> field_simp <;> ring

theorem euler_bounds :
    eulerMascheroniConstant ∈ Ioo (0.57721566 : ℝ) 0.57721580 := by
  have h := bounds (n := 16) (by decide)
  have he : approx 16 = 2436559 / 720720 - 4 * log 2 -
      (1 / 32 - 1 / 3072) := by
    unfold approx
    have hh : (harmonic 16 : ℝ) = 2436559 / 720720 := by norm_num
    have hh' : log 16 = 4 * log 2 := by
      convert log_pow 2 4 using 1
      norm_num
    rw [hh]
    norm_num [hh']
  rw [he] at h
  norm_num only [mem_Icc, Nat.cast_ofNat] at h
  constructor
  · linarith only [h.1, log_two_lt_d9]
  · linarith only [h.2, log_two_gt_d9]

end Rati.Learning.HarmonicBounds
