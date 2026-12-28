/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SpectrumWords
import Rati.Condensation.RootDamping

/-!
# Small corrections on the nonphysical profiles

Normalize the phase of a word mass by total variation. The
expectation is exactly one and the maximum norm decays off the
physical profiles.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Filter Topology
namespace Spectrum
variable {D K : Type} [Fintype D] {κ : Law D} (P : Spectrum κ K)

def damp (k : K) {n : ℕ} (x : Fin n → D) := phase (P.mass k x) / (P.gain k : ℂ) ^ n

theorem gain_pos (k : K) : 0 < P.gain k := zero_lt_one.trans_le (P.gain_ge k)

theorem mass_norm (k : K) (n : ℕ) : ∑ x : Fin n → D, ‖P.mass k x‖ = P.gain k ^ n := by
  simp only [mass,norm_prod]
  rw [← Fintype.prod_sum (fun _ : Fin n => fun d => ‖P.q k d‖)]
  simp [gain]

theorem damp_avg (k : K) (n : ℕ) : P.avg k (P.damp k (n := n)) = 1 := by
  simp only [avg,damp,← mul_div_assoc,phase_mul,← sum_div,← Complex.ofReal_sum,mass_norm,
    Complex.ofReal_pow]
  exact div_self (pow_ne_zero _ (by exact_mod_cast (P.gain_pos k).ne'))

theorem damp_norm (k : K) {n : ℕ} (x : Fin n → D) : ‖P.damp k x‖ ≤ (P.gain k)⁻¹ ^ n := by
  rw [damp,norm_div,norm_pow,Complex.norm_of_nonneg (P.gain_pos k).le,inv_pow,← one_div]
  exact div_le_div_of_nonneg_right (phase_norm _) (pow_nonneg (P.gain_pos k).le _)

theorem damp_small {k : K} (l : 1 < P.gain k) (c : ℂ) {ε : ℝ} (u : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ x : Fin n → D, ‖P.damp k x * c‖ < ε := by
  have d := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (inv_nonneg.mpr (P.gain_pos k).le) (inv_lt_one_of_one_lt₀ l)).mul_const ‖c‖
  rw [zero_mul] at d
  filter_upwards [d.eventually (gt_mem_nhds u)] with n g x
  rw [norm_mul]
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (P.damp_norm k x) (norm_nonneg _)) g

end Spectrum

end Rati.Condensation.Law.Marginal.Arithmetic
