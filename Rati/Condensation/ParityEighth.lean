/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDisclosure
import Rati.Condensation.ParityEstimates

/-!
# A fixed counterexample on both sides of the noisy-parity crossover

One of eight equally likely mask values suffices throughout [0.17, 0.18].
We bound the endpoint entropies in bits by comparing rational powers.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real

section Endpoints
set_option exponentiation.threshold 500
set_option maxRecDepth 4000

private theorem low_entropy : 197 * log 2 < 300 * binEntropy 0.17 := by
  have h := log_neg (by positivity)
    (show (2 : ℝ) ^ 197 * (17 / 100) ^ 51 * (83 / 100) ^ 249 < 1 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem high_entropy : 400 * binEntropy 0.18 < 273 * log 2 := by
  have h := log_pos
    (show 1 < (2 : ℝ) ^ 273 * (9 / 50) ^ 72 * (41 / 50) ^ 328 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem flag_entropy : log 2 < 3 * binEntropy (1 / 16) := by
  have h := log_neg (by positivity)
    (show (2 : ℝ) ^ 16 * (1 / 16) ^ 3 * (15 / 16) ^ 45 < 1 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem high_side : 400 * side 0.18 (1 / 8) < 127 * log 2 := by
  have h := log_pos (show 1 < (2 : ℝ) ^ 254 * (9 / 400) ^ 9 * (391 / 400) ^ 391 *
    (41 / 400) ^ 41 * (359 / 400) ^ 359 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [side, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

end Endpoints

variable (n : Noise)

/-- The same gate beats both h(p)/2 and log(2)-h(p) across the switch. -/
theorem eighth_cost_lt (lo : 0.17 ≤ n.p) (hi : n.p ≤ 0.18) :
    cost n.p (1 / 8) < n.target := by
  have mono := binEntropy_strictMonoOn.monotoneOn
  have mem : n.p ∈ Set.Icc (0 : ℝ) 2⁻¹ := ⟨n.pos.le, by linarith⟩
  have lower := mono (by norm_num) mem lo
  have upper := mono mem (by norm_num) hi
  have inc : side n.p (1 / 8) ≤ side 0.18 (1 / 8) := by
    have h := Converse.concentrate strictConcave_binEntropy.concaveOn
      (a := n.p * (1 / 8)) (b := (1 - n.p) * (1 / 8))
      (x := 0.18 * (1 / 8)) (y := (1 - 0.18) * (1 / 8))
      (by linarith) (by linarith) (by linarith) (by linarith) (by ring)
    exact div_le_div_of_nonneg_right h (by norm_num)
  have strict := side_lt n (q := 1 / 8) (by norm_num) (by norm_num)
  have pos := log_pos (by norm_num : (1 : ℝ) < 2)
  rw [cost, Noise.target, max_lt_iff, lt_min_iff, lt_min_iff]
  rw [show (1 : ℝ) / 8 / 2 = 1 / 16 by norm_num] at strict ⊢
  exact ⟨⟨by linarith [low_entropy, high_side], by linarith [high_side, high_entropy]⟩,
    ⟨by linarith [low_entropy, high_side, flag_entropy], by linarith⟩⟩

/-- The masks can be iid uniform, with just three fair bits apiece. -/
theorem uniform_eight (lo : 0.17 ≤ n.p) (hi : n.p ≤ 0.18) :
    Improves n (uniform (Fin 8)) (uniform (Fin 8)) (mark 0) := by
  rw [improves_iff, mark_mass]
  simpa [uniform, one_div] using eighth_cost_lt n lo hi

/-- Varying only the weights on the two binary masks already suffices
at every flip rate from 0.17 up to the independent limit. -/
theorem exists_binary (lo : 0.17 ≤ n.p) : ∃ m : Law Bool, Improves n m m id := by
  rcases le_total n.p 0.18 with hi | high
  · let m := coin (1 / 8) (by norm_num) (by norm_num)
    refine ⟨m, (improves_iff n m m id).mpr ?_⟩
    rw [m.push_id]
    exact eighth_cost_lt n lo hi
  · apply binary_improvement
    have le := binEntropy_strictMonoOn.monotoneOn (by norm_num)
      ⟨n.pos.le, by linarith [n.small]⟩ high
    linarith [Converse.entropy_cut]

end Rati.Condensation.NoisyParity.Masks
