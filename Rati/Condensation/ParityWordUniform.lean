/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityWordTransition

/-!
# Uniform convergence for every choice of finite private masks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Silence
open Real Set TwoReader Masks Rati.Learning

open Weak Filter Topology

private theorem dyadic {k : ℕ} {m : ℝ} (hk : 0 < k) (hm : 0 < m) (le : m ≤ wordMass k) :
    ∃ j ≥ k, wordMass (j+1) < m ∧ radius k m ≤ 2 * width j := by
  obtain ⟨j,l,u⟩ := exists_nat_pow_near_of_lt_one hm (le.trans (mass_range hk).2.le)
    (by norm_num : (0:ℝ) < 1/2) (by norm_num)
  change wordMass (j+1) < m at l
  change m ≤ wordMass j at u
  have b : k ≤ j := by
    by_contra! lt
    exact l.not_ge (le.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) lt))
  refine ⟨j,b,l,?_⟩
  have p := hk.trans_le b
  have a : wordMass j ≤ (2:ℝ)⁻¹ := (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) p).trans_eq (by norm_num)
  have h := binEntropy_strictMonoOn.monotoneOn ⟨hm.le,u.trans a⟩ ⟨(mass_range p).1.le,a⟩ u
  have t := binEntropy_pos hm (le.trans_lt (mass_range hk).2)
  have r : slack k m ≤ slack j (wordMass j) := by
    have z := sqrt_le_sqrt (mul_le_mul
      (mul_le_mul_of_nonneg_left (show (k:ℝ) ≤ j by exact_mod_cast b)
        (show (0:ℝ) ≤ 2 by norm_num)) h t.le (by positivity))
    unfold slack
    dsimp
    linarith only [sqrt_le_sqrt z,z,h]
  have q : 0 ≤ slack k m := by unfold slack; dsimp; positivity
  have log_le := log_le_log (mass_range (Nat.succ_pos j)).1 l.le
  rw [log_mass,Nat.cast_succ] at log_le
  have v : 1-log m ≤ 2*(j*log 2 + 1) := by
    linarith only [log_le,ln_two.2,mul_nonneg (Nat.cast_nonneg j)
      (by linarith only [ln_two.1] : 0 ≤ log 2)]
  have g := mul_le_mul v r q (show 0 ≤ 2*(j*log 2+1) by
    have : 0 < log 2 := by linarith only [ln_two.1]
    positivity)
  unfold radius width
  linarith only [g,u,hm]

/-- The error after multiplying by *any* fixed power of the length
goes to zero uniformly over the private masks. The cutoff also
applies at fixed length when the smallest mask atom tends to zero. -/
theorem radius_uniform (d : ℕ) {ε : ℝ} (he : 0 < ε) :
    ∃ N : ℕ, ∀ k : ℕ, 0 < k → ∀ m : ℝ, 0 < m → m ≤ wordMass k →
      m ≤ wordMass N → (k:ℝ)^d * radius k m < ε := by
  obtain ⟨N,h⟩ := eventually_atTop.mp ((width_rapid d).eventually
    (gt_mem_nhds (half_pos he)))
  refine ⟨N,?_⟩
  intro k hk m hm le low
  obtain ⟨j,b,l,t⟩ := dyadic hk hm le
  have v : N ≤ j := by
    by_contra! lt
    exact l.not_ge (low.trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) lt))
  have r : 0 ≤ width j := by
    have p := mass_range (hk.trans_le b)
    have pos := binEntropy_pos p.1 p.2
    have g : 0 < log 2 := by linarith only [ln_two.1]
    have z := p.1
    unfold width slack
    dsimp
    positivity
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left t (pow_nonneg (Nat.cast_nonneg k) d))
  have q : (j:ℝ)^d * width j < ε/2 := h j v
  linarith only [q,mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (Nat.cast_nonneg k) (show (k:ℝ) ≤ j by exact_mod_cast b) d) r]

end Rati.Condensation.NoisyParity.Words.Silence
