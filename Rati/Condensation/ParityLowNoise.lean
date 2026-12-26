/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityConcentration
import Rati.Condensation.ParityMaskBound

/-!
# The unrestricted noisy-parity minimum survives at low noise

If the flip entropy is at most half a bit, every finite independent pair
of private masks has the same minimum. A putative improvement needs both
a very common label and a large gain from its exceptional set.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real TwoReader

variable {n : Noise}

private theorem ninth (small : binEntropy n.p ≤ log 2 / 2) : n.p < 1 / 9 := by
  have h := log_neg (by positivity)
    (show (2 : ℝ) ^ 9 * (1 / 9) ^ 2 * (8 / 9) ^ 16 < 1 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  have high : log 2 / 2 < binEntropy (1 / 9) := by
    norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
    linarith
  by_contra! lt
  exact (high.trans_le (binEntropy_strictMonoOn.monotoneOn
    (by norm_num) ⟨n.pos.le, by linarith [n.small]⟩ lt)).not_ge small

set_option maxRecDepth 2000 in
/-- The half-bit regime includes the whole interval up to 0.11. -/
theorem low_of_le (lo : n.p ≤ 0.11) : binEntropy n.p ≤ log 2 / 2 := by
  have h := log_pos
    (show 1 < (2 : ℝ) ^ 50 * (11 / 100) ^ 11 * (89 / 100) ^ 89 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  apply (binEntropy_strictMonoOn.monotoneOn ⟨n.pos.le, by linarith [n.small]⟩
    (by norm_num) lo).trans
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem third : 7 * log 2 / 8 ≤ binEntropy (1 / 3) := by
  have h := log_neg (by positivity)
    (show (2 : ℝ) ^ 21 * (1 / 3) ^ 8 * (2 / 3) ^ 16 < 1 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem two_ninths : 3 * log 2 / 4 ≤ binEntropy (2 / 9) := by
  have h := log_neg (by positivity)
    (show (2 : ℝ) ^ 27 * (2 / 9) ^ 8 * (7 / 9) ^ 28 < 1 by norm_num)
  simp (disch := positivity) only [log_mul, log_pow] at h
  norm_num [binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog] at h ⊢
  linarith

private theorem middle (small : binEntropy n.p ≤ log 2 / 2) {t : ℝ}
    (lo : 2 / 9 ≤ t) (hi : t ≤ 1 / 3) :
    binEntropy n.p + (9 / 4) * (log 2 - binEntropy n.p) * t ≤ binEntropy t := by
  have a : 0 ≤ 3 - 9 * t := by linarith
  have b : 0 ≤ 9 * t - 2 := by linarith
  have mix := strictConcave_binEntropy.concaveOn.2
    (show (2 / 9 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    (show (1 / 3 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num) a b (by ring)
  simp only [smul_eq_mul] at mix
  rw [show (3 - 9 * t) * (2 / 9) + (9 * t - 2) * (1 / 3) = t by ring] at mix
  have gap := mul_nonneg (sub_nonneg.mpr small) (show 0 ≤ 1 - 9 / 4 * t by linarith)
  linarith only [gap, mix, mul_le_mul_of_nonneg_left two_ninths a,
    mul_le_mul_of_nonneg_left third b]

variable {E S U V : Type} [Fintype E] [Fintype U] [Fintype V]
  {ρ : Law E} {μ : Law U} {ν : Law V} {proj : E → World U V}

/-- A frequent label cannot tie at low noise, even when the two singleton
costs use the entire entropy budget. -/
theorem gain_of_frequent (push : ρ.Push (law n μ ν) proj) (s : E → S)
    (small : binEntropy n.p ≤ log 2 / 2)
    (cheap : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) ≤ binEntropy n.p)
    {e : E} (common : -log (ρ.mass s (s e)) ≤ binEntropy n.p) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) < (log 2 - binEntropy n.p) / 2 := by
  classical
  let t := 1 - ρ.mass s (s e)
  have hi : t ≤ 1 / 3 := by
    have h := log_neg (by positivity) (show (2 : ℝ) * (2 / 3) ^ 2 < 1 by norm_num)
    simp (disch := positivity) only [log_mul, log_pow] at h
    have le : log (2 / 3) ≤ log (ρ.mass s (s e)) := by norm_num at h; linarith
    unfold t
    linarith [(log_le_log_iff (by norm_num) (ρ.mass_pos s e)).mp le]
  have nonneg : 0 ≤ t := by
    apply sub_nonneg.mpr
    rw [← ρ.p.sum_eq_one]
    exact Finset.sum_le_sum fun w _ => by split <;> simp [ρ.p.nonneg]
  have I : 0 < log 2 - binEntropy n.p :=
    sub_pos.mpr (binEntropy_lt_log_two.mpr (by linarith [n.small]))
  have price : 2 * (log 2 - binEntropy n.p) / (1 - n.p) <
      9 / 4 * (log 2 - binEntropy n.p) := by
    apply (div_lt_iff₀ (by linarith [n.small] : 0 < 1 - n.p)).mpr
    linarith only [mul_lt_mul_of_pos_right (ninth small) I]
  have cap := (gain_away push s (s e)).trans (mul_le_mul_of_nonneg_right price.le nonneg)
  have lo : t < 2 / 9 := by
    by_contra! ht
    have event : binEntropy t ≤ ρ.H s := by
      let common := fun w => decide (s w = s e)
      have prob : ρ.mass common true = ρ.mass s (s e) := by simp [Law.mass, common]
      have read : Function.FactorsThrough common s := by
        intro u v eq
        simp [common, eq]
      simpa [Law.H_binary, prob, t, binEntropy_one_sub] using ρ.H_mono read
    have strict := (gain_away push s (s e)).trans_lt
      (mul_lt_mul_of_pos_right price (by linarith only [ht] : 0 < t))
    unfold gain at strict
    linarith only [middle small ht hi, strict, event, cheap]
  exact cap.trans_lt (by linarith only [mul_lt_mul_of_pos_left lo I])

/-- At low noise, paying less than h(p) in total on the two singletons
forces the gain over a constant to be less than half the report information. -/
theorem small_gain (push : ρ.Push (law n μ ν) proj) (s : E → S)
    (small : binEntropy n.p ≤ log 2 / 2)
    (cheap : ρ.given s (obs false ∘ proj) + ρ.given s (obs true ∘ proj) < binEntropy n.p) :
    gain ρ s (obs false ∘ proj) (obs true ∘ proj) < (log 2 - binEntropy n.p) / 2 := by
  obtain ⟨_,h⟩ := common_label push s cheap
  exact gain_of_frequent push s small cheap.le h.le

variable {Y : Finset Bool → Type} {a : (B : Finset Bool) → E → Y B}

theorem low_noise_lower (push : ρ.Push (law n μ ν) proj)
    (dec : Decodes (fun i => obs i ∘ proj) a) (small : binEntropy n.p ≤ log 2 / 2) :
    binEntropy n.p / 2 ≤ worst ρ (fun i => obs i ∘ proj) a := by
  by_contra! cheap
  have h := (lower ρ dec).trans_lt cheap
  rw [objective, info_reports push, max_lt_iff, max_lt_iff] at h
  have cap := small_gain push (a Finset.univ) small (by linarith only [h.1.1, h.1.2])
  unfold gain at cap
  linarith only [cap, small, h.2]

/-- Across all finite extensions, with any independent finite masks,
the unweighted minimax value is h(p)/2 throughout the half-bit regime. -/
theorem low_noise_minimum (n : Noise) (μ : Law U) (ν : Law V)
    (small : binEntropy n.p ≤ log 2 / 2) :
    IsLeast {r : ℝ | ∃ (E : Type) (_ : Fintype E) (ρ : Law E) (proj : E → World U V)
        (Y : Finset Bool → Type) (a : (B : Finset Bool) → E → Y B),
      ρ.Push (law n μ ν) proj ∧ Decodes (fun i => obs i ∘ proj) a ∧
        worst ρ (fun i => obs i ∘ proj) a = r} (binEntropy n.p / 2) := by
  constructor
  · obtain ⟨s, _, dec, eq⟩ := attainable n μ ν
    have pos := binEntropy_pos n.pos (by linarith [n.small])
    rw [Noise.target, min_eq_left (by linarith)] at eq
    exact ⟨World U V, inferInstance, law n μ ν, id, _, raw obs s, (law n μ ν).push_id, dec, eq⟩
  · rintro _ ⟨E, inst, ρ, proj, Y, a, push, dec, rfl⟩
    exact low_noise_lower push dec small

end Rati.Condensation.NoisyParity.Masks
