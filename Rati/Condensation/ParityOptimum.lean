/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityTie

/-! # Attainability and randomized improvements

The unrestricted converse for the masked table is in docs/NOISY_PARITY.md.
Here we check the upper bound and the comparison with the two old models.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity
open TwoReader Real Filter Topology
namespace Noise

variable (n : Noise)

def target := min (binEntropy n.p / 2) (log 2 - binEntropy n.p)

theorem and_cost : tieCost n.p 0 = binEntropy n.p / 2 := by
  have a := binary_chord n.pos.le n.small.le
  have b := binary_chord (p := (1 - n.p) / 2) (by linarith [n.small]) (by linarith [n.pos])
  simp only [tieCost, sideCost, mul_zero, binEntropy_zero, zero_add, sub_zero, mul_one, add_zero]
  exact max_eq_left (by linarith)

theorem original_cost : worst n.law obs slots = binEntropy n.p := by
  unfold worst
  change max (max (n.law.score slots {false} - n.law.H Prod.fst)
      (n.law.score slots {true} - n.law.H Prod.snd)) _ = _
  rw [score_left, sub_self, score_right, n.score_total, sub_self, n.binary_eq]
  have pos := binEntropy_pos n.pos (by linarith [n.small])
  exact (max_eq_left (le_max_left _ _)).trans (max_eq_right pos.le)

theorem constant_cost :
    worst n.law obs (part obs) = log 2 - binEntropy n.p := by
  rw [worst, canonical_single, canonical_single, sub_self, sub_self, max_self,
    canonical_excess, binary_eq]
  exact max_eq_right (sub_nonneg.mpr binEntropy_le_log_two)

/-- The smaller cost is attained on the base support itself. -/
theorem attainable :
    ∃ (Y : Finset Bool → Type) (a : (B : Finset Bool) → World → Y B),
      Decodes obs a ∧ worst n.law obs a = n.target := by
  rcases le_total (binEntropy n.p / 2) (log 2 - binEntropy n.p) with lo | hi
  · exact ⟨_, raw obs (fun w => tie w false), raw_decodes _ _,
      n.and_law.cost.trans (n.and_cost.trans (min_eq_left lo).symm)⟩
  · exact ⟨_, part obs, canonical_decodes _, n.constant_cost.trans (min_eq_right hi).symm⟩

theorem fair_cost : tieCost n.p (1 / 2) = binEntropy (n.p / 2) := by
  have mono : binEntropy (n.p / 2) ≤ binEntropy n.p :=
    binEntropy_strictMonoOn.monotoneOn
      ⟨by linarith [n.pos], by linarith [n.small]⟩
      ⟨n.pos.le, by linarith [n.small]⟩ (by linarith [n.pos])
  have side : sideCost n.p (1 / 2) = binEntropy (n.p / 2) := by
    rw [sideCost, show n.p * (1 / 2) = n.p / 2 by ring,
      show n.p * (1 - 1 / 2) = n.p / 2 by ring]
    ring
  rw [tieCost, side, show (1 - n.p) / 2 + n.p * (1 / 2) = 2⁻¹ by ring, binEntropy_two_inv]
  exact max_eq_left (by linarith)

/-- A strictly random tie gives up some of AND's advantage. -/
theorem strict_tie {q : ℝ} (lo : 0 < q) (hi : q < 1) :
    binEntropy n.p / 2 < tieCost n.p q := by
  have chord (a : ℝ) (ha : 0 < a) (hu : a < 1) :
      a * binEntropy n.p < binEntropy (n.p * a) := by
    have h := strictConcave_binEntropy.2
      (show n.p ∈ Set.Icc (0 : ℝ) 1 from ⟨n.pos.le, by linarith [n.small]⟩)
      (show (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by simp) n.pos.ne'
      ha (sub_pos.mpr hu) (by ring)
    simpa [smul_eq_mul, mul_comm] using h
  apply lt_of_lt_of_le _ (le_max_left _ _)
  unfold sideCost
  linarith only [chord q lo hi, chord (1 - q) (by linarith) (by linarith)]

/-- On the low-noise side, an actual finite randomized model beats both
old baselines. Its tie coin can be arbitrarily close to deterministic. -/
theorem randomized_improvement (regime : binEntropy n.p / 2 < log 2 - binEntropy n.p)
    {ε : ℝ} (pos : 0 < ε) :
    ∃ (q : ℝ) (μ : Law (World × Bool)),
      0 < q ∧ q < 1 ∧ q < ε ∧
      TieLaw n q μ Prod.fst (fun w => tie w.1 w.2) ∧
      let x := fun i => obs i ∘ (Prod.fst : World × Bool → World)
      let a := raw x (fun w => tie w.1 w.2)
      Decodes x a ∧ worst μ x a <
        min (worst n.law obs slots) (worst n.law obs (part obs)) := by
  have ct : Continuous (tieCost n.p) := by
    unfold tieCost sideCost
    fun_prop
  have bound : tieCost n.p 0 < min (worst n.law obs slots) (worst n.law obs (part obs)) := by
    rw [n.and_cost, n.original_cost, n.constant_cost]
    exact lt_min (by linarith [binEntropy_pos n.pos (by linarith [n.small])]) regime
  have near := (ct.continuousAt (x := 0)).eventually (gt_mem_nhds bound)
  have right : ∀ᶠ q : ℝ in 𝓝[>] 0, 0 < q := self_mem_nhdsWithin
  obtain ⟨q, hq, hu, le⟩ := (right.and
    (((gt_mem_nhds (lt_min zero_lt_one pos)).filter_mono nhdsWithin_le_nhds).and
      (near.filter_mono nhdsWithin_le_nhds))).exists
  obtain ⟨μ, hμ⟩ := n.randomized q hq (lt_min_iff.mp hu).1
  exact ⟨q, μ, hq, (lt_min_iff.mp hu).1, (lt_min_iff.mp hu).2, hμ, raw_decodes _ _,
    hμ.cost.trans_lt le⟩

end Noise
end Rati.Condensation.NoisyParity
