/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateMinimax
import Rati.Learning.Information
import Rati.Learning.BinaryEntropy

/-!
# The sharp per-observation entropy budget

For any label event, its binary entropy is bounded by that of
the whole randomized record at the given observation. Conversely
the construction requires a coin with at most this entropy. This
is a row bound. A common source of random bits is a separate resource.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

open Real

variable {Y M : Type*} [Fintype M]

theorem group_le (p : ProbDist M ℝ) (S : Finset M) :
    negMulLog (∑ m ∈ S, p m) ≤ ∑ m ∈ S, negMulLog (p m) := by
  unfold negMulLog
  rw [← Finset.sum_neg_distrib, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro m hm
  rcases (p.nonneg m).eq_or_lt with h | h
  · simp [← h]
  have e := Finset.single_le_sum (f := p.prob) (fun j _ => p.nonneg j) hm
  exact mul_le_mul_of_nonpos_left (log_le_log h e) (neg_nonpos.mpr h.le)

theorem share_entropy (G : Channel Y M ℝ) (y : Y) (S : Finset M) :
    binEntropy (share G S y) ≤ entropy (G y) := by
  classical
  have e : 1 - share G S y = ∑ m ∈ Sᶜ, G y m := by
    rw [share, sub_eq_iff_eq_add, Finset.sum_compl_add_sum, ProbDist.sum_eq_one]
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, e, entropy,
    ← Finset.sum_add_sum_compl S]
  exact add_le_add (group_le _ _) (group_le _ _)

theorem coin_entropy [DecidableEq M] (l r : M) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    entropy (ProbDist.mix q hq.1 hq.2 (ProbDist.dirac r) (ProbDist.dirac l)) ≤ binEntropy q := by
  by_cases h : l = r
  · have e : ProbDist.mix q hq.1 hq.2 (ProbDist.dirac r) (ProbDist.dirac l) =
        ProbDist.dirac r := by
      ext
      rw [h, ProbDist.mix_apply]
      ring
    rw [e, entropy_dirac]
    exact binEntropy_nonneg hq.1 hq.2
  rw [entropy, ← Finset.sum_subset (Finset.subset_univ {l, r}), Finset.sum_pair h]
  · simp [h, Ne.symm h, binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  intro m _ hm
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
  simp [hm.1, hm.2]

namespace Budget

variable (b : Budget)

theorem coin_iff {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    binEntropy q ≤ binEntropy b.r ↔ q ∈ b.allowed := by
  have a : (2 : ℝ)⁻¹ ≤ b.r := by simpa only [one_div] using b.half
  have g : 1 - b.r ∈ Icc (0 : ℝ) 2⁻¹ := ⟨sub_nonneg.mpr b.one, by linarith only [a]⟩
  have p : b.r ∈ Icc (2 : ℝ)⁻¹ 1 := ⟨a, b.one⟩
  constructor
  · intro h
    rcases le_total q 2⁻¹ with e | e
    · left
      exact le_of_not_gt fun f => h.not_gt (by
        simpa only [binEntropy_one_sub] using binEntropy_strictMonoOn g ⟨hq.1, e⟩ f)
    right
    exact le_of_not_gt fun f => h.not_gt (binEntropy_strictAntiOn ⟨e, hq.2⟩ p f)
  rintro (h | h)
  · simpa only [binEntropy_one_sub] using
      binEntropy_strictMonoOn.monotoneOn ⟨hq.1, h.trans g.2⟩ g h
  exact binEntropy_strictAntiOn.antitoneOn p ⟨a.trans h, hq.2⟩ h

/-- Sharp all-prior decision loss with at most h(r) nats of
randomization conditional on each individual observation. -/
theorem entropy_iff (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, (∀ y, entropy (G y) ≤ binEntropy b.r) ∧
        (G.comp K).deficiency K ≤ ε) ↔ b.r / (k + √(2 * b.r)) ^ 2 ≤ ε := by
  apply b.criterion k ε (fun _ G => ∀ y, entropy (G y) ≤ binEntropy b.r) b.rounds
  · intro Y G h y
    obtain ⟨l, r, q, a, hq, e⟩ := h y
    rw [e]
    exact (coin_entropy l r hq).trans ((b.coin_iff hq).mpr a)
  intro G h y S
  exact (b.coin_iff (share_mem G S y)).mp ((share_entropy G y S).trans (h y))

end Budget

end Rati.Learning.Channel.TwoState.Storage
