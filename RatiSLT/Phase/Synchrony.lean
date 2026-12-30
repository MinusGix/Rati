/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Condensation
import RatiSLT.Phase.Recurrence
import Rati.Learning.AffinityTest
import Rati.Learning.AffinityBound

/-!
# Common recovery conditional on one training stream

The seed used to generate the training sample is known to the reader.
For each seed, the channel at date n is an independent panel from that
date's posterior, with a noisy sensor on each draw. Overlap is a
*simultaneous* recurrence question. Separate lists of surviving basins
can give the wrong answer even if all basins recur almost surely.

Products of two Gibbs laws give a single competition. For two models
driven by the same one-dimensional fluctuation this gives a geometric
test using a single logarithmic window for both states.
-/

noncomputable section

namespace Rati.SLT.Phase

open Filter Topology Real Rati.Learning Rati.Condensation
open Rati.Condensation.CommonRecovery

namespace Synchrony

variable {I J Y : Type*} [Fintype I] [Fintype J] [Fintype Y]

/-- Works with growing signal spaces and zero probabilities. -/
theorem tv_iff_affinity {Z : ℕ → Type*} [∀ n, Fintype (Z n)]
    (p q : ∀ n, ProbDist (Z n) ℝ) :
    Tendsto (fun n => tvDist (p n) (q n)) atTop (𝓝 1) ↔
      Tendsto (fun n => bhattacharyya (p n) (q n)) atTop (𝓝 0) := by
  constructor
  · intro h
    have hh := ((tendsto_const_nhds (x := (1 : ℝ))).sub h).sqrt.mul_const (√2)
    rw [sub_self, sqrt_zero, zero_mul] at hh
    exact squeeze_zero (fun n => bhattacharyya_nonneg _ _)
      (fun n => ProbDist.affinity_overlap _ _) hh
  · intro h
    have ho := squeeze_zero (fun n => sub_nonneg.mpr (tvDist_le_one (p n) (q n)))
      (fun _ => ProbDist.overlap_le_affinity _ _) h
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub ho

/-- A bounded positive number of independent readings preserves persistent
overlap, even for a moving alphabet or oscillating panel size. -/
theorem bounded_iff {Z : ℕ → Type*} [∀ n, Fintype (Z n)]
    (p q : ∀ n, ProbDist (Z n) ℝ) {N : ℕ → ℕ}
    (hb : ∃ M, ∀ᶠ n in atTop, 0 < N n ∧ N n ≤ M) :
    Tendsto (fun n => tvDist ((p n).iid (N n)) ((q n).iid (N n))) atTop (𝓝 1) ↔
      Tendsto (fun n => tvDist (p n) (q n)) atTop (𝓝 1) := by
  obtain ⟨M, hM⟩ := hb
  rw [tv_iff_affinity (fun n => (p n).iid (N n)) (fun n => (q n).iid (N n)),
    tv_iff_affinity]
  simp_rw [bhattacharyya_iid]
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun _ =>
      hx.trans_le (bhattacharyya_nonneg _ _), fun x hx => ?_⟩
    filter_upwards [hM, h.eventually (gt_mem_nhds (pow_pos hx M))] with n hn hlt
    by_contra! hn'
    exact hlt.not_ge ((pow_le_pow_left₀ hx.le hn' M).trans
      (pow_le_pow_of_le_one (bhattacharyya_nonneg _ _) (bhattacharyya_le_one _ _) hn.2))
  · intro h
    exact squeeze_zero' (Eventually.of_forall fun _ => pow_nonneg (bhattacharyya_nonneg _ _) _)
      (hM.mono fun _ hn => pow_le_of_le_one (bhattacharyya_nonneg _ _)
        (bhattacharyya_le_one _ _) hn.1.ne') h

/-- Positive simultaneous mass along some subsequence. -/
def Concurrent (p : ℕ → ProbDist I ℝ) (q : ℕ → ProbDist J ℝ) (i : I) (j : J) : Prop :=
  ¬ Tendsto (fun n => p n i * q n j) atTop (𝓝 0)

theorem tv_iff_products (p q : ℕ → ProbDist Y ℝ) :
    Tendsto (fun n => tvDist (p n) (q n)) atTop (𝓝 1) ↔
      ∀ y, Tendsto (fun n => p n y * q n y) atTop (𝓝 0) := by
  rw [tv_iff_affinity]
  constructor
  · intro h y
    have hh := squeeze_zero (fun n => sqrt_nonneg (p n y * q n y))
      (fun n => Finset.single_le_sum (f := fun z => √(p n z * q n z))
        (fun _ _ => sqrt_nonneg _) (Finset.mem_univ y)) h
    simpa only [sq_sqrt (mul_nonneg ((p _).nonneg _) ((q _).nonneg _)),
      show (0 : ℝ) ^ 2 = 0 by norm_num] using hh.pow 2
  · intro h
    simpa only [sqrt_zero, Finset.sum_const_zero, bhattacharyya] using
      tendsto_finsetSum Finset.univ fun y _ => (h y).sqrt

theorem persistent_iff (p : ℕ → ProbDist I ℝ) (q : ℕ → ProbDist J ℝ)
    (K : Channel I Y ℝ) (H : Channel J Y ℝ) :
    (¬ Tendsto (fun n => tvDist ((p n).bind K) ((q n).bind H)) atTop (𝓝 1)) ↔
      ∃ i j y, 0 < K i y ∧ 0 < H j y ∧ Concurrent p q i j := by
  rw [tv_iff_products (fun n => (p n).bind K) (fun n => (q n).bind H)]
  constructor
  · contrapose!
    intro h y
    have hz (i : I) (j : J) :
        Tendsto (fun n => p n i * K i y * (q n j * H j y)) atTop (𝓝 0) := by
      rcases ((K i).nonneg y).eq_or_lt with hh | hi
      · simp [← hh]
      rcases ((H j).nonneg y).eq_or_lt with hh | hj
      · simp [← hh]
      have hu : Tendsto (fun n => p n i * q n j) atTop (𝓝 0) :=
        not_not.mp (h i j y hi hj)
      simpa only [zero_mul, mul_mul_mul_comm (p _ i) (q _ j)] using
        hu.mul_const (K i y * H j y)
    simp only [ProbDist.bind_apply, Finset.sum_mul_sum]
    simpa only [Finset.sum_const_zero] using
      tendsto_finsetSum Finset.univ fun i _ => tendsto_finsetSum Finset.univ fun j _ => hz i j
  · rintro ⟨i, j, y, hi, hj, hh⟩ h
    have ht := (h y).div_const (K i y * H j y)
    rw [zero_div] at ht
    apply hh
    refine squeeze_zero (fun n => mul_nonneg ((p n).nonneg _) ((q n).nonneg _)) (fun n =>
      (le_div_iff₀ (mul_pos hi hj)).mpr ?_) ht
    rw [mul_mul_mul_comm]
    exact mul_le_mul
      (Finset.single_le_sum (f := fun k => p n k * K k y)
        (fun k _ => mul_nonneg ((p n).nonneg _) ((K k).nonneg _)) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun k => q n k * H k y)
        (fun k _ => mul_nonneg ((q n).nonneg _) ((H k).nonneg _)) (Finset.mem_univ j))
      (mul_nonneg ((q n).nonneg _) hj.le) (((p n).bind K).nonneg _)

section Readers

variable {R Θ : Type} {Z : R → Type} [∀ r, Fintype (Z r)]
    (P : R → Θ → ℕ → ProbDist I ℝ) (K : ∀ r, Θ → Channel I (Z r) ℝ) (N : R → ℕ → ℕ)

/-- A fresh posterior draw and sensor noise for each coordinate,
conditional on a single public environment. K may incorporate a
state-dependent readout followed by a common sensor. -/
def panel (r : R) (n : ℕ) : Channel Θ (Fin (N r n) → Z r) ℝ :=
  ⟨fun x => ((P r x n).bind (K r x)).iid (N r n)⟩

/-- Shared reports from simultaneously recurrent sources. -/
def link (r : R) (x y : Θ) : Prop :=
  ∃ i j z, 0 < K r x i z ∧ 0 < K r y j z ∧ Concurrent (P r x) (P r y) i j

theorem panel_iff {r : R} (hb : ∃ M, ∀ᶠ n in atTop, 0 < N r n ∧ N r n ≤ M)
    (x y : Θ) :
    persistent (panel P K N) r x y ↔ link P K r x y :=
  (not_congr (bounded_iff (fun n => (P r x n).bind (K r x))
    (fun n => (P r y n).bind (K r y)) hb)).trans (persistent_iff _ _ _ _)

theorem common (S : Finset R) (hb : ∀ r ∈ S, ∃ M, ∀ᶠ n in atTop, 0 < N r n ∧ N r n ≤ M) :
    learnablePart S (panel P K N) = components S (link P K) :=
  CommonRecovery.congr S fun r hr => panel_iff P K N (hb r hr)

end Readers
end Synchrony

namespace Line

variable {I J : Type*} {s : I → Profile} {t : J → Profile} {a : I → ℝ} {b : J → ℝ}
  {S D L : ℕ → ℝ} {F : ℕ → I → ℝ} {G : ℕ → J → ℝ}

/-- Additive scores for a conditionally independent pair. -/
def joint (s : I → Profile) (t : J → Profile) (p : I × J) : Profile :=
  ⟨(s p.1).linear + (t p.2).linear, (s p.1).logCoeff + (t p.2).logCoeff,
    (s p.1).logLogCoeff + (t p.2).logLogCoeff⟩

def plus (a : I → ℝ) (b : J → ℝ) (p : I × J) : ℝ := a p.1 + b p.2

theorem joint_score (s : I → Profile) (t : J → Profile) (p : I × J) (n : ℕ) :
    (joint s t p).score n = (s p.1).score n + (t p.2).score n := by
  simp only [joint, Profile.score]
  ring

private theorem optimal_score {i : I} (h : Optimal s i) (j : I) :
    ∀ᶠ n in atTop, (s i).score n ≤ (s j).score n := by
  rcases h.eq_or_ahead j with he | ha
  · simp [he]
  exact (ha.gap.eventually_gt_atTop 0).mono fun _ hn => (sub_pos.mp hn).le

theorem optimal_joint (p : I × J) :
    Optimal (joint s t) p ↔ Optimal s p.1 ∧ Optimal t p.2 := by
  constructor
  · intro h
    constructor
    · intro i hi
      obtain ⟨n, hn, hu⟩ := ((optimal_score h (i, p.2)).and
        (hi.gap.eventually_gt_atTop 0)).exists
      simp only [joint_score, add_le_add_iff_right] at hn
      exact hn.not_gt (sub_pos.mp hu)
    · intro j hj
      obtain ⟨n, hn, hu⟩ := ((optimal_score h (p.1, j)).and
        (hj.gap.eventually_gt_atTop 0)).exists
      simp only [joint_score, add_le_add_iff_left] at hn
      exact hn.not_gt (sub_pos.mp hu)
  · rintro ⟨hi, hj⟩ q hh
    obtain ⟨n, hn, hn', hu⟩ := ((optimal_score hi q.1).and
      ((optimal_score hj q.2).and (hh.gap.eventually_gt_atTop 0))).exists
    rw [joint_score, joint_score] at hu
    exact (add_le_add hn hn').not_gt (sub_pos.mp hu)

theorem adjust_joint (s : I → Profile) (t : J → Profile) (a : I → ℝ) (b : J → ℝ)
    (w : Window) :
    adjust (joint s t) (plus a b) w = joint (adjust s a w) (adjust t b w) := by
  funext p
  ext <;> simp only [adjust, joint, plus] <;> ring

/-- The same fluctuation can act with unrelated loadings on different
models. Higher-loss states need only a common law-of-large-numbers scale. -/
theorem Competition.product (hF : Competition F s a S D) (hG : Competition G t b S D)
    (ht : Tendsto L atTop atTop)
    (hf : ∀ i, Tendsto (fun n => F n i / L n) atTop (𝓝 (s i).linear))
    (hg : ∀ j, Tendsto (fun n => G n j / L n) atTop (𝓝 (t j).linear)) :
    Competition (fun n => plus (F n) (G n)) (joint s t) (plus a b) S D := by
  constructor
  · intro p q h
    refine Profile.gap_of_linear ht ?_ (sub_pos.mpr h)
    simpa only [joint, plus, add_div, sub_div] using
      ((hf q.1).add (hg q.2)).sub ((hf p.1).add (hg p.2))
  intro p q hp he C
  have hs : Lowest s p.1 := fun i => le_of_add_le_add_right (hp (i, p.2))
  have ht' : Lowest t p.2 := fun j => le_of_add_le_add_left (hp (p.1, j))
  simp only [joint] at he
  obtain ⟨A, hA⟩ := hF.error p.1 q.1 hs (by linarith [hs q.1, ht' q.2]) C
  obtain ⟨B, hB⟩ := hG.error p.2 q.2 ht' (by linarith [hs q.1, ht' q.2]) C
  refine ⟨A + B, ?_⟩
  filter_upwards [hA, hB] with n hn hn' hc
  refine le_trans ?_ ((abs_add_le _ _).trans (add_le_add (hn hc) (hn' hc)))
  apply le_of_eq
  congr 1
  simp only [difference, joint_score, plus]
  ring

variable [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]

theorem posterior_product (f : I → ℝ) (g : J → ℝ) (p : I × J) :
    posterior (plus f g) p = posterior f p.1 * posterior g p.2 := by
  simp only [posterior_apply, plus, neg_add, exp_add, Fintype.sum_prod_type,
    div_mul_div_comm, Finset.sum_mul_sum]

/-- Visiting every window with bounded error is sufficient. The
arguments need neither a limiting offset nor a limiting posterior. -/
def Visits (S : ℕ → ℝ) : Prop :=
  ∀ w : Window, ∃ φ : ℕ → ℕ, StrictMono φ ∧
    ∃ K : ℝ, ∀ᶠ k in atTop, |S (φ k) - center w (φ k)| ≤ K

theorem Competition.survival_iff (h : Competition F s a S 0) (hv : Visits S) (i : I) :
    (¬ Tendsto (fun n => posterior (F n) i) atTop (𝓝 0)) ↔
      ∃ w, Optimal (adjust s a w) i := by
  constructor
  · contrapose!
    intro hno
    refine tendsto_order.mpr ⟨fun x hx => Eventually.of_forall fun n =>
      hx.trans_le ((posterior _).nonneg i), fun x hx => ?_⟩
    by_contra! hlarge
    obtain ⟨φ, hφ, hge⟩ := extraction_of_frequently_atTop hlarge
    obtain ⟨p, ψ, hψ, hp⟩ := extract F hφ
    have hi : 0 < p i := hx.trans_le (ge_of_tendsto (hp.tendsto i)
      (Eventually.of_forall fun n => hge (ψ n)))
    obtain ⟨w, hw⟩ := h.necessary ⟨_, hp, 0, Eventually.of_forall fun _ => le_rfl⟩
    exact hno w ((hw i).mp hi)
  rintro ⟨w, hi⟩ hz
  obtain ⟨φ, hφ, hx⟩ := hv w
  obtain ⟨p, ⟨ψ, hp, _⟩, he⟩ :=
    h.recurrent_support (w := w) hφ ⟨0, Eventually.of_forall fun _ => le_rfl⟩ hx
  exact ((he i).mpr hi).ne'
    (tendsto_nhds_unique (hp.tendsto i) (hz.comp hp.strict.tendsto_atTop))

/-- Two sources recur together iff they can both be optimal at the
*same* tilt, including ties on the boundary of a phase. -/
theorem concurrent_iff (hF : Competition F s a S 0) (hG : Competition G t b S 0)
    (ht : Tendsto L atTop atTop)
    (hf : ∀ i, Tendsto (fun n => F n i / L n) atTop (𝓝 (s i).linear))
    (hg : ∀ j, Tendsto (fun n => G n j / L n) atTop (𝓝 (t j).linear))
    (hv : Visits S) (i : I) (j : J) :
    Synchrony.Concurrent (fun n => posterior (F n)) (fun n => posterior (G n)) i j ↔
      ∃ w, Optimal (adjust s a w) i ∧ Optimal (adjust t b w) j := by
  simpa only [Synchrony.Concurrent, posterior_product, adjust_joint, optimal_joint] using
    (hF.product hG ht hf hg).survival_iff hv (i, j)

end Line
end Rati.SLT.Phase
