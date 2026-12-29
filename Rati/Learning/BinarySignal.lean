/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.CodingAffinity
import Rati.Learning.AffinityTest
import Rati.Learning.BinaryEstimate
import Rati.Learning.Experiments

/-!
# Separating two populations by one common bit

A single contrast in the input yes-probability gives a quantitative
test even if the output alphabets vary between stages. The sufficient
condition depends only on that contrast and the sum of link strengths.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Real Experiments

variable {Y : Type*} [Fintype Y] {N : ℕ} (K : Fin N → Channel Bool Y ℝ)

def replies (p : ProbDist Bool ℝ) := ProbDist.pi fun j => p.bind (K j).kernel

theorem response_gap (L : Channel Bool Y ℝ) (p q : ProbDist Bool ℝ) :
    (p true - q true) ^ 2 * strength L ≤
      2 * hellingerSq (p.bind L.kernel) (q.bind L.kernel) := by
  have h := contrast_le (p.bind L.kernel) (q.bind L.kernel) (score L)
  rw [expect_score, expect_score,
    show (2 * p true - 1) * strength L - (2 * q true - 1) * strength L =
      2 * (p true - q true) * strength L by ring] at h
  have a := hellingerSq_nonneg (p.bind L.kernel) (q.bind L.kernel)
  rcases (strength_mem L).1.eq_or_lt with e | e
  · rw [← e, mul_zero]; positivity
  apply le_of_mul_le_mul_right _ e
  have b := h.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (add_le_add (score_moment L p) (score_moment L q))
      zero_le_two) a)
  linarith only [b]

theorem replies_overlap (p q : ProbDist Bool ℝ) :
    1 - tvDist (replies K p) (replies K q) ≤
      exp (-(total K * (p true - q true) ^ 2) / 4) := by
  apply (overlap_le_affinity _ _).trans
  rw [replies, replies, Coding.product_affinity, total, Finset.sum_mul,
    ← Finset.sum_neg_distrib, Finset.sum_div, Real.exp_sum]
  refine Finset.prod_le_prod₀ (fun _ _ => bhattacharyya_nonneg _ _) fun j _ => ?_
  have h := response_gap (K j) p q
  rw [hellingerSq] at h
  exact le_trans (by linarith only [h]) (Real.add_one_le_exp _)

theorem replies_separate {A : ℕ → Type*} [∀ i, Fintype (A i)] {n : ℕ → ℕ}
    {L : ∀ i, Fin (n i) → Channel Bool (A i) ℝ} {p q : ℕ → ProbDist Bool ℝ}
    (h : Tendsto (fun i => total (L i) * (p i true - q i true) ^ 2) atTop atTop) :
    Tendsto (fun i => 1 - tvDist (replies (L i) (p i)) (replies (L i) (q i)))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => sub_nonneg.mpr (tvDist_le_one _ _))
    (fun i => replies_overlap _ _ _) ?_
  exact tendsto_exp_atBot.comp
    ((tendsto_neg_atTop_atBot.comp h).atBot_div_const (by norm_num : (0 : ℝ) < 4))

theorem prob_ext {p q : ProbDist Bool ℝ} (e : p true = q true) : p = q := by
  have a := p.sum_eq_one
  have b := q.sum_eq_one
  rw [Fintype.sum_bool] at a b
  ext u
  cases u
  · linarith
  exact e

/-- A common input bit has a known offset and a shrinking scale.
The sign of the scale may vary. The bound on bias is uniform. -/
theorem estimate_scaled {Θ : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {n : ℕ → ℕ} {L : ∀ i, Fin (n i) → Channel Bool (A i) ℝ}
    {p : ℕ → Θ → ProbDist Bool ℝ} {f : Θ → ℝ} {a b e : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (he : Tendsto e atTop (𝓝 0))
    (hs : Tendsto (fun i => total (L i) * a i ^ 2) atTop atTop)
    (h : ∀ᶠ i in atTop, ∀ x, |(p i x true - b i) / a i - f x| ≤ e i) :
    Uniform (fun i x => replies (L i) (p i x)) f
      (fun i w => (estimate (L i) (fun _ => ()) w () - b i) / a i) := by
  intro ε hε δ hδ
  let r (i : ℕ) := ε / 2 * |a i|
  have ht : Tendsto r atTop (𝓝 0) := by simpa [r] using ha.abs.const_mul (ε / 2)
  have hl : Tendsto (fun i => r i ^ 2 * total (L i)) atTop atTop := by
    have h' := hs.const_mul_atTop (sq_pos_of_pos (half_pos hε))
    refine h'.congr fun i => ?_
    unfold r
    rw [mul_pow, sq_abs]
    ring
  have hu : Tendsto (fun i => 2 * exp (-(r i ^ 2 * total (L i)) / 2)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp ((tendsto_neg_atTop_atBot.comp hl).atBot_div_const
      (by norm_num : (0 : ℝ) < 2))).const_mul 2
  filter_upwards [ht.eventually_lt_const zero_lt_one, hu.eventually_lt_const hδ,
    he.eventually_lt_const (half_pos hε), h, hl.eventually (eventually_gt_atTop 0)]
    with i hi hi' hb hm hp x
  have hS := pos_of_mul_pos_right hp (sq_nonneg _)
  have hr : 0 < r i := lt_of_le_of_ne (by unfold r; positivity) fun h0 => by
    rw [← h0] at hp
    norm_num at hp
  have hv := pos_of_mul_pos_right hr (half_pos hε).le
  have hc : 0 < load (L i) (fun _ => ()) () := by simpa [load, total] using hS
  have ha' := tail (L i) (fun _ => ()) (fun _ => p i x) () (r := r i) ⟨hr, hi.le⟩ hc
  rw [show load (L i) (fun _ => ()) () = total (L i) by simp [load, total], neg_mul] at ha'
  refine le_trans (ProbDist.chance_mono _ ?_) (ha'.trans hi'.le)
  intro w hw
  by_contra! hh
  refine hw.not_gt ?_
  rw [Real.dist_eq]
  apply (abs_sub_le _ ((p i x true - b i) / a i) _).trans_lt
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div]
  linarith only [(div_lt_iff₀ hv).mpr hh, hm x, hb]

end Rati.Learning.BinaryLink
