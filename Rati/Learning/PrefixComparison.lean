/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AccumulatedExperiments
import Rati.Learning.CodingAffinity

/-! # Uniform absolute continuity along independent prefixes

Given positive coordinate probabilities and summable negative log
affinities, events rare under one law must be rare under the other,
uniformly over all prefix lengths.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set Real
open scoped Topology

variable {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {p q : ∀ i, ProbDist (A i) ℝ} {ε : ℝ}

def UniformAC (p q : ∀ i, ProbDist (A i) ℝ) : Prop :=
  ∀ ε > 0, ∃ C ≥ 0, ∀ n (E : A n → Prop), (p n).chance E ≤ C * (q n).chance E + ε

theorem UniformAC.transfer (h : UniformAC p q) {u : ℕ → ℕ}
    {E : (i : ℕ) → A (u i) → Prop}
    (ht : Tendsto (fun i => (q (u i)).chance (E i)) atTop (𝓝 0)) :
    Tendsto (fun i => (p (u i)).chance (E i)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, _, hc⟩ := h _ (half_pos hε)
  have hm := ht.const_mul C
  rw [mul_zero] at hm
  filter_upwards [hm.eventually (gt_mem_nhds (half_pos hε))] with i hi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProbDist.chance_nonneg _ _)]
  exact (hc _ _).trans_lt (by linarith)

private theorem event_contrast {X : Type*} [Fintype X] (p q : ProbDist X ℝ) (E : X → Prop) :
    (p.chance E - q.chance E) ^ 2 ≤ p.hellingerSq q * 4 := by
  classical
  let t (x) : ℝ := if E x then 1 else 0
  have h (r : ProbDist X ℝ) : r.expect (fun x => t x ^ 2) ≤ 1 := by
    refine (r.expect_mono (g := fun _ => 1) ?_).trans_eq (r.expect_const _)
    intro x
    unfold t
    split <;> norm_num
  exact (p.contrast_le q t).trans (mul_le_mul_of_nonneg_left
    (by linarith only [h p, h q]) (p.hellingerSq_nonneg q))

private theorem event_domination {X : Type*} [Fintype X] (p q : ProbDist X ℝ)
    {C : ℝ} (h : ∀ x, p x ≤ C * q x) (E : X → Prop) :
    p.chance E ≤ C * q.chance E := by
  unfold ProbDist.chance ProbDist.expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  dsimp only
  split
  · simpa using h x
  simp

abbrev prefixLaw (p : ∀ i, ProbDist (A i) ℝ) (n : ℕ) : ProbDist (History A n) ℝ :=
  ProbDist.pi fun i : Fin n => p i.val

private def splice (p q : ∀ i, ProbDist (A i) ℝ) (N i : ℕ) :=
  if N ≤ i then q i else p i

private theorem splice_dominated (hq : ∀ i x, 0 < q i x) (N : ℕ) :
    ∃ C ≥ 0, ∀ n (w : History A n), prefixLaw (splice p q N) n w ≤ C * prefixLaw q n w := by
  let M (i : ℕ) : ℝ := 1 + ∑ x, p i x / q i x
  have hM (i) : 1 ≤ M i := le_add_of_nonneg_right (Finset.sum_nonneg fun x _ =>
    div_nonneg ((p i).nonneg x) (hq i x).le)
  have hn (i) : 0 ≤ M i := zero_le_one.trans (hM i)
  let c i := if i < N then M i else 1
  refine ⟨∏ i ∈ Finset.range N, M i, Finset.prod_nonneg fun i _ => hn i, fun n w => ?_⟩
  have he (i : Fin n) : splice p q N i (w i) ≤ c i * q i (w i) := by
    unfold c splice
    by_cases h : i.val < N
    · rw [ite_eq_right h.not_ge, ite_eq_left h, ← div_le_iff₀ (hq _ _)]
      refine le_trans ?_ (le_add_of_nonneg_left zero_le_one)
      exact Finset.single_le_sum (f := fun x => p i x / q i x)
        (fun x _ => div_nonneg ((p i).nonneg x) (hq i x).le) (Finset.mem_univ _)
    rw [ite_eq_left (not_lt.mp h), ite_eq_right h, one_mul]
  refine (Finset.prod_le_prod₀ (s := Finset.univ (α := Fin n))
    (fun i _ => (splice p q N i).nonneg (w i))
    (fun i _ => he i)).trans ?_
  rw [Finset.prod_mul_distrib, Fin.prod_univ_eq_prod_range c]
  apply mul_le_mul_of_nonneg_right _ ((prefixLaw q n).nonneg w)
  unfold c
  rw [← Finset.prod_filter]
  exact Finset.prod_le_prod_of_subset_of_one_le₀
    (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
    (fun i _ => hn i) (fun i _ _ => hM i)

private theorem small_tail {f : ℕ → ℝ} (hf : Summable f) (hn : ∀ i, 0 ≤ f i) (hε : 0 < ε) :
    ∃ N, ∀ n, (∑ i ∈ Finset.range n, if N ≤ i then f i else 0) ≤ ε := by
  obtain ⟨N, hN⟩ := (hf.hasSum.tendsto_sum_nat.eventually
    (lt_mem_nhds (sub_lt_self (∑' i, f i) hε))).exists
  refine ⟨N, fun n => ?_⟩
  let s := (Finset.range n).filter fun i => N ≤ i
  have hd : Disjoint (Finset.range N) s := Finset.disjoint_left.mpr fun i hi hi' =>
    (Finset.mem_range.mp hi).not_ge (Finset.mem_filter.mp hi').2
  have hu := hf.sum_le_tsum (Finset.range N ∪ s) (fun i _ => hn i)
  rw [Finset.sum_union hd] at hu
  rw [← Finset.sum_filter]
  change (∑ i ∈ s, f i) ≤ ε
  linarith

private theorem splice_close (ha : ∀ i, 0 < bhattacharyya (p i) (q i))
    (h : Summable (fun i => -log (bhattacharyya (p i) (q i)))) (hε : 0 < ε) :
    ∃ N, ∀ n (E : History A n → Prop),
      (prefixLaw p n).chance E - (prefixLaw (splice p q N) n).chance E ≤ ε := by
  obtain ⟨N, hN⟩ := small_tail h
    (fun i => neg_nonneg.mpr (log_nonpos (ha i).le (bhattacharyya_le_one _ _)))
    (by positivity : 0 < ε ^ 2 / 8)
  let r := splice p q N
  have he (i) : -log (bhattacharyya (p i) (r i)) =
      if N ≤ i then -log (bhattacharyya (p i) (q i)) else 0 := by
    unfold r splice
    split
    · rfl
    rw [Coding.affinity_self, log_one, neg_zero]
  have hp (i) : 0 < bhattacharyya (p i) (r i) := by
    unfold r splice
    split
    · exact ha i
    rw [Coding.affinity_self]
    exact zero_lt_one
  refine ⟨N, fun n E => ?_⟩
  have hc : bhattacharyya (prefixLaw p n) (prefixLaw r n) =
      exp (-(∑ i ∈ Finset.range n, -log (bhattacharyya (p i) (r i)))) := by
    rw [prefixLaw, prefixLaw, affinity_pi, Finset.sum_neg_distrib, neg_neg, exp_sum,
      ← Fin.prod_univ_eq_prod_range]
    exact Finset.prod_congr rfl fun i _ => (exp_log (hp i.val)).symm
  have hl := Real.add_one_le_exp (-(∑ i ∈ Finset.range n, -log (bhattacharyya (p i) (r i))))
  rw [← hc] at hl
  simp_rw [he] at hl
  refine le_trans (le_abs_self _) ((sq_le_sq.mp
    ((event_contrast (prefixLaw p n) (prefixLaw r n) E).trans ?_)).trans_eq (abs_of_pos hε))
  rw [ProbDist.hellingerSq]
  linarith only [hl, hN n]

/-- Compare the prefix of p to a hybrid: keep p through a fixed
cutoff and replace its remaining observations by q. The old
likelihood ratio is bounded, the new discrepancy arbitrarily small. -/
theorem uniformAC_prefix (hq : ∀ i x, 0 < q i x)
    (ha : ∀ i, 0 < bhattacharyya (p i) (q i))
    (h : Summable (fun i => -log (bhattacharyya (p i) (q i)))) :
    UniformAC (prefixLaw p) (prefixLaw q) := by
  intro ε hε
  obtain ⟨N, hn⟩ := splice_close ha h hε
  obtain ⟨C, hc, hd⟩ := splice_dominated (p := p) hq N
  refine ⟨C, hc, fun n E => ?_⟩
  linarith only [hn n E, event_domination _ _ (hd n) E]

end Rati.Learning.Experiments
