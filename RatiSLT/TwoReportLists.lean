/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TwoReportContrast
import RatiSLT.BatchLinkLists

/-!
# One yes-or-no question for every countable list

Two actions per person suffice for testing each fixed pair. The same
question is used for every person, every list, every channel and every
stage. An adaptive survey customized to a list can do no better for
the criterion requiring success on every list.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.TwoReports
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {Q : Question}
    {D : Type*} [MetricSpace D] {F : Population → D} {μ ν : Population} {k : ℕ}

theorem length (N : ℕ → ℕ) (d : ℕ → ℝ) : ∀ᶠ i in atTop, 0 < (design N d).m i :=
  .of_forall fun _ => Nat.zero_lt_succ _

theorem budget_iff :
    LinkEnough (design N d) L k ↔
      Tendsto (fun i => BinaryLink.total (L i)) atTop atTop ∧
      Tendsto (fun i => BinaryLink.total (L i) * (d i ^ k) ^ 2) atTop atTop := by
  rw [linkEnough_iff]
  refine and_congr_right fun _ => ?_
  have e (i : ℕ) : BinaryLink.total (L i) * info ((design N d).m i) ((design N d).d i) ^ k =
      2 ^ k * (BinaryLink.total (L i) * (d i ^ k) ^ 2) := by
    change _ * info 2 (d i) ^ k = _
    rw [info, mul_pow, ← pow_mul, mul_comm 2 k, pow_mul, Nat.cast_ofNat, mul_left_comm]
  simp_rw [e]
  exact tendsto_const_mul_atTop_of_pos (by positivity)

theorem pair_test (hQ : mixed Q) (hs : Vanishing (design N d)) (hk : 0 < k)
    (h : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν)
    (ha : LinkEnough (design N d) L k) :
    Tendsto (fun i => 1 - tvDist (survey L d Q i μ) (survey L d Q i ν)) atTop (𝓝 0) := by
  obtain ⟨c, hc, ht⟩ := hQ.contrast hk h he
  have hd : Tendsto d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  apply replies_separate (L := L) (p := fun i => yes Q (d i) μ) (q := fun i => yes Q (d i) ν)
  refine tendsto_atTop_mono' _ ?_
    ((budget_iff.mp ha).2.const_mul_atTop (sq_pos_of_pos hc))
  filter_upwards [hd.eventually ht, hs.positive] with i hi hi'
  change 0 < d i at hi'
  rw [mul_left_comm, ← mul_pow]
  apply mul_le_mul_of_nonneg_left _ (total_nonneg _)
  exact sq_le_sq.mpr ((abs_of_pos (mul_pos hc (pow_pos hi' k))).trans_le hi)

omit [MetricSpace D] in
theorem separates (hQ : mixed Q) (hs : Vanishing (design N d))
    (h : FromMoments (LinkEnough (design N d) L) F) : Separates (survey L d Q) F := by
  intro μ ν hn
  obtain ⟨k, hk, ha, he⟩ := first_difference (fun h => hn (congrArg F h))
  refine pair_test hQ hs hk ha he ?_
  by_contra hN
  exact hn (h μ ν fun j _ hj => ha _ (lt_of_not_ge fun hle => hN (hj.lower hle)))

theorem adaptive_lists (h : ∀ e : ℕ → Population,
    ∃ R, Consistent (fun i j => survey L d Q i (e j)) (F ∘ e) R) :
    AdaptiveLists (design N d) L F := by
  intro e
  obtain ⟨R, hr⟩ := h e
  exact adaptive_of_questions (p := fun i j => (design N d).individual i (e j))
    (fun _ _ => Q) (d := R) hr

theorem lists_iff (hQ : mixed Q) (hs : Vanishing (design N d)) (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R, Exact (fun i j => survey L d Q i (e j)) (F ∘ e) R) ↔
      FromMoments (LinkEnough (design N d) L) F := by
  refine ⟨fun h => (adaptive_lists (Q := Q) ?_).determined hs (length N d) hf,
    fun h e => Separates.exact fun i j => separates hQ hs h (e i) (e j)⟩
  intro e
  obtain ⟨R, hr⟩ := h e
  exact ⟨R, hr.consistent⟩

theorem gate_iff_adaptive (hs : Vanishing (design N d)) (hf : Continuous F) :
    (∀ e : ℕ → Population, ∃ R,
      Exact (fun i j => survey L d (Channel.ofDet gate) i (e j)) (F ∘ e) R) ↔
        AdaptiveLists (design N d) L F := by
  rw [lists_iff gate_mixed hs hf]
  refine ⟨fun h => adaptive_lists (Q := Channel.ofDet gate) ?_,
    fun h => h.determined hs (length _ _) hf⟩
  exact separates_iff_lists.mp (separates gate_mixed hs h)

theorem exact_list {I : Type*} [Countable I] [Nonempty I] (e : I → Population)
    (hQ : mixed Q) (hs : Vanishing (design N d))
    (h : ∀ k, 0 < k → LinkEnough (design N d) L k) :
    ∃ R, Exact (fun i j => survey L d Q i (e j)) e R := by
  apply Separates.exact
  intro x y hn
  obtain ⟨k, hk, ha, he⟩ := first_difference hn
  exact pair_test hQ hs hk ha he (h k hk)

end Rati.SLT.DiscountProbe.FreshPanel.TwoReports
