/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.InformationLimits
import Rati.Learning.TwoPointLoss

/-! # Recovering just the labels that matter

For finite hidden states, maximum likelihood followed by a label
map works if all differently labeled pairs become distinguishable.
The converse holds for arbitrary randomized decisions. No common
alphabet, product structure or nestedness is required.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ Y Z A : Type*} [Fintype Y] [Fintype Z] [Fintype A] [DecidableEq A]
  {K : Channel Θ Y ℝ} {L : Channel Θ Z ℝ} {f : Θ → A} {ε : ℝ}

theorem Simulates.row_separation (h : K.Simulates L ε) (x y : Θ) :
    tvDist (L x) (L y) ≤ tvDist (K x) (K y) + 2 * ε := by
  obtain ⟨G, hg⟩ := h
  have hy := hg y
  rw [tvDist_symm] at hy
  linarith only [tvDist_triangle (L x) (G.comp K x) (L y),
    tvDist_triangle (G.comp K x) (G.comp K y) (L y), hg x, hy, tvDist_comp_le K G x y]

theorem tvDist_point (a : A) (p : ProbDist A ℝ) : tvDist (ProbDist.dirac a) p = 1 - p a := by
  have he := sum_min_eq_one_sub_tvDist (ProbDist.dirac a) p
  have hl (y : A) : min (ProbDist.dirac a y) (p y) = if y = a then p a else 0 := by
    by_cases hy : y = a
    · subst y
      simp [ProbDist.dirac, min_eq_right (p.le_one _)]
    simp [ProbDist.dirac, hy, min_eq_left (p.nonneg _)]
  simp only [hl, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at he
  linarith only [he]

theorem Simulates.label_overlap (h : K.Simulates (Channel.ofDet f) ε)
    {x y : Θ} (hxy : f x ≠ f y) : 1 - tvDist (K x) (K y) ≤ 2 * ε := by
  have he := h.row_separation x y
  change tvDist (ProbDist.dirac (f x)) (ProbDist.dirac (f y)) ≤ _ at he
  rw [tvDist_point] at he
  simp only [ProbDist.dirac, hxy, ↓reduceIte, sub_zero] at he
  linarith only [he]

variable [Fintype Θ] [Nonempty Θ]

def maxLikelihood (K : Channel Θ Y ℝ) (a : Y) : Θ :=
  (finMax_exists (fun x => K x a)).choose

theorem maxLikelihood_ge (K : Channel Θ Y ℝ) (a : Y) (x : Θ) :
    K x a ≤ K (K.maxLikelihood a) a :=
  (le_finMax (fun x => K x a) x).trans_eq (finMax_exists _).choose_spec

/-- A union bound only over competitors giving a different answer. -/
def labelBound (K : Channel Θ Y ℝ) (f : Θ → A) (x : Θ) :=
  ∑ y, if f x = f y then 0 else 1 - tvDist (K x) (K y)

theorem maxLikelihood_error (K : Channel Θ Y ℝ) (f : Θ → A) (x : Θ) :
    tvDist (ProbDist.dirac (f x)) ((Channel.ofDet (f ∘ K.maxLikelihood)).comp K x) ≤
      K.labelBound f x := by
  rw [tvDist_point, comp_apply, labelBound]
  have h (y : Θ) : (if f x = f y then (0 : ℝ) else 1 - tvDist (K x) (K y)) =
      ∑ a, if f x = f y then 0 else min (K x a) (K y a) := by
    by_cases hy : f x = f y
    · simp only [hy, ↓reduceIte, Finset.sum_const_zero]
    simp only [hy, ↓reduceIte, sum_min_eq_one_sub_tvDist]
  simp_rw [h]
  rw [← (K x).sum_eq_one, ← Finset.sum_sub_distrib, Finset.sum_comm (s := Finset.univ
    (α := Θ))]
  refine Finset.sum_le_sum fun a _ => ?_
  refine le_trans ?_ (Finset.single_le_sum (f := fun y => if f x = f y then 0
    else min (K x a) (K y a)) (fun y _ => ?_) (Finset.mem_univ (K.maxLikelihood a)))
  · rw [ofDet_apply, Function.comp_apply]
    split <;> simp [min_eq_left (K.maxLikelihood_ge a x)]
  split
  · exact le_rfl
  exact le_min ((K x).nonneg _) ((K y).nonneg _)

theorem simulates_label (h : ∀ x, K.labelBound f x ≤ ε) : K.Simulates (Channel.ofDet f) ε :=
  ⟨Channel.ofDet (f ∘ K.maxLikelihood), fun x =>
    (K.maxLikelihood_error f x).trans (h x)⟩

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] {F : ∀ n, Channel Θ (I n) ℝ}

omit [Fintype A] [Nonempty Θ] in
theorem label_bound_limit
    (h : ∀ x y, f x ≠ f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1))
    (x : Θ) : Tendsto (fun n => (F n).labelBound f x) atTop (𝓝 0) := by
  have he (y) : Tendsto (fun n => if f x = f y then 0 else
      1 - tvDist (F n x) (F n y)) atTop (𝓝 0) := by
    by_cases hy : f x = f y
    · simpa only [hy, ite_true] using (tendsto_const_nhds (x := (0 : ℝ)) (f := atTop (α := ℕ)))
    simpa only [hy, ite_false, sub_self] using (h x y hy).const_sub 1
  simpa only [labelBound, Finset.sum_const_zero] using
    (tendsto_finsetSum Finset.univ (fun y _ => he y))

theorem label_recovery_iff [Nonempty A] :
    Tendsto (fun n => (F n).deficiency (Channel.ofDet f)) atTop (𝓝 0) ↔
      ∀ x y, f x ≠ f y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1) := by
  constructor
  · intro h x y hxy
    have hl := (h.const_mul 2).const_sub 1
    rw [mul_zero, sub_zero] at hl
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
      (fun n => ?_) fun n => tvDist_le_one _ _
    have hb : (F n).Simulates (Channel.ofDet f) _ := (best_simulation _ _).1
    exact sub_le_comm.mp (hb.label_overlap hxy)
  intro h
  refine tendsto_order.mpr ⟨fun _ hb => Eventually.of_forall fun _ =>
    hb.trans_le deficiency_nonneg, fun b hb => ?_⟩
  have he := eventually_all.mpr (fun x =>
    (label_bound_limit h x).eventually (gt_mem_nhds (half_pos hb)))
  filter_upwards [he] with n hn
  exact (simulates_iff_deficiency.mp (simulates_label (fun x => (hn x).le))).trans_lt
    (half_lt_self hb)

variable [∀ n, Nonempty (I n)] [DecidableEq Θ]

theorem perfect_iff_tv :
    LimitExperiment F Channel.id ↔
      ∀ x y, x ≠ y → Tendsto (fun n => tvDist (F n x) (F n y)) atTop (𝓝 1) := by
  refine ⟨fun h => (label_recovery_iff (f := _root_.id)).mp h.to_limit,
    fun h => ⟨(label_recovery_iff (f := _root_.id)).mpr h, ?_⟩⟩
  exact tendsto_const_nhds.congr fun n =>
    (deficiency_zero.mpr (show Channel.id.BlackwellDominates (F n)
      from ⟨F n, (F n).comp_id⟩)).symm

end Rati.Learning.Channel
