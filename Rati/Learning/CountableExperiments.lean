/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Experiments

/-! # Pointwise learning on countable models

If every fixed pair with different answers becomes distinguishable,
one rule can recover the exact answer at each parameter of a
countable model. No rate uniform over the model is assumed.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]
variable {P : Sequence Θ A} {F : Θ → D}

def Separates (P : Sequence Θ A) (F : Θ → D) : Prop :=
  ∀ x y, F x ≠ F y →
    Tendsto (fun i => 1 - tvDist (P i x) (P i y)) atTop (𝓝 0)

def Exact (P : Sequence Θ A) (F : Θ → D) (R : Rule A D) : Prop :=
  ∀ x, Tendsto (fun i => (P i x).chance (fun a => R i a ≠ F x)) atTop (𝓝 0)

/-- Pick a most likely parameter in the finite list. Only competitors
which give a different target value contribute to the bound. -/
theorem finite_list [DecidableEq D] (P : Sequence Θ A) (F : Θ → D) (i : ℕ) {s : Finset Θ}
    (hs : s.Nonempty) :
    ∃ f : A i → D, ∀ x ∈ s, (P i x).chance (fun a => f a ≠ F x) ≤
      ∑ y ∈ s.filter (fun y => F x ≠ F y), (1 - tvDist (P i x) (P i y)) := by
  classical
  choose b hb hm using fun a => s.exists_max_image (fun y => P i y a) hs
  refine ⟨fun a => F (b a), fun x hx => ?_⟩
  simp_rw [← sum_min_eq_one_sub_tvDist]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have hn (y : Θ) : 0 ≤ min (P i x a) (P i y a) :=
    le_min ((P i x).nonneg a) ((P i y).nonneg a)
  dsimp only
  split
  · rename_i h
    rw [mul_one]
    refine le_trans ?_ (Finset.single_le_sum (fun y _ => hn y)
      (Finset.mem_filter.mpr ⟨hb a, Ne.symm h⟩))
    exact le_min le_rfl (hm a x hx)
  rw [mul_zero]
  exact Finset.sum_nonneg fun y _ => hn y

theorem Separates.finite (h : Separates P F) {s : Finset Θ} (hs : s.Nonempty)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∃ f : A i → D, ∀ x ∈ s, (P i x).chance (fun a => f a ≠ F x) ≤ ε := by
  classical
  have hv (x : Θ) : ∀ᶠ i in atTop,
      ∑ y ∈ s.filter (fun y => F x ≠ F y), (1 - tvDist (P i x) (P i y)) ≤ ε := by
    have ht := tendsto_finsetSum (s.filter fun y => F x ≠ F y)
      fun y hy => h x y (Finset.mem_filter.mp hy).2
    rw [Finset.sum_const_zero] at ht
    exact ht.eventually (ge_mem_nhds hε)
  filter_upwards [(eventually_all_finset s).mpr (fun x _ => hv x)] with i hi
  obtain ⟨f, hf⟩ := finite_list P F i hs
  exact ⟨f, fun x hx => (hf x hx).trans (hi x hx)⟩

/-- Pairwise separation suffices even for exact recovery on a
countable model. Grow the list only when a common error guarantee
for that entire list is available. -/
theorem Separates.exact [Countable Θ] [Nonempty Θ] (h : Separates P F) :
    ∃ R, Exact P F R := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat Θ
  let s (n : ℕ) := (Finset.range (n+1)).image e
  have hm {n m} (hn : n ≤ m) : s n ⊆ s m :=
    Finset.image_subset_image (Finset.range_mono (by omega))
  have hx (n : ℕ) : e n ∈ s n := Finset.mem_image_of_mem _ (Finset.mem_range.mpr (by omega))
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  let Good (i n : ℕ) := ∃ f : A i → D, ∀ x ∈ s n, (P i x).chance (fun a => f a ≠ F x) ≤ r n
  have hev (n) : ∀ᶠ i in atTop, Good i n := h.finite ⟨_, hx n⟩ (by unfold r; positivity)
  have hall (i) : ∃ f : A i → D, ∀ n ≤ i, Good i n →
      ∀ x ∈ s n, (P i x).chance (fun a => f a ≠ F x) ≤ r n := by
    by_cases ho : ∃ n ≤ i, Good i n
    · obtain ⟨n, hn, hg⟩ := ho
      obtain ⟨f, hf⟩ := Nat.findGreatest_spec hn hg
      refine ⟨f, fun m hm' hg' x hx' => ?_⟩
      have hlo := Nat.le_findGreatest hm' hg'
      exact (hf x (hm hlo hx')).trans (one_div_le_one_div_of_le (by positivity)
        (add_le_add_left (Nat.cast_le.mpr hlo) _))
    exact ⟨fun _ => F (e 0), fun n hn hg => (ho ⟨n, hn, hg⟩).elim⟩
  choose R hR using hall
  refine ⟨R, fun x => ?_⟩
  obtain ⟨n, rfl⟩ := he x
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨j, hj, hj'⟩ := ((eventually_ge_atTop n).and
    (ht.eventually (gt_mem_nhds hε))).exists
  filter_upwards [eventually_ge_atTop j, hev j] with i hi hgi
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ProbDist.chance_nonneg _ _)]
  exact (hR i j hi hgi _ (hm hj (hx n))).trans_lt hj'

/-- Exact recovery of an answer also recovers any function of it.
There is no continuity requirement on the postprocessing. -/
theorem Exact.map {R : Rule A D} (h : Exact P F R) {E : Type*} (f : D → E) :
    Exact P (f ∘ F) (fun i => f ∘ R i) := by
  intro x
  refine squeeze_zero (fun _ => ProbDist.chance_nonneg _ _) (fun i =>
    (P i x).chance_mono fun a ha he => ha (congrArg f he)) (h x)

variable [MetricSpace D]

theorem Exact.consistent {R : Rule A D} (h : Exact P F R) : Consistent P F R := by
  intro x ε hε
  refine squeeze_zero (fun _ => ProbDist.chance_nonneg _ _) (fun i =>
    (P i x).chance_mono fun a ha he => ?_) (h x)
  exact hε.not_ge (by simpa only [he, dist_self] using ha)

theorem countable_iff [Countable Θ] [Nonempty Θ] :
    (∃ R, Consistent P F R) ↔ Separates P F := by
  refine ⟨fun ⟨_, h⟩ _ _ hne => h.separates (dist_pos.mpr hne), fun h => ?_⟩
  obtain ⟨_, he⟩ := h.exact
  exact ⟨_, he.consistent⟩

theorem finite_iff [Finite Θ] [Nonempty Θ] :
    Estimable P F ↔ Separates P F := by
  classical
  let := Fintype.ofFinite Θ
  have : Nonempty D := ⟨F (Classical.arbitrary Θ)⟩
  refine ⟨fun ⟨_, h⟩ => countable_iff.mp ⟨_, h.consistent⟩, fun h =>
    estimable_of_precision fun ε hε => ?_⟩
  filter_upwards [h.finite Finset.univ_nonempty hε] with i hi
  obtain ⟨f, hf⟩ := hi
  refine ⟨f, fun x => le_trans ((P i x).chance_mono fun a ha he => ?_)
    (hf x (Finset.mem_univ _))⟩
  exact hε.not_ge (by simpa only [he, dist_self] using ha)

/-- Uniform consistency on a dense submodel extends to the whole
space when the target and every outcome probability are continuous. -/
theorem Uniform.of_dense [TopologicalSpace Θ] {I : Type*} {e : I → Θ} {R : Rule A D}
    (hu : Uniform (fun i x => P i (e x)) (F ∘ e) R) (he : DenseRange e)
    (hp : ∀ i a, Continuous fun x => P i x a) (hf : Continuous F) : Uniform P F R := by
  classical
  intro ε hε δ hδ
  filter_upwards [hu (ε/2) (half_pos hε) δ hδ] with i hi x
  let bad (a : A i) := ε ≤ dist (R i a) (F x)
  have hc : Continuous (fun y => (P i y).chance bad) :=
    continuous_finsetSum _ fun a _ => (hp i a).mul continuous_const
  by_contra! hn
  obtain ⟨j, hj, hj'⟩ := he.exists_mem_open
    ((isOpen_lt continuous_const hc).inter
      (isOpen_lt (hf.dist (continuous_const (y := F x))) (continuous_const (y := ε/2))))
    ⟨x, hn, by simpa using half_pos hε⟩
  refine (not_le.mpr hj) (le_trans ((P i (e j)).chance_mono ?_) (hi j))
  intro a ha
  change ε / 2 ≤ dist (R i a) (F (e j))
  change dist (F (e j)) (F x) < ε / 2 at hj'
  exact le_trans (by linarith : ε / 2 ≤ ε - dist (F (e j)) (F x))
    (sub_le_iff_le_add.mpr (le_trans ha (dist_triangle _ _ _)))

theorem Consistent.pairwise {R : Rule A D} (h : Consistent P F R) : Separates P F :=
  fun _ _ hne => h.separates (dist_pos.mpr hne)

/-- The estimator can depend on the list, never on which member of
the list produced the data. Repetition permits finite lists too. -/
theorem separates_iff_lists :
    Separates P F ↔ ∀ e : ℕ → Θ, ∃ R, Consistent (fun i n => P i (e n)) (F ∘ e) R := by
  constructor
  · intro h e
    exact countable_iff.mpr fun i j => h (e i) (e j)
  intro h x y hne
  let e : ℕ → Θ := fun n => if n = 0 then x else y
  have he := countable_iff.mp (h e)
  exact he 0 1 hne

end Rati.Learning.Experiments
