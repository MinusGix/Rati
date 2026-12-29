/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ScalarDirection

/-!
# A single statistic is forced by decisions under mixtures

For a nonconstant continuous target that factors through an affine
statistic, two points have equal statistic precisely when they give
the same decision upon mixing with every possible background. This
also forces the statistic to be continuous on a sequential space.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} [TopologicalSpace Θ] [MetricSpace D]
    {M : Mixtures Θ} {v : Θ → ℝ} {F : Θ → D} {p q x y : Θ}

/-- Interchangeability in every background, including the unmixed case. -/
def Mixtures.Same (M : Mixtures Θ) (F : Θ → D) (x y : Θ) : Prop :=
  ∀ z, ∀ t ∈ Icc (0 : ℝ) 1, F (M.mix z x t) = F (M.mix z y t)

omit [MetricSpace D] in
theorem Mixtures.Same.symm (h : M.Same F x y) : M.Same F y x :=
  fun z t ht => (h z t ht).symm

omit [MetricSpace D] in
theorem Mixtures.Same.eq (h : M.Same F x y) : F x = F y := by
  simpa only [M.right] using h x 1 ⟨zero_le_one, le_rfl⟩

/-- A scalar affine statistic sufficient for the target, normalized at
two points that require different answers. -/
structure Mixtures.Direction (M : Mixtures Θ) (F : Θ → D) (p q : Θ) (v : Θ → ℝ) : Prop where
  affine : M.Affine v
  one : v p = 1
  zero : v q = 0
  diff : F p ≠ F q
  determines : ∀ a b, v a = v b → F a = F b
  target : Continuous F

namespace Mixtures.Direction

theorem same (d : M.Direction F p q v) (e : v x = v y) : M.Same F x y := by
  intro z t ht
  apply d.determines
  rw [d.affine _ _ _ ht, d.affine _ _ _ ht, e]

private theorem small (d : M.Direction F p q v) (y : Θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, 0 < n ∧ ∀ t ∈ Icc (0 : ℝ) (1 / (1 + n * δ)),
      F (M.mix q y t) ≠ F (M.mix p y t) := by
  have he : ∀ᶠ t in 𝓝 (0 : ℝ), F (M.mix q y t) ≠ F (M.mix p y t) :=
    (isOpen_ne_fun (d.target.comp (M.line q y)) (d.target.comp (M.line p y))).mem_nhds
      (by simpa only [mem_ofPred_eq, Function.comp_apply, M.left] using d.diff.symm)
  obtain ⟨ε, hε, hp⟩ := Metric.eventually_nhds_iff.mp he
  have ht : Tendsto (fun n : ℕ => 1 / (1 + n * δ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_mono
      (fun n => le_add_of_nonneg_left zero_le_one) (tendsto_natCast_atTop_atTop.atTop_mul_const hδ))
  obtain ⟨n, hn, hl⟩ := ((eventually_gt_atTop 0).and (ht.eventually_lt_const hε)).exists
  refine ⟨n, hn, fun t h => hp ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h.1]
  exact h.2.trans_lt hl

/-- A persistent gap between two convergent sequences would let us
connect q to p by a finite chain of exact equalities. In the limit
each step can swap x for y, so the chain contradicts continuity at
the two endpoints. No regularity of v is used here. -/
theorem no_gap (d : M.Direction F p q v) (h : M.Same F x y) {a b : ℕ → Θ}
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y))
    {δ : ℝ} (hδ : 0 < δ) (hd : ∀ i, δ ≤ v (a i) - v (b i)) : False := by
  obtain ⟨n, hn, hne⟩ := d.small y hδ
  let r (i : ℕ) := 1 / (1 + n * (v (a i) - v (b i)))
  have hpos (i) : 0 < v (a i) - v (b i) := hδ.trans_le (hd i)
  have hle (i) : r i ∈ Icc (0 : ℝ) (1 / (1 + n * δ)) := by
    have := hpos i
    exact ⟨by unfold r; positivity,
      one_div_le_one_div_of_le (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_left (hd i) (by positivity)) _)⟩
  have hsub : Icc (0 : ℝ) (1 / (1 + n * δ)) ⊆ Icc 0 1 :=
    Icc_subset_Icc le_rfl (by rw [div_le_iff₀ (by positivity), one_mul]; simp [mul_nonneg,
      hδ.le])
  obtain ⟨s, hs, φ, hφ, ht⟩ := isCompact_Icc.tendsto_subseq hle
  have hl (z : Θ) {c : ℕ → Θ} {w : Θ} (hc : Tendsto c atTop (𝓝 w)) :
      Tendsto (fun i => F (M.mix z (c (φ i)) (r (φ i)))) atTop (𝓝 (F (M.mix z w s))) :=
    ((d.target.comp M.continuous).tendsto (z, w, s)).comp
      (tendsto_const_nhds.prodMk_nhds ((hc.comp hφ.tendsto_atTop).prodMk_nhds ht))
  let z (j : ℕ) := M.mix q p (j / (n : ℝ))
  have hz (j : ℕ) (hj : j ≤ n) : v (z j) = j / (n : ℝ) := by
    have hjn : j / (n : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).mpr (by exact_mod_cast hj)⟩
    simp [z, d.affine _ _ _ hjn, d.zero, d.one]
  have step (j : ℕ) (hj : j < n) : F (M.mix (z j) y s) = F (M.mix (z (j + 1)) y s) := by
    rw [← h _ _ (hsub hs)]
    refine tendsto_nhds_unique_of_eventuallyEq (hl _ ha) (hl _ hb) (.of_forall fun i => ?_)
    apply d.determines
    have hr := hsub (hle (φ i))
    rw [d.affine _ _ _ hr, d.affine _ _ _ hr, hz _ hj.le, hz _ hj]
    have := hpos (φ i)
    push_cast
    unfold r
    field_simp
    ring
  have chain (j : ℕ) (hj : j ≤ n) : F (M.mix (z 0) y s) = F (M.mix (z j) y s) := by
    induction j with
    | zero => rfl
    | succ j ih => exact (ih (Nat.le_of_lt hj)).trans (step j hj)
  apply hne s hs
  simpa [z, div_self (by positivity : (n : ℝ) ≠ 0), M.left, M.right] using chain n le_rfl

theorem eq_iff (d : M.Direction F p q v) : v x = v y ↔ M.Same F x y := by
  refine ⟨d.same, fun h => le_antisymm (le_of_not_gt fun hl => ?_) (le_of_not_gt fun hl => ?_)⟩
  · exact d.no_gap h tendsto_const_nhds tendsto_const_nhds (sub_pos.mpr hl) fun _ => le_rfl
  exact d.no_gap h.symm tendsto_const_nhds tendsto_const_nhds (sub_pos.mpr hl) fun _ => le_rfl

theorem tendsto (d : M.Direction F p q v) {a b : ℕ → Θ} (h : M.Same F x y)
    (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) :
    Tendsto (fun i => v (a i) - v (b i)) atTop (𝓝 0) := by
  have side {x y : Θ} {a b : ℕ → Θ} (e : M.Same F x y)
      (ha : Tendsto a atTop (𝓝 x)) (hb : Tendsto b atTop (𝓝 y)) (δ : ℝ) (hp : 0 < δ) :
      ∀ᶠ i in atTop, v (a i) - v (b i) < δ := by
    by_contra! hh
    have hi (n : ℕ) : ∃ i, n ≤ i ∧ δ ≤ v (a i) - v (b i) := by
      obtain ⟨i, he, hn⟩ := (hh.and_eventually (eventually_ge_atTop n)).exists
      exact ⟨i, hn, he⟩
    choose φ hφ hd using hi
    have ht := tendsto_atTop_mono hφ tendsto_id
    exact d.no_gap e (ha.comp ht) (hb.comp ht) hp hd
  refine Metric.tendsto_nhds.mpr fun δ hp => ?_
  filter_upwards [side h ha hb δ hp, side h.symm hb ha δ hp] with i hi hi'
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨by linarith, hi⟩

theorem continuous [SequentialSpace Θ] (d : M.Direction F p q v) : Continuous v := by
  refine continuous_iff_seqContinuous.mpr fun {a x} ha => ?_
  have ht := d.tendsto (d.same (x := x) rfl) ha (b := fun _ => x) tendsto_const_nhds
  simpa [Function.comp_def] using ht.add_const (v x)

/-- The target alone fixes the statistic once the scale and origin
are specified. Compare each point near the midpoint to an appropriate
mixture of the two anchors. -/
theorem unique (d : M.Direction F p q v) {w : Θ → ℝ} (e : M.Direction F p q w) : v = w := by
  funext a
  let m := M.mix q p (1/2)
  have hhalf : 1 / 2 ∈ Icc (0 : ℝ) 1 := by norm_num
  have hm : v m = 1 / 2 := by
    simp only [m, d.affine _ _ _ hhalf, d.zero, d.one, mul_zero, mul_one, zero_add]
  have hm' : w m = 1 / 2 := by
    simp only [m, e.affine _ _ _ hhalf, e.zero, e.one, mul_zero, mul_one, zero_add]
  let f (t : ℝ) := (1 - t) * (1 / 2) + t * v a
  have hf : Continuous f := by unfold f; fun_prop
  have hn : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 := Ioo_mem_nhdsGT zero_lt_one
  obtain ⟨t, ht, ht'⟩ := (hn.and
    (((hf.tendsto 0).mono_left nhdsWithin_le_nhds).eventually (isOpen_Ioo.mem_nhds
      (show f 0 ∈ Ioo (0 : ℝ) 1 by norm_num [f])))).exists
  have h := Ioo_subset_Icc_self ht
  have h' := Ioo_subset_Icc_self ht'
  have he : v (M.mix m a t) = v (M.mix q p (f t)) := by
    rw [d.affine _ _ _ h, d.affine _ _ _ h', hm, d.zero, d.one]
    simp [f]
  have he' := e.eq_iff.mpr (d.same he)
  rw [e.affine _ _ _ h, e.affine _ _ _ h', hm', e.zero, e.one, mul_zero, zero_add, mul_one] at he'
  exact (mul_left_cancel₀ (ne_of_gt ht.1) (add_left_cancel he')).symm

end Mixtures.Direction

variable {A : ℕ → Type*} [∀ i, Fintype (A i)] {P : Sequence Θ A}
    {R : Rule A D} {u : ℕ → Θ → ℝ}

theorem ScalarObservation.unique_direction (h : ScalarObservation M P u)
    (hc : Consistent P F R) (hf : Continuous F) (hne : F p ≠ F q) :
    ∃! v : Θ → ℝ, M.Direction F p q v := by
  obtain ⟨v, ha, hp, hq, hd, _⟩ := h.direction hc hf hne
  have d : M.Direction F p q v := ⟨ha, hp, hq, hne, hd, hf⟩
  exact ⟨v, d, fun _ e => e.unique d⟩

/-- Every sequence of common scalar observations that succeeds for F
must converge pointwise to the same direction upon normalization. -/
theorem ScalarObservation.normalized (h : ScalarObservation M P u)
    (hc : Consistent P F R) (d : M.Direction F p q v) (z : Θ) :
    Tendsto (fun i => (u i z - u i q) / (u i p - u i q)) atTop (𝓝 (v z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  by_contra! hh
  have hi (n : ℕ) : ∃ i, n ≤ i ∧ ε ≤ dist ((u i z - u i q) / (u i p - u i q)) (v z) := by
    obtain ⟨i, he, hn⟩ := (hh.and_eventually (eventually_ge_atTop n)).exists
    exact ⟨i, hn, he⟩
  choose φ hφ he using hi
  have ht := tendsto_atTop_mono hφ tendsto_id
  obtain ⟨w, ha, hp, hq, hd, hw⟩ :=
    (h.subsequence ht).direction (hc.subsequence ht) d.target d.diff
  have e : M.Direction F p q w := ⟨ha, hp, hq, d.diff, hd, d.target⟩
  rw [e.unique d] at hw
  obtain ⟨i, hi⟩ := (Metric.tendsto_nhds.mp (hw z) ε hε).exists
  exact hi.not_ge (he i)

end Rati.Learning.Experiments
