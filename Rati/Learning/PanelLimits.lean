/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelConsistency
import Rati.Learning.TwoPointLoss

/-! # Necessary resources for learning a population

Indistinguishable short records obstruct estimation even with arbitrary
replication. A pair with persistent overlap obstructs estimation from
a bounded panel even when its histories can be arbitrarily long.
-/

noncomputable section
namespace Rati.Learning.Panel
open Filter Set Classification
open scoped Topology

variable {Θ D : Type*} {E : ℕ → Type*} [∀ n, Fintype (E n)] [∀ n, DecidableEq (E n)]
variable {P : Design Θ E} {F : Θ → D} {n N : ℕ → ℕ}
variable [MetricSpace D] {R : Estimator E D n N} {x y : Θ}

/-- One pair whose individual record laws share a uniformly positive
amount of mass, however long the record. -/
def PersistentPair (P : Design Θ E) (F : Θ → D) : Prop :=
  ∃ x y, F x ≠ F y ∧ ∃ c ∈ Ioc (0 : ℝ) 1, ∀ k,
    c ≤ 1 - tvDist (P.law k x) (P.law k y)

theorem iid_overlap {A : Type*} [Fintype A] (p q : ProbDist A ℝ) (m : ℕ) :
    (1 - tvDist p q) ^ m ≤ 1 - tvDist (p.iid m) (q.iid m) := by
  rw [← sum_min_eq_one_sub_tvDist, ← sum_min_eq_one_sub_tvDist]
  have he := Fintype.prod_sum (fun _ : Fin m => fun a => min (p a) (q a))
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at he
  rw [he]
  refine Finset.sum_le_sum fun w _ => ?_
  rw [ProbDist.iid_apply, ProbDist.iid_apply]
  have h₀ (i : Fin m) (_ : i ∈ Finset.univ) : 0 ≤ min (p (w i)) (q (w i)) :=
    le_min (p.nonneg _) (q.nonneg _)
  exact le_min (Finset.prod_le_prod₀ h₀ fun _ _ => min_le_left _ _)
    (Finset.prod_le_prod₀ h₀ fun _ _ => min_le_right _ _)

/-- The individual record overlap, raised to the panel size, lower
bounds the sum of the two failure probabilities. -/
theorem error_lower (R : Estimator E D n N) (i : ℕ) {ε : ℝ} (h : 2 * ε ≤ dist (F x) (F y)) :
    (1 - tvDist (P.law (n i) x) (P.law (n i) y)) ^ N i ≤
      error P F R i x ε + error P F R i y ε := by
  classical
  refine (iid_overlap _ _ _).trans ?_
  rw [← one_mul (1 - _)]
  unfold error ProbDist.chance
  refine two_point_loss _ _ (fun w => by split <;> norm_num)
    (fun w => by split <;> norm_num) ?_
  intro w
  have ht := dist_triangle (F x) (R i w) (F y)
  rw [dist_comm (F x) (R i w)] at ht
  split_ifs <;> linarith

theorem Consistent.overlap_zero (h : Consistent P F R) (hne : F x ≠ F y) :
    Tendsto (fun i => (1 - tvDist (P.law (n i) x) (P.law (n i) y)) ^ N i)
      atTop (𝓝 0) := by
  have hp := half_pos (dist_pos.mpr hne)
  have ht := (h x _ hp).add (h y _ hp)
  rw [add_zero] at ht
  refine squeeze_zero (fun i => ?_) (fun i => error_lower R i (by linarith)) ht
  rw [← sum_min_eq_one_sub_tvDist]
  exact pow_nonneg (Finset.sum_nonneg fun a _ =>
    le_min (ProbDist.nonneg _ _) (ProbDist.nonneg _ _)) _

theorem Consistent.distinguishes (h : Consistent P F R) (hne : F x ≠ F y) :
    ∀ᶠ i in atTop, P.law (n i) x ≠ P.law (n i) y := by
  filter_upwards [(h.overlap_zero hne).eventually (gt_mem_nhds one_pos)] with i hi
  intro he
  rw [he, ← sum_min_eq_one_sub_tvDist] at hi
  simp [ProbDist.sum_eq_one] at hi

theorem Consistent.along (h : Consistent P F R) : IdentifiedAlong P F n := by
  classical
  intro x y he
  by_contra hne
  have hv := h.distinguishes hne
  obtain ⟨i, hi⟩ := hv.exists
  have he' : ∃ k, P.law k x ≠ P.law k y := ⟨n i, hi⟩
  exact Nat.find_spec he' (he _ (hv.mono fun _ hu => Nat.find_min' he' hu))

theorem Consistent.panel_grows (h : Consistent P F R) (ho : PersistentPair P F) :
    Tendsto N atTop atTop := by
  obtain ⟨x, y, hne, c, hc, hd⟩ := ho
  refine tendsto_atTop.mpr fun k => ?_
  filter_upwards [(h.overlap_zero hne).eventually (gt_mem_nhds (pow_pos hc.1 k))] with i hi
  by_contra! hlt
  exact hi.not_ge ((pow_le_pow_of_le_one hc.1.le hc.2 hlt.le).trans
    (pow_le_pow_left₀ hc.1.le (hd (n i)) _))

/-- At every fixed horizon there are two different answers with
exactly the same record distribution. -/
def Ambiguous (P : Design Θ E) (F : Θ → D) : Prop :=
  ∀ k, ∃ x y, F x ≠ F y ∧ P.law k x = P.law k y

theorem Consistent.length_grows (h : Consistent P F R) (ha : Ambiguous P F) :
    Tendsto n atTop atTop := by
  refine tendsto_atTop.mpr fun k => ?_
  obtain ⟨x, y, hne, he⟩ := ha k
  filter_upwards [h.distinguishes hne] with i hi
  exact le_of_not_gt fun hlt => hi (P.earlier hlt.le he)

variable [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]

/-- With divergent panel size, it suffices that those horizons that
are eventually available jointly identify the target. -/
theorem learnable_iff (hc : Regular P) (hf : Continuous F)
    (hN : Tendsto N atTop atTop) :
    (∃ R : Estimator E D n N, Consistent P F R) ↔ IdentifiedAlong P F n := by
  refine ⟨fun ⟨_, h⟩ => h.along, fun h => ?_⟩
  obtain ⟨R, hr⟩ := h.uniform hc hf hN
  exact ⟨R, hr.consistent⟩

theorem uniform_iff (hc : Regular P) (hf : Continuous F) (ho : PersistentPair P F) :
    (∃ R : Estimator E D n N, Uniform P F R) ↔
      IdentifiedAlong P F n ∧ Tendsto N atTop atTop :=
  ⟨fun ⟨_, h⟩ => ⟨h.consistent.along, h.consistent.panel_grows ho⟩,
    fun h => h.1.uniform hc hf h.2⟩

/-- Sharp criterion in the presence of both obstructions. Even
pointwise consistency forces growth on both axes. -/
theorem resources_iff (hc : Regular P) (hf : Continuous F) (hi : Identified P F)
    (ho : PersistentPair P F) (ha : Ambiguous P F) :
    (∃ R : Estimator E D n N, Consistent P F R) ↔
      Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  refine ⟨fun ⟨_, h⟩ => ⟨h.length_grows ha, h.panel_grows ho⟩, fun h => ?_⟩
  obtain ⟨R, hr⟩ := hi.uniform hc hf h.1 h.2
  exact ⟨R, hr.consistent⟩

end Rati.Learning.Panel
