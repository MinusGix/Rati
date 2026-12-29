/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Experiments

/-! # Estimating targets determined by continuous tests

On a compact parameter family, any collection of uniformly
estimable continuous functions is enough to estimate every
continuous target that those functions jointly determine.
-/

noncomputable section
namespace Rati.Learning.Experiments
open Filter Set
open scoped Topology

variable {Θ D : Type*} {A : ℕ → Type*} [∀ i, Fintype (A i)]
variable {P : Sequence Θ A} [PseudoMetricSpace D] {F : Θ → D}

theorem Estimable.vector {I : Type*} [Fintype I] {g : I → Θ → ℝ}
    (h : ∀ j, Estimable P (g j)) : Estimable P (fun x j => g j x) := by
  choose R hr using h
  refine ⟨fun i w j => R j i w, fun ε hε δ hδ => ?_⟩
  let c := δ / (Fintype.card I + 1)
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_all.mpr fun j => hr j ε hε c hc] with i hi x
  let B := fun j w => ε ≤ dist (R j i w) (g j x)
  refine (ProbDist.chance_mono _ ?_).trans (((P i x).chance_union B).trans ?_)
  · intro w hw
    by_contra hn
    exact hw.not_gt ((dist_pi_lt_iff hε).mpr fun j => lt_of_not_ge (fun he => hn ⟨j, he⟩))
  refine (Finset.sum_le_sum (fun j _ => hi j x)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : c * (Fintype.card I + 1) = δ := div_mul_cancel₀ _ (by positivity)
  linarith

variable [TopologicalSpace Θ] [CompactSpace Θ]

/-- A finite selection of tests suffices at any precision
strictly coarser than the remaining ambiguity. -/
theorem finite_tests_at {I : Type*} {g : I → Θ → ℝ} (hg : ∀ j, Continuous (g j))
    (hf : Continuous F) {ε : ℝ} (h : ∀ x y, (∀ j, g j x = g j y) → dist (F x) (F y) < ε) :
    ∃ s : Finset I, ∃ r > 0, ∀ x y,
      dist (fun j : s => g j.val x) (fun j : s => g j.val y) < 2 * r →
        dist (F x) (F y) < ε := by
  let K := {p : Θ × Θ | ε ≤ dist (F p.1) (F p.2)}
  have hk : IsCompact K :=
    (isClosed_le continuous_const
      ((hf.comp continuous_fst).dist (hf.comp continuous_snd))).isCompact
  by_cases hn : K.Nonempty
  · let U (j : I) := {p : Θ × Θ | g j p.1 ≠ g j p.2}
    have hu (j) : IsOpen (U j) :=
      isOpen_ne_fun ((hg j).comp continuous_fst) ((hg j).comp continuous_snd)
    have he : K ⊆ ⋃ j, U j := by
      intro p hp
      by_contra hv
      have hf' := h p.1 p.2 fun j => by_contra fun he => hv (mem_iUnion.mpr ⟨j, he⟩)
      have hlo : ε ≤ dist (F p.1) (F p.2) := hp
      exact hf'.not_ge hlo
    obtain ⟨s, hs⟩ := hk.elim_finite_subcover U hu he
    let v := fun x (j : s) => g j.val x
    have hv : Continuous v := continuous_pi fun j => hg j.val
    let d (p : Θ × Θ) := dist (v p.1) (v p.2)
    have hd : Continuous d := (hv.comp continuous_fst).dist (hv.comp continuous_snd)
    obtain ⟨p, hp, hm⟩ := hk.exists_isMinOn hn hd.continuousOn
    obtain ⟨j, hj, hj'⟩ := mem_iUnion₂.mp (hs hp)
    have hne : v p.1 ≠ v p.2 := fun he => hj' (congrFun he ⟨j, hj⟩)
    refine ⟨s, _, half_pos (dist_pos.mpr hne), fun x y hxy => ?_⟩
    change d (x, y) < 2 * (d p / 2) at hxy
    rw [mul_div_cancel₀ _ two_ne_zero] at hxy
    by_contra! he
    have hlo : d p ≤ d (x, y) := hm (show (x, y) ∈ K from he)
    exact hxy.not_ge hlo
  exact ⟨∅, 1, zero_lt_one, fun x y _ => lt_of_not_ge fun h => hn ⟨(x, y), h⟩⟩

/-- At every target precision a finite list of the available
tests suffices, with a common positive tolerance. -/
theorem finite_tests {I : Type*} {g : I → Θ → ℝ} (hg : ∀ j, Continuous (g j))
    (hf : Continuous F) (h : ∀ x y, (∀ j, g j x = g j y) → F x = F y)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset I, ∃ r > 0, ∀ x y,
      dist (fun j : s => g j.val x) (fun j : s => g j.val y) < 2 * r →
        dist (F x) (F y) < ε :=
  finite_tests_at hg hf fun x y he => by simpa [h x y he] using hε

/-- Fit the closest feature vector in the compact image. A feature
error below half a separating distance suffices for the desired
target accuracy, independently of the source of the estimate. -/
theorem decode_features [Nonempty Θ] {V : Type*} [PseudoMetricSpace V]
    {v : Θ → V} (hv : Continuous v) {ε r : ℝ}
    (hd : ∀ x y, dist (v x) (v y) < 2 * r → dist (F x) (F y) < ε) :
    ∃ d : V → D, ∀ q x, dist q (v x) < r → dist (d q) (F x) < ε := by
  have hex (q : V) : ∃ x, ∀ y, dist (v x) q ≤ dist (v y) q := by
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty
      (hv.dist (continuous_const (y := q))).continuousOn
    exact ⟨x, fun y => hx (mem_univ y)⟩
  choose fit hfit using hex
  refine ⟨fun q => F (fit q), fun q x h => hd _ _ ?_⟩
  have e := (hfit q x).trans_lt ((dist_comm _ _).trans_lt h)
  exact (dist_triangle _ q _).trans_lt (by linarith only [h, e])

/-- A compact family turns pairwise separation by estimable features
into a single sequence of uniformly accurate estimators. -/
theorem Estimable.of_tests [Nonempty Θ] {I : Type*} {g : I → Θ → ℝ}
    (hg : ∀ j, Continuous (g j)) (he : ∀ j, Estimable P (g j))
    (hf : Continuous F) (h : ∀ x y, (∀ j, g j x = g j y) → F x = F y) :
    Estimable P F := by
  have : Nonempty D := Nonempty.map F inferInstance
  apply estimable_of_precision
  intro ε hε
  obtain ⟨s, r, hr, hd⟩ := finite_tests hg hf h hε
  let v := fun x (j : s) => g j.val x
  have hv : Continuous v := continuous_pi fun j => hg j.val
  have hs : Estimable P v := Estimable.vector (fun j : s => he j.val)
  obtain ⟨R, hu⟩ := hs
  obtain ⟨d, hd'⟩ := decode_features hv hd
  filter_upwards [hu r hr ε hε] with i hi
  refine ⟨fun w => d (R i w), fun x => (ProbDist.chance_mono _ ?_).trans (hi x)⟩
  exact fun w hw => le_of_not_gt fun h => hw.not_gt (hd' _ x h)

end Rati.Learning.Experiments
