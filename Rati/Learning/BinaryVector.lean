/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryReadout
import Rati.Learning.EstimableFeatures

/-!
# Simultaneous recovery using disjoint groups of deterministic tests

Individual scalar queries can be made simultaneously at every
fixed precision. A compactness argument then recovers all continuous
targets determined by the readable queries.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Experiments Real

variable {Θ I D : Type*} [MetricSpace D] {Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ} {p : Sequence Θ U} {F : Θ → D}

/-- The admissible questions and the decoder may both change
with the requested precision. -/
theorem fixed_of_precision [Nonempty D] (h : ∀ ε > 0, ∀ᶠ i in atTop,
    ∃ (b : Fin (N i) → U i → Bool) (d : (Fin (N i) → Y i) → D), ∀ x,
      (ProbDist.pi (fun j => ((p i x).map (b j)).bind (K i j).kernel)).chance
        (fun w => ε ≤ dist (d w) (F x)) ≤ ε) : Fixed K p F := by
  let J (i : ℕ) := (Fin (N i) → U i → Bool) × ((Fin (N i) → Y i) → D)
  let _ : ∀ i, Nonempty (J i) := fun _ => ⟨fun _ _ => false, fun _ => Classical.arbitrary D⟩
  let A (i : ℕ) (a : J i) (x : Θ) :=
    ProbDist.pi (fun j => ((p i x).map (a.1 j)).bind (K i j).kernel)
  suffices ∃ a : ∀ i, J i, Uniform (fun i => A i (a i)) F (fun i => (a i).2) by
    obtain ⟨a, ha⟩ := this
    exact ⟨fun i => (a i).1, fun i => (a i).2, ha⟩
  apply uniform_select_law A (fun _ a => a.2)
  intro ε hε
  filter_upwards [h ε hε] with i hi
  obtain ⟨b, d, u⟩ := hi
  exact ⟨⟨b, d⟩, u⟩

theorem Readable.vector [Fintype I] {g : I → Θ → ℝ} (h : ∀ j, Readable K p (g j)) :
    Fixed K p (fun x j => g j x) := by
  classical
  apply fixed_of_precision
  intro ε hε
  cases isEmpty_or_nonempty I with
  | inl a =>
    refine .of_forall fun i => ⟨fun _ _ => false, fun _ => 0, fun x => ?_⟩
    have b : (fun j => g j x) = (0 : I → ℝ) := Subsingleton.elim _ _
    simp [b, ProbDist.chance, hε.not_ge, ProbDist.expect_const, hε.le]
  | inr a =>
    let c := (Fintype.card I : ℝ)
    have hc : 0 < c := by unfold c; positivity
    obtain ⟨B, hB, hb⟩ := tail_threshold c hε
    have hu := eventually_all.mpr (fun j => h j ε hε _ (show 0 < 2 * c * B by positivity))
    filter_upwards [hu, (h (Classical.arbitrary I)).grows.eventually
      (eventually_ge_atTop (2 * c))] with i hi hS
    choose b r d hr he hd using hi
    have a₁ : c * (total (K i) / (2 * c) + 1) ≤ total (K i) := by
      rw [mul_add, show c * (total (K i) / (2 * c)) = total (K i) / 2 by field_simp]
      linarith
    obtain ⟨q, u⟩ := allocate (I := I) (K i) a₁
    refine ⟨b ∘ q, fun w j => d j (estimate (K i) q w j), fun x => ?_⟩
    let P (j : I) := (p i x).map (b j)
    let bad (j : I) (w : Fin (N i) → Y i) := r j ≤ |estimate (K i) q w j - P j true|
    have bound (j : I) : (receive (K i) q P).chance (bad j) ≤ 2 * exp (-B / 2) := by
      have t : B ≤ r j ^ 2 * load (K i) q j := by
        apply le_trans _ (mul_le_mul_of_nonneg_left (u j) (sq_nonneg _))
        rw [← mul_div_assoc, le_div_iff₀ (by positivity), mul_comm B]
        exact he j
      have pos := (div_pos (by linarith only [hc, hS] : 0 < total (K i))
        (by positivity : 0 < 2 * c)).trans_le (u j)
      apply (tail (K i) q P j (hr j) pos).trans
      rw [neg_mul]
      gcongr
    refine le_trans (ProbDist.chance_mono _ ?_) (((receive (K i) q P).chance_union bad).trans ?_)
    · intro w hw
      by_contra! e
      apply hw.not_gt
      apply (dist_pi_lt_iff hε).mpr
      intro j
      rw [Real.dist_eq]
      exact hd j x _ (lt_of_not_ge (e j))
    refine (Finset.sum_le_sum fun j _ => bound j).trans ?_
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using hb.le

theorem Fixed.of_tests [TopologicalSpace Θ] [CompactSpace Θ] [Nonempty Θ]
    {g : I → Θ → ℝ} (hg : ∀ j, Continuous (g j))
    (he : ∀ j, Readable K p (g j)) (hf : Continuous F)
    (h : ∀ x y, (∀ j, g j x = g j y) → F x = F y) : Fixed K p F := by
  have : Nonempty D := Nonempty.map F inferInstance
  apply fixed_of_precision
  intro ε hε
  obtain ⟨s, r, hr, hd⟩ := finite_tests hg hf h hε
  let v := fun x (j : s) => g j.val x
  have hv : Continuous v := continuous_pi fun j => hg j.val
  obtain ⟨b, R, hu⟩ := Readable.vector (fun j : s => he j.val)
  obtain ⟨d, hd'⟩ := decode_features hv hd
  filter_upwards [hu r hr ε hε] with i hi
  refine ⟨b i, fun w => d (R i w), fun x => (ProbDist.chance_mono _ ?_).trans (hi x)⟩
  exact fun w hw => le_of_not_gt fun h => hw.not_gt (hd' _ x h)

end Rati.Learning.BinaryLink
