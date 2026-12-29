/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.BinaryActionProtocols
import Rati.Learning.BinaryHellinger
import Rati.Learning.TwoPointLoss

/-!
# A local evidence requirement for action learning

Whenever two different answers entail incompatible choices after
mixing, they already do so at some positive background weight.
This gives a common mass in each record law and a lower bound on
the information the links have to transmit.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open ProbDist Experiments Panel.RandomReport

variable {Θ B I : Type*} [Fintype B] [Nonempty B] {J Y U : ℕ → Type*}
    [∀ i, Fintype (Y i)] [∀ i, Fintype (U i)] {N : ℕ → ℕ}
    {K : ∀ i, Fin (N i) → Channel Bool (Y i) ℝ}
    {p : Sequence Θ U} {u : I → Θ → B → ℝ}

open Real

omit [Fintype B] in
theorem action_separates [Finite B] {A : ℕ → Type*} [∀ i, Fintype (A i)]
    {P : Sequence Θ A} {L : Θ → B → ℝ} {R : Rule A B} {x y : Θ}
    (hr : Acts P L R) (hn : ∀ v a, 0 ≤ L v a) (he : ∀ a, 0 < L x a + L y a) :
    Tendsto (fun i => 1 - tvDist (P i x) (P i y)) atTop (𝓝 0) := by
  classical
  let _ := Fintype.ofFinite B
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ
    (fun b => L x b + L y b) Finset.univ_nonempty
  have ht := ((hr x).add (hr y)).div_const (L x a + L y a)
  rw [add_zero, zero_div] at ht
  refine squeeze_zero (fun _ => sub_nonneg.mpr (tvDist_le_one _ _)) (fun i => ?_) ht
  rw [le_div_iff₀ (he a), mul_comm]
  exact two_point_loss _ _ (fun w => hn x (R i w)) (fun w => hn y (R i w))
    (fun w => ha (R i w) (Finset.mem_univ _))

theorem sequential_evidence {H : ∀ i, (Fin (N i) → U i) → ProbDist (Fin (N i) → Y i) ℝ}
    (h : ∀ i, Sequential (K i) (H i)) {x y : Θ} {η : ℝ} (hη : 0 < η)
    (hl : ∀ i, η ≤ bhattacharyya (p i x) (p i y))
    (ht : Tendsto (fun i => 1 - tvDist (((p i x).iid (N i)).bind (H i))
        (((p i y).iid (N i)).bind (H i))) atTop (𝓝 0)) :
    Tendsto (fun i => total (K i) * (1 - bhattacharyya (p i x) (p i y))) atTop atTop := by
  have hh := ht.sqrt.mul_const (√2)
  rw [sqrt_zero, zero_mul] at hh
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hh.eventually_lt_const (exp_pos (-(4 * b / η)))] with i hi
  have hu := ((h i).hellinger_all (hη.trans_le (hl i))).trans_lt
    ((ProbDist.affinity_overlap _ _).trans_lt hi)
  have he := (exp_lt_exp.mp hu)
  rw [neg_lt_neg_iff, logBound] at he
  have hc := he.trans_le (div_le_div_of_nonneg_left (information_nonneg _ _ _)
    hη (le_max_of_le_right (hl i)))
  rw [div_lt_div_iff_of_pos_right hη, information] at hc
  linarith only [hc]

variable [TopologicalSpace Θ] {M : Mixtures Θ}

theorem separating_mix {D : Type*} {F : Θ → D} {x y : Θ}
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hg : FromGaps u F) (hne : F x ≠ F y) :
    ∃ i z r, r ∈ Ico (0 : ℝ) 1 ∧ ∀ a, 0 < actionRegret (u i) (M.mix z x r) a +
      actionRegret (u i) (M.mix z y r) a := by
  obtain ⟨⟨i, z, t⟩, he⟩ := hg.separates hu ha x y hne
  let V := {r : ℝ | ∀ a, 0 < actionRegret (u i) (M.mix z x r) a +
    actionRegret (u i) (M.mix z y r) a}
  have hv : IsOpen V := by
    unfold V
    rw [Set.ofPred_forall]
    refine isOpen_iInter_of_finite fun a => isOpen_lt continuous_const ?_
    exact ((continuous_actionRegret (hu i) a).comp (M.line z x)).add
      ((continuous_actionRegret (hu i) a).comp (M.line z y))
  obtain ⟨r, hr, ht⟩ := mem_closure_iff.mp (show t.val ∈ closure (Ico (0 : ℝ) 1) by
    rw [closure_Ico zero_ne_one]; exact t.property) V hv he
  exact ⟨i, z, r, ht, hr⟩

theorem AdaptiveActions.evidence {D : Type*} {F : Θ → D} {x y : Θ}
    (h : AdaptiveActions K p u) (hp : ∀ i a, M.Affine (fun x => p i x a))
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hg : FromGaps u F) (hne : F x ≠ F y) :
    ∃ z t, t ∈ Ico (0 : ℝ) 1 ∧ Tendsto (fun i => total (K i) *
      (1 - bhattacharyya (p i (M.mix z x t)) (p i (M.mix z y t)))) atTop atTop := by
  obtain ⟨H, hH, hd⟩ := h
  obtain ⟨i, z, r, ht, hr⟩ := separating_mix hu ha hg hne
  obtain ⟨R, hR⟩ := hd i
  have hl (v n a) : (1-r) * p n z a ≤ p n (M.mix z v r) a := by
    exact (le_add_of_nonneg_right (mul_nonneg ht.1 ((p n v).nonneg a))).trans_eq
      (hp n a z v r ⟨ht.1, ht.2.le⟩).symm
  have hη := sub_pos.mpr ht.2
  let P : Sequence Θ (fun n => Fin (N n) → Y n) :=
    fun n w => ((p n w).iid (N n)).bind (H n)
  have hd' := action_separates (P := P) (L := actionRegret (u i)) (R := R)
    (x := M.mix z x r) (y := M.mix z y r) hR (actionRegret_nonneg _) hr
  exact ⟨z, r, ht, sequential_evidence (K := K) (H := H) (p := p)
    (x := M.mix z x r) (y := M.mix z y r) hH hη
    (fun n => affinity_lower (r := p n z) (hl x n) (hl y n) hη) hd'⟩

theorem AdaptiveActions.grows {D : Type*} {F : Θ → D} {x y : Θ}
    (h : AdaptiveActions K p u) (hp : ∀ i a, M.Affine (fun x => p i x a))
    (hu : ∀ i a, Continuous (fun x => u i x a)) (ha : ∀ i a, M.Affine (fun x => u i x a))
    (hg : FromGaps u F) (hne : F x ≠ F y) : Tendsto (fun i => total (K i)) atTop atTop := by
  obtain ⟨_, _, _, he⟩ := h.evidence hp hu ha hg hne
  exact tendsto_atTop_mono (fun i => mul_le_of_le_one_right (total_nonneg _)
    (sub_le_self _ (Finset.sum_nonneg fun _ _ => sqrt_nonneg _))) he

end Rati.Learning.BinaryLink
