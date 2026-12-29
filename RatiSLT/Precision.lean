/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FeasibleReports

/-! # Precision and list size for reports learned from feedback

For a single interval-valued constraint, pairwise intersections
suffice. For lists, the number of jointly surviving answers matters.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Θ : Type*} [Fintype Θ] {F : Θ → ProbePlan} {x : Θ → ℝ}
  {π : ProbDist Θ ℝ} {i j : Θ} {n : ℕ} {s : Stream}

theorem ae_not_singular (F : Θ → ProbePlan) (x : Θ → ℝ) (π : ProbDist Θ ℝ) (i : Θ) :
    ∀ᵐ s ∂(F i).actionLaw (x i), ∀ j ∈ survives π F x i s, ∀ k ∈ survives π F x i s,
      ¬ (F j).actionLaw (x j) ⟂ₘ (F k).actionLaw (x k) := by
  have he (j k : Θ) : ∀ᵐ s ∂(F i).actionLaw (x i), j ∈ survives π F x i s →
      k ∈ survives π F x i s → ¬ (F j).actionLaw (x j) ⟂ₘ (F k).actionLaw (x k) := by
    by_cases h : (F j).actionLaw (x j) ⟂ₘ (F k).actionLaw (x k)
    · obtain ⟨S, _, hj, hk⟩ := h
      have hj' : ∀ᵐ s ∂(F j).actionLaw (x j), s ∉ S := by simpa [ae_iff] using hj
      have hk' : ∀ᵐ s ∂(F k).actionLaw (x k), s ∈ S := ae_iff.mpr hk
      filter_upwards [transfer_overlap hj' (F i) (x i), transfer_overlap hk' (F i) (x i)]
        with s hs ht ha hb _
      exact hs ha.2 (ht hb.2)
    exact ae_of_all _ fun _ _ _ => h
  filter_upwards [ae_all_iff.mpr fun j => ae_all_iff.mpr (he j)] with s hs j hj k hk
  exact hs j k hj hk

/-- Test any pairwise condition on the random set of survivors. -/
theorem surviving_pairs_iff (R : Θ → Θ → Prop) :
    (∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i),
      ∀ j ∈ survives π F x i s, ∀ k ∈ survives π F x i s, R j k) ↔
    ∀ j, 0 < π j → ∀ k, 0 < π k →
      ¬ (F j).actionLaw (x j) ⟂ₘ (F k).actionLaw (x k) → R j k := by
  constructor
  · intro h j hj k hk hn
    by_contra hr
    apply hn
    rw [actionLaw_singular_iff]
    filter_upwards [h j hj] with s hs ho
    exact hr (hs j ⟨hj, self_overlap _ _ _⟩ k ⟨hk, ho⟩)
  intro h i _
  filter_upwards [ae_not_singular F x π i] with s hs j hj k hk
  exact h j hj.1 k hk.1 (hs j hj k hk)

theorem interval_iff (l u : Θ → ℝ) :
    (∃ d, achieves π F x (fun i z => z ∈ Icc (l i) (u i)) d) ↔
      ∀ i, 0 < π i → ∀ j, 0 < π j →
        ¬ (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) → l i ≤ u j := by
  classical
  rw [← feasible_iff, ← surviving_pairs_iff (fun i j => l i ≤ u j)]
  refine forall_congr' fun i => forall_congr' fun hi => ?_
  apply eventually_congr
  filter_upwards with s
  constructor
  · rintro ⟨z, hz⟩ j hj k hk
    exact (hz j hj).1.trans (hz k hk).2
  intro h
  let S := (survives π F x i s).toFinset
  have he (j : Θ) : j ∈ S ↔ j ∈ survives π F x i s := Set.mem_toFinset
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image S l ⟨i, (he i).mpr ⟨hi, self_overlap _ _ _⟩⟩
  exact ⟨l j, fun k hk => ⟨hm k ((he k).mpr hk), h j ((he j).mp hj) k hk⟩⟩

theorem precision_iff (g : Θ → ℝ) (ε : ℝ) :
    (∃ d, achieves π F x (fun i z => |g i - z| ≤ ε) d) ↔
      ∀ i, 0 < π i → ∀ j, 0 < π j →
        ¬ (F i).actionLaw (x i) ⟂ₘ (F j).actionLaw (x j) → |g i - g j| ≤ 2 * ε := by
  have he : (fun i z => |g i - z| ≤ ε) = fun i z => z ∈ Icc (g i - ε) (g i + ε) := by
    ext i z
    rw [abs_le, mem_Icc]
    constructor <;> rintro ⟨h, h'⟩ <;> constructor <;> linarith
  rw [he, interval_iff]
  constructor
  · intro h i hi j hj hn
    have h₁ := h i hi j hj hn
    have h₂ := h j hj i hi (fun e => hn e.symm)
    rw [abs_le]
    constructor <;> linarith
  intro h i hi j hj hn
  linarith [(abs_le.mp (h i hi j hj hn)).2]

theorem list_iff {B : Type*} (g : Θ → B) (m : ℕ) :
    (∃ d : ∀ n, Row n → {S : Finset B // S.card ≤ m},
      achieves π F x (fun i S => g i ∈ S.val) d) ↔
      ∀ i, 0 < π i → ∀ᵐ s ∂(F i).actionLaw (x i), (g '' survives π F x i s).ncard ≤ m := by
  rw [← feasible_iff]
  refine forall_congr' fun i => forall_congr' fun _ => ?_
  apply eventually_congr
  filter_upwards with s
  constructor
  · rintro ⟨S, hS⟩
    have hs : g '' survives π F x i s ⊆ (S.val : Set B) := image_subset_iff.mpr hS
    exact (ncard_le_ncard hs S.val.finite_toSet).trans ((ncard_coe_finset _).le.trans S.property)
  intro h
  have ht := (Set.toFinite (survives π F x i s)).image g
  rw [ncard_eq_toFinset_card _ ht] at h
  exact ⟨⟨ht.toFinset, h⟩, fun j hj => ht.mem_toFinset.mpr (mem_image_of_mem g hj)⟩

end Rati.SLT.DiscountProbe.ProbePlan
