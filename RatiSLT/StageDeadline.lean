/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdaptiveStream

/-! # A finite deadline for a recurrent event after any prefix

Once the new plan takes over, the probability of a miss changes
by at most a fixed factor determined by the starting time and the
reference plan. Earlier logits can be arbitrary and history dependent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : ℕ → Ω → Bool}
  {H J V : ProbePlan} {u v : ℝ} {n k : ℕ}
variable {E : Events} {δ : ℝ}

omit [MeasurableSpace Ω] in
theorem occurred_history (E : Events) (k n : ℕ) (X : ℕ → Ω → Bool) (ω : Ω) :
    occurred E k n (history X n ω) ↔ ∃ i ∈ Icc k n, E i (history X i ω) := by
  constructor
  · rintro ⟨i, hi, hj, he⟩
    exact ⟨i, ⟨hi, hj⟩, he⟩
  rintro ⟨i, ⟨hi, hj⟩, he⟩
  exact ⟨i, hi, hj, he⟩

/-- Agreement of the actual half log odds on the block, for all records. -/
def Matches (H : ProbePlan) (u : ℝ) (J : ProbePlan) (v : ℝ) (k n : ℕ) :=
  ∀ i ∈ Ico k n, ∀ a, J.pick i a * v = H.pick i a * u

theorem Matches.bound (h : H.Matches u J v k n) (hkn : k ≤ n) (hδ : 0 < δ)
    (hp : ∀ a, δ ≤ H.law u k a) (a : Row n) :
    δ * J.law v n a ≤ H.law u n a := by
  induction n, hkn using Nat.le_induction with
  | base => exact (mul_le_of_le_one_right hδ.le ((J.law v k).le_one _)).trans (hp a)
  | succ n hn ih =>
    obtain ⟨⟨b, a⟩, rfl⟩ := (Fin.snocEquiv (n := n) (fun _ => Bool)).surjective a
    change δ * J.law v _ (follow a b) ≤ H.law u _ (follow a b)
    rw [law_follow, law_follow, h n ⟨hn, Nat.lt_succ_self _⟩, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (ih (fun i hi =>
      h i ⟨hi.1, Nat.lt_succ_of_lt hi.2⟩) a) (choice_pos _ _).le

theorem Matches.chance (h : H.Matches u J v k n) (hkn : k ≤ n) (hδ : 0 < δ)
    (hp : ∀ a, δ ≤ H.law u k a) (F : Row n → Prop) :
    δ * (J.law v n).chance F ≤ (H.law u n).chance F := by
  rw [ProbDist.chance, ProbDist.chance, ProbDist.expect, ProbDist.expect, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro a _
  by_cases ha : F a
  · simpa [ha] using h.bound hkn hδ hp a
  simp [ha]

theorem miss_limit
    (he : ∀ᵐ s ∂H.actionLaw u, ∃ᶠ n in atTop, E n (history coord n s)) (k : ℕ) :
    Tendsto (fun n => (H.law u n).chance (fun a => ¬ occurred E k n a)) atTop (𝓝 0) := by
  let S := fun n => {s | occurred E k n (history coord n s)}
  have hm (n : ℕ) : MeasurableSet (S n) :=
    (continuous_history n).measurable (MeasurableSet.of_discrete (s := {a | occurred E k n a}))
  have hh : Monotone S := by
    intro n m h s hs
    obtain ⟨i, hi, hn, ha⟩ := hs
    exact ⟨i, hi, hn.trans h, ha⟩
  have hf : H.actionLaw u (⋃ n, S n) = 1 := by
    rw [← measure_univ (μ := H.actionLaw u)]
    apply measure_congr
    filter_upwards [he] with s hs
    obtain ⟨i, hi, ht⟩ := (hs.and_eventually (eventually_ge_atTop k)).exists
    exact iff_of_true (mem_iUnion.mpr ⟨i, i, ht, le_rfl, hi⟩) trivial
  have ht : Tendsto (fun n => (H.actionLaw u).real (S n)) atTop (𝓝 1) := by
    have hu := tendsto_measure_iUnion_atTop (μ := H.actionLaw u) hh
    rw [hf] at hu
    have hv := (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hu
    rw [ENNReal.toReal_one] at hv
    exact hv
  have hh' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
  rw [sub_self] at hh'
  refine hh'.congr fun n => ?_
  rw [← (follows_actionLaw H u).chance]
  change _ = (H.actionLaw u).real (S n)ᶜ
  rw [measureReal_compl (hm n), probReal_univ]


/-- The cutoff is valid uniformly over all earlier sampling rules. -/
theorem stage_deadline
    (he : ∀ᵐ s ∂H.actionLaw u, ∃ᶠ n in atTop, E n (history coord n s))
    (k : ℕ) (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ J : ProbePlan, ∀ v, H.Matches u J v k n →
      (J.law v n).chance (fun a => ¬ occurred E k n a) ≤ δ := by
  obtain ⟨a, _, ha⟩ := Finset.exists_min_image Finset.univ (H.law u k).prob Finset.univ_nonempty
  have hp := H.law_pos u a
  filter_upwards [eventually_ge_atTop k, (miss_limit he k).eventually
    (gt_mem_nhds (mul_pos hp hδ))] with n hn hh J v hj
  exact le_of_mul_le_mul_left
    ((hj.chance hn hp (fun b => ha b (Finset.mem_univ b)) _).trans hh.le) hp

end Rati.SLT.DiscountProbe.ProbePlan
