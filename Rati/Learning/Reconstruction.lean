/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.Complete

/-!
# Recovering a stochastic simulator from a signed one
-/

noncomputable section
namespace Rati.Learning.Channel
open Set Rati.Math

variable {X Y Z : Type*} [Fintype Y] [Fintype Z]
  {K : Channel X Y ℝ} {L : Channel X Z ℝ} {ε η : ℝ}

/-- Total variation is the largest one-sided discrepancy
on an event. -/
theorem simulates_of_events (G : Channel Y Z ℝ)
    (h : ∀ x S, L.event S x ≤ (G.comp K).event S x + ε) : K.Simulates L ε := by
  refine ⟨G,fun x => ?_⟩
  rw [tvDist_eq_sum_pos,Finset.sum_sub_distrib]
  exact sub_le_iff_le_add'.mpr (h x _)

theorem comp_event (G : Channel Y Z ℝ) (S : Finset Z) :
    (G.comp K).event S = K.means (G.event S) := by
  ext x
  simp only [event,comp_apply,means_apply,ProbDist.expect,Finset.mul_sum]
  exact Finset.sum_comm

namespace Reconstruction

/-- Delete the negative part of a signed row and renormalize.
The resulting loss on any event is at most the removed mass. -/
theorem repair (w : Z → ℝ) (s : ∑ z, w z = 1)
    (b : ∀ S : Finset Z, -(∑ z ∈ S, w z) ≤ ε) :
    ∃ g : ProbDist Z ℝ, ∀ S : Finset Z, ∑ z ∈ S, w z ≤ (∑ z ∈ S, g z) + ε := by
  let v := fun z => max (w z) 0
  let t := ∑ z, v z
  have a : 1 ≤ t := s.ge.trans (Finset.sum_le_sum fun z _ => le_max_left _ _)
  have p := zero_lt_one.trans_le a
  have r : t ≤ 1 + ε := by
    have e : t = ∑ z ∈ Finset.univ.filter (fun z => 0 ≤ w z), w z := by
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl fun z _ => by
        unfold v
        split
        · exact max_eq_left (by assumption)
        exact max_eq_right (le_of_not_ge (by assumption))
    have f := Finset.sum_filter_add_sum_filter_not Finset.univ (fun z => 0 ≤ w z) w
    linarith only [e,s,f,b (Finset.univ.filter fun z => ¬ 0 ≤ w z)]
  let g := ProbDist.ofNonnegWeights v (fun _ => le_max_right _ _) p
  refine ⟨g,fun S => ?_⟩
  have u : (∑ z ∈ S, g z) ≤ 1 :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S)
      (fun z _ _ => g.nonneg z)).trans_eq g.sum_eq_one
  have e : ∑ z ∈ S, v z = (∑ z ∈ S, g z)*t := by
    simp only [g,ProbDist.ofNonnegWeights_apply,← Finset.sum_div]
    exact (div_mul_cancel₀ _ p.ne').symm
  refine (Finset.sum_le_sum (s := S) (fun z _ => le_max_left (w z) 0)).trans ?_
  change (∑ z ∈ S, v z) ≤ _
  rw [e]
  linarith only [mul_le_of_le_one_left (sub_nonneg.mpr a) u,r]

variable (r : K.Reconstruction)

/-- A separate tolerance for negative mass and for the fit
to the original states. The sum controls every decision. -/
theorem simulate (b : ∀ y S, r.test (.inl y) (L.event S) ≤ ε)
    (c : ∀ x S, r.test (.inr x) (L.event S) ≤ η) : K.Simulates L (ε+η) := by
  let w := fun y z => r.back (fun x => L x z) y
  have e (y) (S : Finset Z) : ∑ z ∈ S, w y z = r.back (L.event S) y := by
    have f : L.event S = ∑ z ∈ S, fun x => L x z := by ext; simp [event]
    rw [f,map_sum,Finset.sum_apply]
  have total (y) : ∑ z, w y z = 1 := by
    have s : L.event Finset.univ = 1 := funext (fun x => (L x).sum_eq_one)
    rw [e,s,r.one]
    rfl
  choose g h using fun y => repair (w y) (total y) (fun S => by rw [e]; exact b y S)
  let G : Channel Y Z ℝ := ⟨g⟩
  apply simulates_of_events G
  intro x S
  have k : (K x).expect (r.back (L.event S)) ≤ (G.comp K).event S x + ε := by
    rw [comp_event,means_apply]
    refine ((K x).expect_mono (g := fun y => G.event S y + ε)
      (fun y => (e y S).symm.trans_le (h y S))).trans_eq ?_
    rw [ProbDist.expect_add,ProbDist.expect_const]
  have d := c x S
  rw [test_right] at d
  linarith only [k,d]

end Reconstruction

end Rati.Learning.Channel
