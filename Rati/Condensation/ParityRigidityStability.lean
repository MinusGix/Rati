/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRigidityLocal

/-!
# Stability of the support inequality on the entire simplex

The closer of the two product-building posteriors is within
a fixed multiple of the support defect in relative entropy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative

variable (p : Noise) {q : State → ℝ} {i : Bool}

private def neighborhood (b : Bool) := ⋂ x : State, {q : State → ℝ |
  q x ∈ Ioo ((1 - radius p) * (raised p b).p x) ((1 + radius p) * (raised p b).p x)}

private theorem neighborhood_open (b : Bool) : IsOpen (neighborhood p b) :=
  isOpen_iInter_of_finite fun x => isOpen_Ioo.preimage (continuous_apply x)

private theorem at_spike (b : Bool) : (raised p b).p.prob ∈ neighborhood p b := by
  refine mem_iInter.mpr fun x => ?_
  have h := mul_pos (radius_mem p).1 ((raised p b).pos x)
  exact ⟨by linarith only [h],by linarith only [h]⟩

def LossBound (C : ℝ) := ∀ q ∈ Seed.weights State,
  ∃ b, divergence q (raised p b).p.prob ≤ C * defect p q

private theorem far :
    ∃ C : ℝ, 0 < C ∧ ∀ q ∈ Seed.weights State \ ⋃ b, neighborhood p b,
      divergence q (raised p false).p.prob ≤ C * defect p q := by
  let s := Seed.weights State \ ⋃ b, neighborhood p b
  have h : IsCompact s := (Seed.weights_compact _).diff (isOpen_iUnion (neighborhood_open p))
  by_cases e : s.Nonempty
  · obtain ⟨x,u,l⟩ := h.exists_isMinOn e (continuous_defect p).continuousOn
    obtain ⟨y,_,g⟩ := h.exists_isMaxOn e (divergence_cont (raised p false).p.prob).continuousOn
    have d : 0 < defect p x := by
      refine (defect_zero p u.1).1.lt_of_ne fun z => ?_
      obtain ⟨b,j⟩ := (defect_zero p u.1).2.mp z.symm
      exact u.2 (mem_iUnion.mpr ⟨b,j.symm ▸ at_spike p b⟩)
    let M := divergence y (raised p false).p.prob
    have v : 0 < |M| + 1 := by positivity
    refine ⟨(|M|+1)/defect p x,div_pos v d,fun q m => ?_⟩
    refine (g m).trans ((le_trans (le_abs_self M) (le_add_of_nonneg_right zero_le_one)).trans ?_)
    exact (div_mul_cancel₀ (|M|+1) d.ne').symm.trans_le
      (mul_le_mul_of_nonneg_left (l m) (div_pos v d).le)
  exact ⟨1,zero_lt_one,fun q m => False.elim (e ⟨q,m⟩)⟩

theorem stability : ∃ C, 0 < C ∧ LossBound p C := by
  obtain ⟨C,u,m⟩ := far p
  let L := 1 / radius p
  refine ⟨max C L,lt_of_lt_of_le u (le_max_left _ _),fun q a => ?_⟩
  have d := (defect_zero p a).1
  by_cases h : q ∈ ⋃ b, neighborhood p b
  · obtain ⟨b,k⟩ := mem_iUnion.mp h
    refine ⟨b,le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) d)⟩
    rw [show L = 1 / radius p by rfl,div_mul_eq_mul_div,one_mul]
    exact (le_div_iff₀' (radius_mem p).1).mpr (near p a b fun x =>
      Ioo_subset_Icc_self (mem_iInter.mp k x))
  exact ⟨false,(m q ⟨a,h⟩).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) d)⟩

/-- One choice for every posterior, including unrealized histories. -/
def closest (q : State → ℝ) :=
  if divergence q (raised p true).p.prob ≤ divergence q (raised p false).p.prob then true
  else false

theorem LossBound.closest_le {C : ℝ} (h : LossBound p C) (a : q ∈ Seed.weights State) :
    divergence q (raised p (closest p q)).p.prob ≤ C * defect p q := by
  obtain ⟨b,y⟩ := h q a
  refine le_trans ?_ y
  unfold closest
  cases b <;> split <;> first | exact le_rfl | assumption | exact (not_le.mp (by assumption)).le

end Rati.Condensation.NoisyParity.Words.Rigidity
