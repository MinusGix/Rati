/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.NoisyParity

/-!
# Crossing two curves inside a noise interval
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Noise
open Set

/-- Two continuous real curves which exchange order between two
admissible noises agree at an interior noise. Continuity is needed
only inside the stated bracket. -/
theorem meet {a b : Noise} (u v : Noise → ℝ) (up : a.p < b.p)
    (lo : u a < v a) (hi : v b < u b)
    (c : ∀ {P : Type} [TopologicalSpace P] (f : P → Noise),
      (Continuous fun x => (f x).p) → (∀ x, (f x).p ∈ Icc a.p b.p) →
      (Continuous fun x => u (f x)) ∧ (Continuous fun x => v (f x))) :
    ∃ n : Noise, n.p ∈ Ioo a.p b.p ∧ u n = v n := by
  let K := Icc a.p b.p
  let f : K → Noise := fun x => ⟨x,a.pos.trans_le x.2.1,x.2.2.trans_lt b.small⟩
  let l : K := ⟨a.p,left_mem_Icc.mpr up.le⟩
  let r : K := ⟨b.p,right_mem_Icc.mpr up.le⟩
  obtain ⟨h,k⟩ := c f continuous_subtype_val (fun x => x.2)
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨x,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ l) (mem_univ r)
    (h.sub k).continuousOn (show (0:ℝ) ∈ Icc (u a - v a) (u b - v b) from
      ⟨(sub_neg.mpr lo).le,(sub_pos.mpr hi).le⟩)
  have eq : u (f x) = v (f x) := sub_eq_zero.mp e
  refine ⟨f x,⟨x.2.1.lt_of_ne (fun g => lo.ne ?_),x.2.2.lt_of_ne (fun g => hi.ne ?_)⟩,eq⟩
  · rwa [p_injective (show a.p = (f x).p from g)]
  rw [← p_injective (show (f x).p = b.p from g),eq]

end Rati.Condensation.NoisyParity.Noise
