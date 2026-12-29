/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TagDecisions
import Rati.Learning.TagInterval
import Rati.Learning.TagTriple

/-!
# Six public labels suffice against every fixed finite list

One tag and one bit suffice. The frequencies of the three tags
are set by the desired linear rate alone. The list of payoffs
determines how reliable the two instruments must be.
-/

noncomputable section
namespace Rati.Learning.SampleConversion.BinarySource.Tags
open Set Real Filter Topology ProbDist Rati.Math

variable {I : Type*} [Finite I] {A : I → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
  {a w : ℝ}

/-- The output alphabet is independent of both the number of
decisions and the number of available actions. -/
theorem six (g : ∀ i, Bool → A i → ℝ) (ha : a ∈ Ico (0 : ℝ) 1)
    (hw : w ∈ Ioo (0 : ℝ) 1) :
    ∃ K L : Channel Bool (Fin 3 × Bool) ℝ, Separation g a w K L := by
  obtain ⟨b,hb,h⟩ := common_segment g ha.2
  obtain ⟨u,v,hu,hv,he,hm,hs⟩ := Triple.choose hw hb.2
  let P := Triple.law hw
  refine of_averages g ha hw P u v
    (fun i => ⟨hb.1.le.trans (hu i).1,(hu i).2⟩)
    (fun i => ⟨hb.1.le.trans (hv i).1,(hv i).2⟩) he hs fun i => ?_
  obtain ⟨c,d,hcd⟩ := h i
  have eval (r : Fin 3 → ℝ) (hr : ∀ j, r j ∈ Icc b 1) :
      P.expect (fun j => value (g i) (r j)) = c + d * P.expect r := by
    rw [P.expect_congr (g:=fun j => c + d*r j) (fun j => hcd _ (hr j)),
      expect_add,expect_const,expect_const_mul]
  rw [eval u hu,eval v (fun i => ⟨(hv i).1,(hv i).2.le⟩),show P.expect u = P.expect v from hm]

end Rati.Learning.SampleConversion.BinarySource.Tags
