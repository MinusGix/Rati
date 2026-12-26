/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MaskValue
import Rati.Condensation.BlockGap

/-!
# The private minimum at a fixed length and in the limit
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Private
open Real Set Rati.Learning Law

open Filter Topology
variable {E X : Type} [Fintype E] (μ : Law E) (x : Bool → E → X)

theorem single_le : singleRate μ x ≤ value μ x := by
  obtain ⟨_,_,_,_,α,β,_,_,_,_,_,eq,_⟩ := three μ x
  have keep := singleRate_refinement μ x (μ.prod_fst (α.prod β))
    (y := masked x) (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le
  exact keep.symm.trans_le ((singleRate_le_best _ _).trans_eq eq)

/-- The free choice of mask laws cannot bridge the gap between fixed
length and the asymptotic rate. -/
theorem strict (no : ¬ HasPerfect x μ) : singleRate μ x < value μ x := by
  obtain ⟨_,_,_,_,α,β,_,_,_,_,_,eq,_⟩ := three μ x
  have keep := singleRate_refinement μ x (μ.prod_fst (α.prod β))
    (y := masked x) (fun _ _ _ h => congrArg Prod.fst h) (info_masked _ _ _ _).le
  have h : ¬ HasPerfect (masked x) (μ.prod (α.prod β)) := by
    intro perfect
    have zero := (singleRate_zero_iff _ _).mpr perfect
    exact (singleRate_pos μ x no).ne' (keep.symm.trans zero)
  exact keep.symm.trans_lt ((singleRate_lt_best _ _ h).trans_eq eq)

theorem value_zero_iff : value μ x = 0 ↔ HasPerfect x μ := by
  constructor
  · intro zero
    exact (singleRate_zero_iff μ x).mp
      (((single_le μ x).trans_eq zero).antisymm (singleRate_nonneg μ x))
  intro perfect
  exact le_antisymm ((value_le_best μ x).trans_eq ((μ.bestExcess_eq_zero_iff x).mpr perfect))
    ((singleRate_nonneg μ x).trans (single_le μ x))

theorem gap (no : ¬ HasPerfect x μ) {k : ℕ} (hk : 0 < k) :
    k * singleRate μ x + retained μ x * (blockValue μ x k - k * singleRate μ x) ≤
      value (μ.iid k) (words k x) := by
  obtain ⟨_,_,_,_,α,β,_,_,_,_,_,eq,_⟩ := three (μ.iid k) (words k x)
  exact (masked_gap μ x α β no hk).trans_eq eq

theorem limit :
    Tendsto (fun k : ℕ => value (μ.iid k) (words k x) / k) atTop (𝓝 (singleRate μ x)) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (block_limit μ x) ?_ (Eventually.of_forall fun k =>
      div_le_div_of_nonneg_right (value_le_best _ _) (Nat.cast_nonneg k))
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [le_div_iff₀ (Nat.cast_pos.mpr hk),mul_comm,← singleRate_words]
  exact single_le _ _

end Rati.Condensation.TwoReader.Private
