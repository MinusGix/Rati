/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryThreshold
import Rati.Condensation.ParityBinaryLift

/-!
# Exact onset of savings under a common binary mask law

The improving noises form the same open interval for general
finite extensions and ordered local tests. The critical noise
is the unique root of the equal-mark pinning equation.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

/-- Arbitrary hidden randomness and arbitrary finite records give
exactly the same onset as two ordered local tests. -/
theorem binaryOnset_eq_crossing : binaryOnset = Diagonal.crossing.p := by
  refine le_antisymm binaryOnset_bounds.2 (le_of_not_gt fun early => ?_)
  obtain ⟨μ,win⟩ := (binary_canSave_iff Diagonal.crossing).mpr early
  exact Binary.no_saving μ win

theorem binaryOnset_bracket :
    binaryOnset ∈ Ioo (0.160109564507229876 : ℝ) 0.160109564507229878 := by
  rw [binaryOnset_eq_crossing]
  exact Diagonal.bracket

/-- A single scalar test determines the sign of the best saving
when both masks must have a common binary distribution. -/
theorem binary_pinning (n : Noise) :
    commonValue Bool n.p < n.target ↔ 0 < Diagonal.pinning n := by
  rw [binary_helps_iff,binaryOnset_eq_crossing,Diagonal.sign]

/-- Equivalence for strict improvement. The minima above the
crossing need not be identified to prove this equivalence. -/
theorem binary_ordered_iff (n : Noise) :
    (∃ μ : Law Bool, Weak.CanSave n μ μ) ↔ ∃ t ∈ Diagonal.testScores n, t < n.target := by
  rw [binary_canSave_iff,binaryOnset_eq_crossing,Diagonal.test_iff]

/-- Test whether *any* bias and encoder can help by measuring
one information difference at the mark that spends the gate budget. -/
theorem binary_information_iff (n : Noise) :
    let μ := coin _ (Diagonal.gateMark_pos n) (Diagonal.gateMark_lt n)
    let ρ := law n μ μ
    let s := priority id id
    (∃ ν : Law Bool, Weak.CanSave n ν ν) ↔ info ρ obs < ρ.H s - ρ.given s (obs false) := by
  dsimp only
  rw [binary_canSave_iff,binaryOnset_eq_crossing,← Diagonal.sign,Diagonal.information,
    sub_pos,info_eq,Priority.H_eq,Priority.given_left,Law.push_id]
  rfl

/-- An explicit positive bias at the tie. In particular the priority
encoder attains the minimum over all common binary laws there. -/
theorem binary_tie :
    let n := Diagonal.crossing
    let μ := coin _ (Diagonal.gateMark_pos n) (Diagonal.gateMark_lt n)
    μ.p true ∈ Ioo (0.127427698752478337 : ℝ) 0.127427698752478343 ∧
      worst (law n μ μ) obs (raw obs (priority id id)) = commonValue Bool n.p ∧
      commonValue Bool n.p = n.target := by
  have e := binary_no_saving (n := Diagonal.crossing) binaryOnset_eq_crossing.ge
  refine ⟨?_,?_,e⟩
  · change Binary.Anchor.rate ∈ Ioo (0.127427698752478337 : ℝ) 0.127427698752478343
    have h := Binary.Anchor.bracket
    norm_num [Binary.Anchor.qLo,Binary.Anchor.qHi] at h ⊢
    exact h
  rw [Priority.worst_eq,Law.push_id,e]
  change Priority.cost _ (Diagonal.gateMark _) (Diagonal.gateMark _) = _
  rw [Diagonal.cost_eq _ (Ioo_subset_Icc_self
    ⟨Diagonal.gateMark_pos _,Diagonal.gateMark_lt _⟩),
    Diagonal.costs_match.1,Diagonal.costs_match.2,max_self,Binary.Anchor.gate]

/-- The exact interval on which using different binary laws is
necessary for a strict improvement over the fair binary value. -/
theorem distinct_bias_window (n : Noise) :
    optimum n < n.target ∧ commonValue Bool n.p = n.target ↔
      n.p ∈ Ioc star.p Diagonal.crossing.p := by
  rw [← helps_iff_optimum_lt,helps_iff,binary_equal_iff,binaryOnset_eq_crossing]
  rfl

end Rati.Condensation.NoisyParity.Masks
