/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ExactCommon
import Rati.Condensation.ExactFull
import Rati.Condensation.Canonical

/-!
# The canonical message on a perfect source

At price zero every optimal forecast is equivalent to the common
part. The common part itself works on the whole word at each
length, without a price allowance.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Local Filter Topology
variable {E F X S D Y : Type} [Fintype E] [Fintype F] [Fintype D] {μ : Law E} {ν : Law F}
    {n r : ℕ} {z : F → Fin n → E} {x : Bool → E → X}
    {s : F → S} {K : Channel E D ℝ} {y : Bool → F → Y} {v : ℝ}

theorem perfect_common (a : HasPerfect x μ) :
    objective μ x (part x Finset.univ) = 0 := by
  apply le_antisymm
  · refine (lower μ (canonical_decodes _)).trans ?_
    rw [worst,canonical_single,canonical_single,exists_iff_score.mp a]
    simp
  exact (tension_nonneg _ _ _).trans (tension_le _ _ _)

theorem perfect_information (a : HasPerfect x μ) :
    info μ x = μ.H (part x Finset.univ) := by
  let j := part x Finset.univ
  have f (i : Bool) : μ.given j (x i) = 0 :=
    (μ.given_zero_iff _ _).mpr (visible _ _ (Finset.mem_univ _))
  have k : hiddenEntropy μ x j = 0 :=
    (μ.given_zero_iff _ _).mpr fun _ _ e =>
      visible x _ (Finset.mem_univ false) (congrArg Prod.fst e)
  have l : residualInfo μ x j = 0 := by
    have b : tension μ x j ≤ 0 := (tension_le _ _ _).trans_eq (perfect_common a)
    exact le_antisymm ((le_max_right _ _).trans b) (residual_nonneg _ _ _)
  have q := joint_gap μ x j
  rw [f,f,k,l] at q
  exact sub_eq_zero.mp (by simpa using q : info μ x - μ.H j = 0)

theorem perfect_product (a : HasPerfect x μ) (n r : ℕ) :
    ExactCode μ x (μ.push_id.observe (part x Finset.univ)) n r 0 := by
  have k := exact_product x μ.push_id (part x Finset.univ) n r
  simpa only [comp_id,perfect_common a] using k

theorem free_rows {p : F → E} (h : ν.Push μ p) (o : price x h s = 0) :
    FactorsThrough (fun w => ν.posterior s p (p w)) (part x Finset.univ ∘ p) := by
  let d := surjInv h.surjective
  have b : RightInverse d p := rightInverse_surjInv h.surjective
  have g : FactorsThrough (fun z => ν.posterior s p z) (part x Finset.univ) := by
    rw [universal]
    intro i _ u v l
    have k := perfect_rows h o i (u := d u) (v := d v) (by rwa [b u,b v])
    rwa [b u,b v] at k
  exact fun _ _ e => g e

end Rati.Condensation.TwoReader.Experiment
