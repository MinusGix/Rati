/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityRiseFixed
import Rati.Condensation.ParityBinaryBoundary

/-!
# A frequent tie at the common binary boundary

The infimum of the improving set has a closed witness. Carrying it
forward eliminates the possibility of a degenerate limiting bias.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks
open Real Set Priority TwoReader

variable {n m : Noise}

/-- At most one outcome on each side leaves the parities as the
complete reports, up to an invertible recoding. -/
theorem trivial_masks {U V : Type} [Fintype U] [Fintype V] [Subsingleton U] [Subsingleton V]
    (n : Noise) (μ : Law U) (ν : Law V) : fixedValue n μ ν = n.target := by
  obtain ⟨E,inst,ρ,proj,S,s,_,push,_,eq⟩ := fixed_minimum n μ ν
  have read (i : Bool) : Function.FactorsThrough (obs i ∘ proj) (parity i ∘ proj) := by
    intro a b h
    cases i
    · exact congrArg Sum.inl (Prod.ext h (Subsingleton.elim _ _))
    exact congrArg Sum.inr (Prod.ext h (Subsingleton.elim _ _))
  have cost := (parity_bound push s).1
  rw [objective,info_bits push] at cost
  rw [raw_worst,objective,info_reports push] at eq
  apply le_antisymm (fixed_bounds n μ ν).2
  have a := ρ.given_le s (read false)
  have b := ρ.given_le s (read true)
  exact (cost.trans (max_le_max (max_le_max a b)
    (sub_le_sub (add_le_add (add_le_add le_rfl a) b) le_rfl))).trans_eq eq

/-- The infimum lies in the open interval of admissible noises. -/
def binaryEdge : Noise :=
  ⟨binaryOnset,crossingNoise.pos.trans binaryOnset_bounds.1,
    binaryOnset_bounds.2.trans_lt Diagonal.crossing.small⟩

theorem binaryEdge_lt : binaryEdge.p < 0.16011 :=
  binaryOnset_bounds.2.trans_lt (Diagonal.bracket.2.trans (by norm_num [Diagonal.hi]))

def binaryContenders : Set ℝ := {p | ∃ w ∈ Seed.weights Bool, Table.contender p w w}

theorem binaryContenders_closed : IsClosed binaryContenders := by
  apply Seed.closed_exists (r := fun p w => Table.contender p w w) (Seed.weights_compact Bool)
  exact Table.closed_contender.preimage
    (show Continuous (fun z : ℝ × (Bool → ℝ) => (z.1,z.2,z.2)) by fun_prop)

private theorem mem_of_saving (lt : commonValue Bool n.p < n.target) :
    n.p ∈ binaryContenders := by
  obtain ⟨μ,eq,_⟩ := common_minimum n Bool
  have hw := Seed.in_weights μ id
  rw [show μ.mass id = μ.p from funext μ.push_id] at hw
  exact ⟨μ.p,hw,Table.contender_of_saving (fixed_lt_iff.mp (eq.trans_lt lt))⟩

theorem wins_subset : binaryWins ⊆ binaryContenders := by
  intro p hp
  let n : Noise := ⟨p,hp.1.1,hp.1.2⟩
  exact mem_of_saving (n := n) hp.2

theorem binaryEdge_mem : binaryOnset ∈ binaryContenders :=
  closure_minimal wins_subset binaryContenders_closed
    (csInf_mem_closure binaryWins_nonempty ⟨0,fun _ h => h.1.1.le⟩)

/-- A genuine positive binary law realizes a frequent tie at the
boundary. A limit of biases cannot have lost an atom. -/
theorem binary_contender :
    ∃ μ : Law Bool, Table.contender binaryEdge.p μ.p μ.p := by
  obtain ⟨w,hw,h⟩ := binaryEdge_mem
  obtain ⟨F,inst,μ,e,rfl⟩ := Seed.support hw
  have onto : Function.Surjective e := by
    by_contra miss
    have size := Fintype.card_lt_of_injective_not_surjective e e.injective miss
    have small : Fintype.card F ≤ 1 := by simpa [Nat.lt_succ_iff] using size
    have : Subsingleton F := Fintype.card_le_one_iff_subsingleton.mp small
    let n : Noise := ⟨0.16011,by norm_num,by norm_num⟩
    have a := Table.saving_of_contender (n := binaryEdge) (m := n) e e h
      binaryOnset_bounds.1.le binaryEdge_lt.le le_rfl
    rw [trivial_masks] at a
    exact (div_pos (sub_pos.mpr (near_strict (m := n) binaryEdge_lt le_rfl))
      (by norm_num : (0 : ℝ) < 20)).not_ge (by linarith only [a])
  let f := Equiv.ofBijective e ⟨e.injective,onto⟩
  obtain ⟨ν,push⟩ := μ.split_onto (uniform Bool) f.symm.surjective
  have same : μ.mass e = ν.p := by
    funext b
    rw [← push.mass]
    have eq : e ∘ f.symm = id := funext f.apply_symm_apply
    rw [eq,ν.push_id]
  exact ⟨ν,by rwa [same] at h⟩

end Rati.Condensation.NoisyParity.Masks
